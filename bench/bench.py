#!/usr/bin/env python3
"""Benchmark harness: surface Lean vs. raw Lean.

usage: bench.py [-n REPS] SURFACE.lean...

Each SURFACE.lean must start with its imports and contain a line `-- EXPORT: name₁ name₂ …`
naming the declarations to export. For each file we
  1. generate X_raw.lean (via `#raw_export`, i.e. the raw delaborator),
  2. generate X_surface.lean (same, but also importing RawLean) and X_empty.lean (imports only),
     (if X_hand.lean exists in the output directory, it is run as a fourth variant),
  3. run the three variants interleaved REPS times with `lean --profile` under `perf stat`, and
     report median [min, max] of instructions and wall time (minus the import-only baseline of
     the same iteration). Instructions are the primary metric; the machine is shared, so wall
     times are noisy. Profiler phase times (elab, TC, kernel) are medians, indicative only.
"""
import argparse, os, re, subprocess, sys, json

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
PERF = "/run/current-system/sw/bin/perf"

def lean_env():
    lp = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=HERE, text=True).strip()
    libdir = os.path.join(HERE, "..", ".lake", "build", "lib", "lean")
    # in dependency order, so that each library's symbols are defined when it is loaded
    dynlibs = [f"--load-dynlib={os.path.join(libdir, f'RawLean_RawLean_{m}.so')}"
               for m in ["Subst", "Lexer", "Case", "Check", "Parser", "Delab", "Roundtrip", "Elab", "RawRefine", "Sym"]]
    return dict(os.environ, LEAN_PATH=lp), dynlibs

ENV, DYNLIBS = lean_env()

def run_lean(path, profile=True):
    perf_out = path + ".perf"
    cmd = [PERF, "stat", "-x,", "-o", perf_out, "-e", "instructions:u,task-clock:u", LEAN, *DYNLIBS]
    if profile: cmd.append("--profile")
    cmd.append(path)
    p = subprocess.run(cmd, env=ENV, capture_output=True, text=True)
    out = p.stdout + p.stderr
    if "error" in out.split("cumulative profiling times")[0]:
        errs = [l for l in out.splitlines() if "error" in l][:5]
        sys.exit(f"errors in {path}: {errs}")
    res = {}
    for line in open(perf_out):
        f = line.strip().split(",")
        if len(f) > 2 and f[2].startswith("instructions"): res["Ginstr"] = float(f[0]) / 1e9
        if len(f) > 2 and f[2].startswith("task-clock"): res["ms"] = float(f[0])
    m = re.search(r"cumulative profiling times:\n((?:\t.*\n?)*)", out)
    if m:
        for line in m.group(1).splitlines():
            mm = re.match(r"\t(.*) ([0-9.e+-]+)(m?s)$", line)
            if mm:
                v = float(mm.group(2)) * (1 if mm.group(3) == "ms" else 1000)
                res[mm.group(1)] = v
    return res

def prepare(src):
    # generated files go to a `gen/` subdirectory next to the source
    d = os.path.join(os.path.dirname(src), "gen")
    os.makedirs(d, exist_ok=True)
    base = os.path.join(d, os.path.basename(src)[:-len(".lean")])
    text = open(src).read()
    lines = text.splitlines()
    imports = [l for l in lines if l.startswith("import ")]
    names = " ".join(l[len("-- EXPORT:"):] for l in lines if l.startswith("-- EXPORT:"))
    body = "\n".join(l for l in lines if not l.startswith("import ") and not l.startswith("-- EXPORT:"))
    # declarations before `-- RAW-PRELUDE-END` (e.g. structures) are copied verbatim to the raw file
    prelude = body.split("-- RAW-PRELUDE-END")[0] if "-- RAW-PRELUDE-END" in body else ""
    hdr = "\\n".join(imports) + "\\nimport RawLean\\n\\n" + prelude.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
    with open(base + "_export.lean", "w") as f:
        f.write("\n".join(imports) + "\nimport RawLeanBench\n" + body +
                f'\n#raw_export "{base}_raw.lean" "{hdr}" {names}\n')
    with open(base + "_surface.lean", "w") as f:
        f.write("\n".join(imports) + "\nimport RawLean\n" + body + "\n")
    with open(base + "_empty.lean", "w") as f:
        f.write("\n".join(imports) + "\nimport RawLean\n")
    p = subprocess.run([LEAN, *DYNLIBS, base + "_export.lean"], env=ENV, capture_output=True, text=True)
    if p.returncode != 0 or "error" in p.stdout:
        print(p.stdout[-3000:], p.stderr[-3000:]); sys.exit(1)
    return base

KEYS = ["ms", "Ginstr", "elaboration", "typeclass inference", "type checking", "parsing"]

def med(xs):
    xs = sorted(xs)
    n = len(xs)
    return xs[n // 2] if n % 2 else (xs[n // 2 - 1] + xs[n // 2]) / 2

def stat(runs, key, base=None):
    """median, min, max of `key` over runs (minus the per-iteration baseline, if given)"""
    vals = [r.get(key, 0.0) - (b.get(key, 0.0) if base else 0.0)
            for r, b in zip(runs, base or runs)]
    return med(vals), min(vals), max(vals)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("-n", type=int, default=3, help="interleaved repetitions")
    ap.add_argument("--json")
    ap.add_argument("files", nargs="+")
    a = ap.parse_args()
    results = {}
    for src in a.files:
        base = prepare(os.path.abspath(src))
        variants = ["empty", "surface", "raw"]
        # an optional hand-written raw variant, e.g. from real/cfsg_hand.py
        if os.path.exists(f"{base}_hand.lean"): variants.append("hand")
        runs = {v: [] for v in variants}
        # interleave the variants, so that load changes affect all of them alike
        for _ in range(a.n):
            for v in variants:
                runs[v].append(run_lean(f"{base}_{v}.lean"))
        sizes = {v: os.path.getsize(f"{base}_{v}.lean") for v in variants[1:]}
        results[os.path.basename(base)] = {"runs": runs, "bytes": sizes}
        print(f"== {os.path.basename(base)}  ({', '.join(f'{v} {b} B' for v, b in sizes.items())}, n={a.n})")
        print(f"   {'':8} {'Ginstr (−empty)':>24} {'wall ms (−empty)':>24} {'elab ms':>9} {'TC ms':>9} {'kernel ms':>9}")
        for v in variants[1:]:
            gi = stat(runs[v], "Ginstr", runs["empty"])
            ms = stat(runs[v], "ms", runs["empty"])
            el = stat(runs[v], "elaboration")[0]
            tc = stat(runs[v], "typeclass inference")[0]
            kc = stat(runs[v], "type checking")[0]
            print(f"   {v:8} {gi[0]:9.2f} [{gi[1]:6.2f}, {gi[2]:6.2f}] {ms[0]:9.0f} [{ms[1]:6.0f}, {ms[2]:6.0f}] "
                  f"{el:9.1f} {tc:9.1f} {kc:9.1f}")
        sys.stdout.flush()
    if a.json:
        json.dump(results, open(a.json, "w"), indent=1)

main()
