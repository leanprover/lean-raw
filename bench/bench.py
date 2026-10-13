#!/usr/bin/env python3
"""Benchmark harness: surface Lean vs. raw Lean.

usage: bench.py [-n REPS] SURFACE.lean...

Each SURFACE.lean must start with its imports and contain a line `-- EXPORT: name₁ name₂ …`
naming the declarations to export. For each file we
  1. generate X_raw.lean (via `#raw_export`, i.e. the raw delaborator),
  2. generate X_surface.lean (same, but also importing RawLean) and X_empty.lean (imports only),
  3. run each REPS times with `lean --profile` under `perf stat` and report the minimum.
"""
import argparse, os, re, subprocess, sys, json

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean")
PERF = "/run/current-system/sw/bin/perf"

def lean_env():
    lp = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=HERE, text=True).strip()
    libdir = os.path.join(HERE, "..", ".lake", "build", "lib", "lean")
    dynlibs = [f"--load-dynlib={os.path.join(libdir, f)}" for f in sorted(os.listdir(libdir)) if f.endswith(".so")]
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
    hdr = "\\n".join(imports) + "\\nimport RawLean\\n\\n"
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

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("-n", type=int, default=3)
    ap.add_argument("--json")
    ap.add_argument("files", nargs="+")
    a = ap.parse_args()
    results = {}
    for src in a.files:
        base = prepare(os.path.abspath(src))
        row = {}
        for variant in ["empty", "surface", "raw"]:
            runs = [run_lean(f"{base}_{variant}.lean") for _ in range(a.n)]
            row[variant] = {k: min(r.get(k, 0.0) for r in runs) for k in KEYS}
        sizes = {v: os.path.getsize(f"{base}_{v}.lean") for v in ["surface", "raw"]}
        results[os.path.basename(base)] = {"runs": row, "bytes": sizes}
        e, s, r = row["empty"], row["surface"], row["raw"]
        print(f"== {os.path.basename(base)}  (surface {sizes['surface']} B, raw {sizes['raw']} B)")
        print(f"   {'':10} {'total-empty ms':>15} {'Ginstr-empty':>13} {'elab ms':>9} {'TC ms':>9} {'kernel ms':>9} {'parse ms':>9}")
        for name, x in [("surface", s), ("raw", r)]:
            print(f"   {name:10} {x['ms']-e['ms']:15.0f} {x['Ginstr']-e['Ginstr']:13.2f} {x['elaboration']:9.1f} "
                  f"{x['typeclass inference']:9.1f} {x['type checking']:9.1f} {x['parsing']:9.1f}")
        sys.stdout.flush()
    if a.json:
        json.dump(results, open(a.json, "w"), indent=1)

main()
