#!/usr/bin/env python3
"""Instruction counts for `raw_refine` with many holes (see gen/holes.py).

usage: holes_bench.py [-n REPS] K...
For each K, three variants of the K-level, 5-holes-per-level statement are run interleaved:
  base     -- the statement, proof `sorry`
  shared   -- `raw_refine`, holes share the preprocessed local context (default)
  perhole  -- `raw_refine` with `raw.sym.preprocessPerHole` (Sym.preprocessMVar on every hole)
All goals are closed with `admit`, and kernel checking is off (`debug.skipKernelTC`), so the
difference to `base` is the cost of `raw_refine` (plus `admit` and instantiating the proof).
"""
import os, re, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "_tmp", "bench", "holes")
os.makedirs(OUT, exist_ok=True)
args = sys.argv[1:]
n = 3
if args[:1] == ["-n"]: n = int(args[1]); args = args[2:]
import importlib.util
spec = importlib.util.spec_from_file_location("bench", os.path.join(HERE, "bench.py"))
# reuse run_lean from bench.py without running its main()
src = open(os.path.join(HERE, "bench.py")).read().replace("\nmain()\n", "\n")
g = {"__file__": os.path.join(HERE, "bench.py"), "__name__": "benchlib"}
exec(compile(src, "bench.py", "exec"), g)
run_lean, med = g["run_lean"], g["med"]
for K in map(int, args):
    text = subprocess.check_output([sys.executable, os.path.join(HERE, "gen", "holes.py"), str(K), "5"], text=True)
    text = text.replace("    repeat finish", "    all_goals admit")
    # the kernel check of the final proof would dominate and is the same in all variants
    text = text.replace("set_option maxHeartbeats 0", "set_option maxHeartbeats 0\nset_option debug.skipKernelTC true")
    stmt_end = text.index(":= by\n")
    files = {
        "base": text[:stmt_end] + ":= sorry\n",
        "shared": text,
        "perhole": text.replace("set_option maxHeartbeats 0", "set_option maxHeartbeats 0\nset_option raw.sym.preprocessPerHole true"),
    }
    paths = {}
    for v, t in files.items():
        paths[v] = os.path.join(OUT, f"holes_{K}_{v}.lean")
        open(paths[v], "w").write(t)
    runs = {v: [] for v in files}
    for _ in range(n):
        for v in files:
            runs[v].append(run_lean(paths[v], profile=False))
    for v in ["shared", "perhole"]:
        d = [r["Ginstr"] - b["Ginstr"] for r, b in zip(runs[v], runs["base"])]
        print(f"K={K:4d} ({5*K} holes) {v:8} {med(d):7.2f} Ginstr  [{min(d):.2f}, {max(d):.2f}]", flush=True)
