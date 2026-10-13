#!/usr/bin/env python3
"""Generate synthetic polynomial-identity statements over a given ring.

usage: poly.py NTERMS NDECLS RING OUT.lean [seed]
Each declaration is `theorem pN (x y z : R) : <poly> = <poly'> := sorry`, where poly' is a
reordering of poly (so the statement is true), with integer and rational coefficients.
"""
import random, sys

nterms, ndecls, ring, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
seed = int(sys.argv[5]) if len(sys.argv) > 5 else 0
rng = random.Random(seed)
vars_ = ["x", "y", "z"]
rational = ring in ("ℝ", "ℚ")

def coeff():
    n = rng.randint(1, 999)
    if rational and rng.random() < 0.3:
        return f"{n}/{rng.randint(2, 99)}"
    return str(n)

def monomial():
    parts = []
    for v in vars_:
        e = rng.randint(0, 4)
        if e == 1: parts.append(v)
        elif e > 1: parts.append(f"{v}^{e}")
    return parts

def term():
    c = coeff()
    m = monomial()
    t = " * ".join([c] + m) if m else c
    if "/" in c and m:
        t = f"({c}) * " + " * ".join(m)
    return t

with open(out, "w") as f:
    f.write("import Mathlib\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n")
    names = []
    for d in range(ndecls):
        ts = [term() for _ in range(nterms)]
        signs = [rng.choice(["+", "-"]) for _ in ts]
        def render(order):
            s = ts[order[0]] if signs[order[0]] == "+" else "-" + ts[order[0]]
            for i in order[1:]:
                s += f" {signs[i]} {ts[i]}"
            return s
        order = list(range(nterms))
        lhs = render(order)
        rng.shuffle(order)
        rhs = render(order)
        name = f"p{d}"
        names.append(name)
        f.write(f"theorem {name} (x y z : {ring}) :\n    {lhs} =\n    {rhs} := sorry\n\n")
    # for the exporter
    f.write("-- EXPORT: " + " ".join(names) + "\n")
