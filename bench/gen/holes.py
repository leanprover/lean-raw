#!/usr/bin/env python3
"""VC-shaped hole benchmark: `∀ x0, C0 ∧ ∀ x1, C1 ∧ …` with K levels and M conjuncts per level.

usage: holes.py K M  > out.lean
The raw proof introduces one binder per level and leaves one hole per conjunct, so holes sit at
all depths 1..K and share binder prefixes. Every goal is closed with `finish` in `sym =>` mode.
"""
import sys
K, M = int(sys.argv[1]), int(sys.argv[2])
num = lambda j: f"(@OfNat.ofNat.{{0}} @Nat {j} (@instOfNatNat {j}))"
prop = lambda x, j: f"($eq ($add {x} {num(j)}) ($add {num(j)} {x}))"
def conj(x):  # C(x) as raw, M conjuncts
    ps = [prop(x, j) for j in range(M)]
    s = ps[-1]
    for p in reversed(ps[:-1]): s = f"(@And {p} {s})"
    return s
def conjProof(x, i):
    ps = [prop(x, j) for j in range(M)]
    def go(j):
        if j == M - 1: return f"(?h{i}_{j} : {ps[j]})"
        rest = ps[-1]
        for p in reversed(ps[j+1:-1]): rest = f"(@And {p} {rest})"
        return f"(@And.intro {ps[j]} {rest} (?h{i}_{j} : {ps[j]}) {go(j+1)})"
    return go(0)
print("import RawLean\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n")
# the statement's parts, as meta-lets shared by the statement and the proof
lets = ["raw_let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat));",
        "raw_let $eq := (@Eq.{1} @Nat);",
        f"raw_let $r{K} := @True;"]
for i in reversed(range(K)):
    lets.append(f"raw_let $r{i} := ∀ x{i} : @Nat, (@And {conj(f'x{i}')} $r{i+1});")
lets = "\n  ".join(lets)
proof = "@True.intro"
for i in reversed(range(K)):
    proof = f"fun x{i} : @Nat => (@And.intro {conj(f'x{i}')} $r{i+1} {conjProof(f'x{i}', i)} {proof})"
print(f"theorem t : raw⟦\n  {lets}\n  $r0 ⟧ := by\n  sym =>\n    refine raw⟦\n  {lets}\n  {proof} ⟧")
print("    repeat finish")
