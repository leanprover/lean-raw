# Raw terms: benchmark results

Setup: Lean v4.36.0, Mathlib v4.36.0, this package (synced with leanprover/lean4#16919)
precompiled (`--load-dynlib`). Each benchmark file is run as a whole; the surface file, the raw
file (the same declarations exported with `exprToRaw`, see `bench.py`) and an imports-only file
are run interleaved, 3 times each. The numbers are user-space instructions minus the
imports-only file's (median, G instructions); the spread between runs is below 0.5%. Theorem
proofs are `sorry` in both variants, so only statements and definitions are elaborated. Raw
numbers are rounded to two decimals, so ratios with small raw numbers are approximate.

Reproduce: `cd bench && lake exe cache get && lake build && ./bench.py -n 3 real/*.lean` (or a
generated file, see `gen/poly.py`; `real/get_cfsg_nt44.py` downloads the CFSG data).

## Real-world declarations

Declarations with expensive term elaboration from Mathlib, Counterexamples and TauCeti, as
written (`plain`) and with the TauCeti workaround for numeric exponents
``macro_rules | `($a ^ $n:num) => `(rightact% HPow.hPow $a ($n : ℕ))`` (`ℕ-exp`), which avoids
the default-instance problem and is the honest fast baseline for the surface elaborator.

| file | surface bytes | raw bytes | surface G instr. | raw G instr. | speedup | surface wall | raw wall |
|---|---:|---:|---:|---:|---:|---:|---:|
| TauCeti addition law, plain | 29.6 k | 73.6 k | 626.33 | 1.14 | 549× | 62.6 s | 0.14 s |
| TauCeti addition law, ℕ-exp | 29.7 k | 73.6 k | 10.36 | 1.14 | 9× | 1.04 s | 0.13 s |
| Projective `dblX`/`negDblY`, plain | 5.2 k | 20.5 k | 54.80 | 0.15 | 365× | 5.2 s | 0.11 s |
| Projective `dblX`/`negDblY`, ℕ-exp | 5.2 k | 20.5 k | 2.68 | 0.15 | 18× | 0.30 s | 0.06 s |
| `addSubMapCoeff`, plain | 3.1 k | 24.7 k | 21.18 | 0.21 | 101× | 2.1 s | 0.05 s |
| `addSubMapCoeff`, ℕ-exp | 3.2 k | 24.7 k | 6.78 | 0.22 | 31× | 0.70 s | 0.29 s |
| Jacobian `negAddY`, plain | 1.7 k | 6.5 k | 4.49 | 0.19 | 24× | 0.48 s | 0.03 s |
| Jacobian `negAddY`, ℕ-exp | 1.7 k | 6.5 k | 1.48 | 0.19 | 8× | 0.20 s | 0.05 s |
| `cyclotomic 105 ℤ = …`, plain | 0.5 k | 2.8 k | 8.51 | 0.02 | ~400× | 0.76 s | < 0.03 s |
| `cyclotomic 105 ℤ = …`, ℕ-exp | 0.6 k | 2.8 k | 3.02 | 0.02 | ~150× | 0.29 s | < 0.03 s |
| eight squares identity, plain | 1.4 k | 3.6 k | 1.67 | 0.04 | 42× | 0.15 s | < 0.03 s |
| eight squares identity, ℕ-exp | 1.5 k | 3.6 k | 0.43 | 0.04 | 11× | 0.05 s | < 0.03 s |

Sources: TauCeti `AlgebraicGeometry/EllipticCurve/Projective/AdditionLaw/Basic.lean`;
Mathlib `AlgebraicGeometry/EllipticCurve/{Projective/Formula,Affine/AddSubMap,Jacobian/Formula}.lean`,
`Counterexamples/Cyclotomic105.lean`, `Algebra/Ring/Identities.lean`. Wall times are noisy on this
shared machine below a few hundred milliseconds. In the surface runs, most of the time is
typeclass inference (e.g. 56.9 of 62.6 s for the TauCeti file as written).

## Synthetic polynomials

`gen/poly.py N 2 R`: two statements `P = P'` in `x y z : R` with N monomials per side, integer
coefficients (over ℝ, about 30% of them rationals), exponents 0–4.

| N | ℝ surface | ℝ raw | ℝ speedup | ℤ surface | ℤ raw | ℤ speedup |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 1.78 | 0.03 | ~60× | 2.27 | 0.03 | ~75× |
| 20 | 24.20 | 0.06 | ~400× | 22.26 | 0.04 | ~550× |
| 80 | 430.06 | 0.14 | ~3000× | 418.44 | 0.08 | ~5000× |

The surface elaborator is superlinear here, the raw terms linear.

## CFSG certificate data

`NT44Model/Inputs.lean` from [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG) (commit
69cb972f), prepared by `real/get_cfsg_nt44.py`: a 4.7 MB self-contained file with two structures
and 5,911 definitions, almost all large `Array Nat` / `List Int` literals. The `_nc` variant makes
every definition `noncomputable`, to separate the cost of code generation.

| variant | surface G instr. | raw G instr. | speedup | surface wall | raw wall |
|---|---:|---:|---:|---:|---:|
| as is | 1895.77 | 613.22 | 3.1× | 186 s | 51 s |
| `noncomputable` | 1365.96 | 82.69 | 16.5× | 138 s | 7.9 s |

Code generation for the computable definitions costs about 530 G instructions in both variants
and dominates the raw run. The raw text is 4.9× the surface text.

## Parser throughput and other tests

`tests/bench/ListLiterals.lean` and `tests/bench/Roundtrip.lean` (the PR's benchmarks; run with
`TEST_BENCH=1`) measure parser throughput on long lists of numerals and printing/parsing time
on `Init`/`Std` modules.
