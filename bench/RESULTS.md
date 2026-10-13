# Raw Lean pilot: benchmark results

Setup: Lean v4.35.0, Mathlib v4.35.0, RawLean precompiled (`--load-dynlib`). Each benchmark file is
run as a whole (`lean --profile`, under `perf stat`). *Ginstr* is user-space instructions minus an
import-only baseline file. *elab/TC* are the profiler's `elaboration` and `typeclass inference`
categories. The raw variant is produced from the elaborated surface declarations by the raw
delaborator (`#raw_export`), so both variants yield the same declarations. Theorem proofs are `sorry`
in both variants: we measure statement/definition elaboration only.

Reproduce: `cd bench && ./bench.py real/*.lean` (or a generated file, see `gen/poly.py`).

## Real-world declarations

Candidates found by profiling Mathlib, Archive, Counterexamples, MathlibTest and TauCeti for
declarations with expensive term elaboration. `plain` is the original source; `macro` adds the
TauCeti workaround `macro_rules | `($a ^ $n:num) => `(rightact% HPow.hPow $a ($n : ℕ))`, which
avoids the default-instance problem for numeric exponents. That variant is the honest fast
baseline for the standard elaborator.

| file | surface bytes | raw bytes | surface Ginstr | surface elab + TC ms | raw Ginstr | raw elab ms |
|---|---:|---:|---:|---:|---:|---:|
| TauCeti addition law, plain | 29.6 k | 872 k | 620.8 | 7180 + 63700 | 2.44 | 124 |
| TauCeti addition law, ℕ-exp | 29.7 k | 872 k | 11.0 | 474 + 153 | 2.44 | 120 |
| Projective `dblX`/`negDblY`, plain | 5.2 k | 163 k | 54.5 | 330 + 4620 | 0.35 | 12.7 |
| Projective `dblX`/`negDblY`, ℕ-exp | 5.2 k | 163 k | 3.0 | 95 + 58 | 0.34 | 13.4 |
| `addSubMapCoeff`, plain | 3.1 k | 172 k | 21.3 | 155 + 1760 | 0.42 | 15.3 |
| `addSubMapCoeff`, ℕ-exp | 3.2 k | 172 k | 7.0 | 84 + 412 | 0.42 | 15.5 |
| Jacobian `negAddY`, plain | 1.7 k | 30 k | 4.6 | 33 + 292 | 0.23 | 3.4 |
| Jacobian `negAddY`, ℕ-exp | 1.7 k | 30 k | 1.7 | 26 + 36 | 0.23 | 4.7 |
| `cyclotomic 105 ℤ = …`, plain | 0.5 k | 2.9 k | 7.2 | 57 + 587 | 0.02 | 1.3 |
| `cyclotomic 105 ℤ = …`, ℕ-exp | 0.6 k | 2.9 k | 2.3 | 31 + 160 | 0.02 | 1.2 |
| eight squares identity, plain | 1.4 k | 34 k | 1.7 | 21 + 128 | 0.09 | 4.1 |
| eight squares identity, ℕ-exp | 1.5 k | 34 k | 0.45 | 17 + 8 | 0.09 | 5.4 |

Sources: TauCeti `AlgebraicGeometry/EllipticCurve/Projective/AdditionLaw/Basic.lean`;
Mathlib `AlgebraicGeometry/EllipticCurve/{Projective/Formula,Affine/AddSubMap,Jacobian/Formula}.lean`,
`Counterexamples/Cyclotomic105.lean`, `Algebra/Ring/Identities.lean`.

## Synthetic polynomials

`gen/poly.py N 2 R`: two statements `P = P'` in `x y z : R` with N monomials per side (integer
coefficients, ~30% rationals over ℝ, exponents 0–4).

| N | ℝ surface Ginstr | ℝ surface elab+TC ms | ℝ raw Ginstr | ℝ raw elab ms | ℤ surface Ginstr | ℤ surface elab+TC ms | ℤ raw Ginstr | ℤ raw elab ms |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 1.8 | 28 + 222 | 0.03 | 1.8 | 2.3 | 25 + 197 | 0.03 | 1.6 |
| 10 | 8.0 | 62 + 683 | 0.04 | 2.4 | 7.6 | 78 + 740 | 0.04 | 1.6 |
| 20 | 23.9 | 326 + 2910 | 0.07 | 2.9 | 22.0 | 237 + 2210 | 0.04 | 2.1 |
| 40 | 92.6 | 1340 + 11300 | 0.10 | 3.4 | 102.3 | 1330 + 11500 | 0.05 | 2.8 |
| 80 | 425.2 | 5890 + 48400 | 0.18 | 5.7 | 414.1 | 4640 + 41500 | 0.09 | 3.6 |

The surface elaborator is quadratic here (×4–4.5 per doubling) and exceeds the default
`maxRecDepth` beyond ~60 terms per side; raw is linear.

## Parser throughput

In-process (`#raw_parse_bench`), on the 870 kB raw TauCeti file: 22.6 ms per pass, ≈ 38 MB/s
(after an ASCII fast path in the identifier scanner; 22 MB/s before). Lean's own parser spends
21–27 ms on the 30 kB surface file (≈ 1.2 MB/s). In the whole-file run of the raw file, our parser
is ≈ 1.5% of the samples; the rest of the raw file's cost is Lean's declaration pipeline
(code generation for computable defs ≈ 70 ms, `shareCommon` ≈ 44 ms, kernel ≈ 19 ms, linters).

## Holes

`gen/holes.py K 5`: VC-shaped statement `∀ x0, C0 ∧ ∀ x1, C1 ∧ …` with K levels and 5 conjuncts
each. The raw proof leaves one hole per conjunct (5K holes at depths 1..K), refined with
`raw_refine` in `sym =>` mode. Times are for `raw_refine` alone.

| K (holes) | per hole: `elimMVarDeps` + `Sym.preprocessMVar` (first version) | shared context, direct `?n xs` |
|---:|---:|---:|
| 200 (1000) | 111 ms | 33 ms |
| 400 (2000) | 553 ms | 77 ms |
| 800 (4000) | — | 196 ms |

For comparison, `set_option raw.sym.preprocessPerHole true` (direct `?n xs`, but
`Sym.preprocessMVar` per hole): 49 / 151 / 494 ms. What remains is O(depth) per hole, for the
`?n x₁ … xₙ` application and `?n`'s type, which is inherent to the delayed-assignment encoding.
Closing all goals with `finish` takes 0.33 / 1.26 / 4.85 s.

## Delaborator roundtrip

`#raw_roundtrip_env`: delaborate the type and value of every constant, parse, compare (`==`,
modulo `mdata`).

* `Init` (65,972 constants, 129,889 terms): all roundtrip.
* Mathlib, 50,000 constants (pseudo-random sample by name hash, 98,863 terms): 98,721 roundtrip.
  The other 142 exceed the 20 MB output budget, mostly auxiliary proofs (`_proof_n`) in category
  theory. Their DAGs share large *open* subterms, which the delaborator prints as trees (only
  closed subterms become meta-lets). There were no parse errors and no mismatches.

## Observations

* The speedup comes from skipping elaboration (typeclass inference, unification, default
  instances, coercions), not from faster parsing: Lean's parser costs only milliseconds on these
  files.
* Raw text is 5–30× larger than surface text. The causes are:
  * numerals: each `(865 : ℝ)` becomes `OfNat.ofNat ℝ 865 (instOfNatAtLeastTwo …)` with a chain
    of `Nat.AtLeastTwo` instances mentioning `864` and `863`;
  * open subterms (such as `P x`) are not shared.

  Shared numerals are now handled: closed subterms that differ only in their literals become a
  parametric meta-let, e.g. `($ofNat 865 864 863)`. That halves the synthetic ℝ files (61 kB →
  31 kB for N = 80). It does not help TauCeti (872 kB), where numerals and instance chains
  mention the bound ring `R` and so are open terms.
  The remaining fix is delaborator meta-lets placed at binder depth, which are also needed to
  delaborate the 0.14% of Mathlib terms that are currently too large.
* Lean decides whether to insert implicit lambdas from the syntax kind, before any term
  elaborator runs, but after macro expansion. `raw⟦…⟧` is therefore a macro for
  `no_implicit_lambda% raw_core⟦…⟧`, so a raw term never gets implicit lambdas wrapped around it.
