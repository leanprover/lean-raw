# Raw Lean pilot: benchmark results

Setup: Lean v4.35.0, Mathlib v4.35.0, RawLean precompiled (`--load-dynlib`). Each benchmark
file is run as a whole under `perf stat`. The surface, raw and import-only baseline files are run
interleaved, 3 times each.

* **Primary metric:** user-space instructions minus the baseline file's (*Ginstr*, median). They
  are stable: the largest spread between runs is in the last column, and is below 0.4% of the
  measured value.
* **Wall time:** too noisy on this shared machine for differences below a few seconds, so it is
  not reported here (`bench.py` prints it as median [min, max]).
* **Phase times:** the profiler's `elaboration` and `typeclass inference` times (medians) are
  indicative only.

The raw variant is produced from the elaborated surface declarations by the raw delaborator
(`#raw_export`), so both variants yield the same declarations. Theorem proofs are `sorry` in both:
we measure statement and definition elaboration only. Raw Ginstr is for the whole raw file,
including Lean's declaration pipeline (code generation for computable defs, kernel, linters).

Reproduce: `cd bench && ./bench.py -n 3 real/*.lean` (or a generated file, see `gen/poly.py`).

## Real-world declarations

The candidates were found by profiling Mathlib, Archive, Counterexamples, MathlibTest and TauCeti
for declarations with expensive term elaboration.
* `plain` is the original source.
* `ℕ-exp` adds the TauCeti workaround
  ``macro_rules | `($a ^ $n:num) => `(rightact% HPow.hPow $a ($n : ℕ))``, which avoids the
  default-instance problem for numeric exponents. This variant is the honest fast baseline for
  the standard elaborator.

| file | surface bytes | raw bytes | surface Ginstr | raw Ginstr | ratio | surface elab+TC ms | raw elab ms | max spread Ginstr |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| TauCeti addition law, plain | 29.6 k | 85.0 k | 620.51 | 1.26 | 492× | 74430 | 20.0 | 0.30 |
| TauCeti addition law, ℕ-exp | 29.7 k | 85.0 k | 10.97 | 1.26 | 9× | 1181 | 35.5 | 0.01 |
| Projective `dblX`/`negDblY`, plain | 5.2 k | 21.1 k | 54.52 | 0.162 | 336× | 6866 | 8.8 | 0.02 |
| Projective `dblX`/`negDblY`, ℕ-exp | 5.2 k | 21.1 k | 2.96 | 0.165 | 18× | 269 | 8.0 | 0.00 |
| `addSubMapCoeff`, plain | 3.1 k | 24.1 k | 21.33 | 0.235 | 91× | 3652 | 10.9 | 0.01 |
| `addSubMapCoeff`, ℕ-exp | 3.2 k | 24.1 k | 7.03 | 0.235 | 30× | 685 | 10.6 | 0.00 |
| Jacobian `negAddY`, plain | 1.7 k | 6.7 k | 4.64 | 0.203 | 23× | 380 | 3.4 | 0.00 |
| Jacobian `negAddY`, ℕ-exp | 1.7 k | 6.7 k | 1.68 | 0.203 | 8× | 74 | 2.7 | 0.00 |
| `cyclotomic 105 ℤ = …`, plain | 0.5 k | 2.2 k | 7.23 | 0.022 | 329× | 1647 | 1.8 | 0.00 |
| `cyclotomic 105 ℤ = …`, ℕ-exp | 0.6 k | 2.2 k | 2.28 | 0.017 | 133× | 475 | 4.3 | 0.01 |
| eight squares identity, plain | 1.4 k | 3.5 k | 1.66 | 0.038 | 43× | 144 | 1.6 | 0.00 |
| eight squares identity, ℕ-exp | 1.5 k | 3.5 k | 0.454 | 0.038 | 12× | 30 | 1.6 | 0.00 |

Sources: TauCeti `AlgebraicGeometry/EllipticCurve/Projective/AdditionLaw/Basic.lean`;
Mathlib `AlgebraicGeometry/EllipticCurve/{Projective/Formula,Affine/AddSubMap,Jacobian/Formula}.lean`,
`Counterexamples/Cyclotomic105.lean`, `Algebra/Ring/Identities.lean`.

## CFSG certificate data

`NT44Model/Inputs.lean` from [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG) (commit
69cb972f, `Certificates/Data/NT44Model/Inputs.lean`), downloaded and prepared by
`real/get_cfsg_nt44.py`. It is a 4.7 MB self-contained file: two structures and 5,911 definitions,
almost all large `Array Nat` / `List Int` literals.
* The benchmark copy drops `module`, `public section` and `@[expose]`, so that it can import
  RawLean.
* The structures are copied verbatim into the raw file (`-- RAW-PRELUDE-END`).
* The `_nc` variant makes every definition `noncomputable`. This changes semantics; it is only there
  to separate the cost of code generation.

* The `hand` variant (`real/cfsg_hand.py`) is the raw file one would write directly. It has
  file-level `raw_meta`s per element type, list cells taking the literal and the tail
  (`($n 248 tl)`), plain `cons` chains, and surface signatures. The delaborator export instead
  repeats its meta-lets in every definition, writes `($cons ($ofNat 248) …)`, and keeps the
  `have` chunks the surface elaborator puts into long list literals. Both raw variants evaluate
  `inputs ()` to the same value as the surface file.

| variant | surface | raw export | hand raw | ratio surface / hand |
|---|---:|---:|---:|---:|
| bytes | 4.70 M | 22.8 M | 7.90 M | |
| Ginstr, as is | 1996.1 | 638.7 | 627.3 | 3.2× |
| Ginstr, `noncomputable` | 1440.9 | 84.6 | 82.1 | 17.5× |
| Ginstr, code generation (difference) | 555.1 | 554.1 | 545.2 | |

* **Code generation** (LCNF and IR) for the computable definitions costs about 550 G instructions
  in all variants. It dominates the raw runs and limits the whole-file speedup to 3×. Flat
  `cons` chains (up to 448 deep) cost it nothing extra compared with the `have`-chunked lists.
* **Without code generation:** elaboration and typeclass inference (about 150 s by the profiler)
  are replaced by 3–4 s of raw elaboration. The hand variant elaborates its surface signatures.
  It is still slightly cheaper overall, because it builds smaller terms and has less to parse.
* **Original module file:** measured once without baseline subtraction (it has no imports), it
  takes 1731 G instructions.
* **Raw text:** the export is 4.8× the surface size, the hand variant 1.7×. A delaborator that
  parametrises meta-lets over non-literal subterms, too, would close most of that gap.

## Synthetic polynomials

`gen/poly.py N 2 R`: two statements `P = P'` in `x y z : R` with N monomials per side. Coefficients
are integers, about 30% of them rationals over ℝ; exponents are 0–4.

| N | ℝ surface Ginstr | ℝ raw Ginstr | ℝ raw bytes | ℤ surface Ginstr | ℤ raw Ginstr | ℤ raw bytes |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 1.77 | 0.038 | 6.1 k | 2.25 | 0.032 | 3.6 k |
| 10 | 8.01 | 0.048 | 9.6 k | 7.59 | 0.036 | 5.4 k |
| 20 | 23.92 | 0.062 | 12.3 k | 22.01 | 0.037 | 7.2 k |
| 40 | 92.51 | 0.094 | 19.8 k | 102.30 | 0.049 | 10.9 k |
| 80 | 425.47 | 0.153 | 31.7 k | 413.99 | 0.080 | 18.3 k |

* The surface elaborator is quadratic here, growing ×4–4.5 per doubling, and it exceeds the
  default `maxRecDepth` beyond about 60 terms per side.
* Raw is linear.

## Parser throughput

In-process (`#raw_parse_bench`, `perf stat` difference between 101 and 1 passes, 3 runs): parsing
the 30 raw blocks of the TauCeti file (83 kB) and building their `Expr`s takes 52.7 M instructions
per pass (identical in all runs; about 4 ms). The surface elaboration of the same declarations
takes 10.97 G instructions with the ℕ-exponent workaround and 620 G without it.

In the whole-file run, the rest of the raw file's cost is Lean's declaration pipeline: code
generation for computable defs, `shareCommon`, kernel and linters.

## Holes

`gen/holes.py K 5`: a VC-shaped statement `∀ x0, C0 ∧ ∀ x1, C1 ∧ …` with K levels and 5 conjuncts
each. The raw proof has one typed hole per conjunct, so 5K holes at depths 1..K, and is refined
with `raw_refine` in `sym =>` mode. All goals are then closed with `admit`.

`holes_bench.py` reports G instructions relative to the statement with a `sorry` proof (3 runs,
spread below 0.1). This includes `admit` and instantiating the proof; kernel checking is off
(`debug.skipKernelTC`), because the kernel check of the final proof (about 1.8 s at K = 800)
would dominate and is the same in both variants.

| K (holes) | shared context | per hole `Sym.preprocessMVar` (`raw.sym.preprocessPerHole`) |
|---:|---:|---:|
| 200 (1000) | 1.17 | 1.46 |
| 400 (2000) | 2.67 | 3.90 |
| 800 (4000) | 6.71 | 11.59 |

* The first version, which also built every hole with `elimMVarDeps`, was roughly 3× slower
  again at K = 400 by profiler wall time.
* What remains is O(depth) per hole, for the `?n x₁ … xₙ` application and `?n`'s type. That is
  inherent to the delayed-assignment encoding.

## Delaborator roundtrip

`#raw_roundtrip_env`: delaborate the type and value of every constant, parse, compare (`==`,
modulo `mdata`).

* `Init` (65,972 constants, 129,889 terms): all roundtrip.
* Mathlib, 50,000 constants (pseudo-random sample by name hash, 98,863 terms): 98,861 roundtrip.
  The other 2 exceed the 20 MB output budget. There were no parse errors and no mismatches.
  Before open subterms were shared, 142 terms exceeded the budget and the run took 444 s instead
  of 97 s.

## Observations

* The speedup comes from skipping elaboration (typeclass inference, unification, default
  instances, coercions), not from faster parsing: Lean's parser costs only milliseconds on these
  files.
* Raw text is 2–9× larger than surface text (it was 5–30× before sharing):
  * Repeated subterms, open or closed, become meta-lets placed after the innermost binder they
    mention.
  * Subterms that differ only in their literals become meta-lets with literal parameters, e.g.
    Mathlib's ℝ numerals as `($ofNat 865 864 863)`.
  * What remains is mostly the explicit universe levels and instance arguments themselves.
* Lean decides whether to insert implicit lambdas from the syntax kind, before any term
  elaborator runs, but after macro expansion. `raw⟦…⟧` is therefore a macro for
  `no_implicit_lambda% raw_core⟦…⟧`, so a raw term never gets implicit lambdas wrapped around it.
