# Raw Lean

A prototype of a fast, fully explicit input format for Lean terms.

```lean
import RawLean

def t : Nat := raw⟦
  let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat));
  fun x : @Nat => ($add x x) ⟧
```

The body of `raw⟦ … ⟧` is read as one opaque token and parsed by a hand-written
recursive-descent parser (`RawLean/Parser.lean`) directly into `Expr`: no `Syntax` tree, no
macro expansion, no unification, no typeclass resolution, no coercions, no elaboration of numerals.
Bodies of binders are built with de Bruijn indices directly; free variables are only created
lazily when type information is needed (holes, `cases`, `let` without type).

## Grammar

Every term is self-delimiting (application always needs parentheses, binders take exactly one
term as body), so the parser decides on the first character or keyword. Whitespace is
insignificant; `-- …` and `/- … -/` are comments.

```
t ::= x                              local variable (raw binder, or local from the surrounding context)
    | @Foo.bar | @Foo.bar.{l, …}     constant, fully qualified, universe levels are mandatory
    | #3                             de Bruijn index (escape hatch)
    | 42 | "str"                     raw literals (`Expr.lit`; no `OfNat`)
    | (t t₁ … tₙ)                    application (n ≥ 0; `(t)` is just `t`)
    | fun x : t => t                 also `λ`; binder groups `fun (x y : A) {z : B} [i : C] ⦃w : D⦄ => b`
    | ∀ x : t, t                     also `forall`; same binder groups
    | Prop | Type | Type.{l} | Sort.{l}
    | let x : t := t; t              `Expr.letE`; `let x := v; b` infers the type
    | have x : t := t; t             non-dependent `letE`
    | proj @S i t                    `Expr.proj`
    | let $m := t; t                 meta-let: substituted during parsing, never in the `Expr`
    | $m                             use of a meta-let; `($m a b)` is beta-reduced if `$m` is a `fun`
    | ?h | ?h : t | ?_               named hole (type from annotation or from the expected type)
    | cases t [as y…] [with h] [return T] { c₁ x… => t | c₂ y… => t … }
    | iflet c x… := t [as y…] [with h] [return T] then t else t

l ::= n | u | (max l l) | (imax l l) | (succ l) | l+n
```

* Names: `@` = global constant, bare = local, `$` = meta-let. Constants are never
  namespace-resolved. Name components can be quoted as `«…»`; numeric components are allowed.
* Meta-lets express sharing: a closed `$m` becomes one shared `Expr` pointer. `raw_meta $m := raw⟦…⟧`
  defines a meta-let for all later raw blocks of the file.
* `cases` compiles to `T.casesOn`. Alternatives may come in any order; constructor names may be
  short (`succ`) or qualified (`@Nat.succ`). `as i… y` names the motive's index and major binders
  for a dependent `return T`. Without `return`, the motive is the expected type, generalized over
  (syntactic) occurrences of the major premise.
  `with h` binds `h : T.ctorIdx x = k` in the alternative for the `k`-th constructor.
* `iflet` compiles to a single `T.casesOn` where all other constructors share one else branch
  (continuation-passing style, the else branch occurs once). `with h` binds
  `h : T.ctorIdx x ≠ k` in the else branch.
* Holes become synthetic-opaque goals in the local context of the enclosing binders. Binders are
  turned into free variables once (lazily) and all holes below them share that local context. The
  term contains `?n x₁ … xₙ` with `?n` delayed-assigned to the hole, built directly from the
  binder stack (what `elimMVarDeps` would produce, without its dependency analysis).

## Entry points

* `raw⟦ … ⟧` — term elaborator; use with `refine` if it has holes.
* `raw_refine raw⟦ … ⟧` — tactic in `sym =>` mode; holes become `sym` goals (sharing the parent
  goal's grind state). Binder types and hole types are hash-consed with Sym's `shareCommon` as
  they are created, once per binder rather than once per hole, so the holes' local contexts
  satisfy the `SymM` invariants (checked under `set_option sym.debug true`).
* `raw_meta $m := raw⟦ … ⟧` — file-level meta-let.
* `#show_raw t`, `#show_raw_decl c` — delaborate into raw syntax (`RawLean/Delab.lean`). Closed
  subterms that occur more than once become meta-lets.
* `#raw_roundtrip c…` — delaborate, parse, compare (`==`).

## Benchmarks

See `bench/` (a separate lake package depending on Mathlib, whose packages live in `_tmp/`).
`bench/bench.py X.lean` exports the declarations listed in `-- EXPORT:` to raw syntax using the
delaborator and compares elaboration of the surface file with the raw file.

Results: [`bench/RESULTS.md`](bench/RESULTS.md).

## Next steps

* Delab: meta-lets for *open* subterms, placed at binder depth (TauCeti's raw file is mostly
  repeated instance chains and numerals over `R`; also the 0.14% too-large Mathlib terms).
* `raw_def` / `raw_theorem`: parse and `addDecl` directly, bypassing the `def` pipeline.
* Hash-cons while parsing (Sym invariants, kernel sharing).
* Maybe: literal arithmetic `{n - 1}` in meta-lets (for now: explicit literal parameters).
* Parser: name/constant cache keyed by source bytes.
* `raw_meta` across imports (persistent extension)?
* Benchmarks: real VC-generator workloads; a `raw_def` floor.
* `sym`: hole terms are `?n x₁ … xₙ` (O(depth) per hole, so quadratic for deep VCs); `finish`
  per goal also grows with depth.

## Tests

`lake build && lake env lean tests/Basic.lean && lake env lean tests/Sym.lean`

## License

Apache 2.0, see `LICENSE`.
