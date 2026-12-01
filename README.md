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
    | let x : t := t; t              `Expr.letE`
    | have x : t := t; t             non-dependent `letE`
    | proj @S i t                    `Expr.proj`
    | let $m := t; t                 meta-let: substituted during parsing, never in the `Expr`
    | $m                             use of a meta-let; `($m a b)` is beta-reduced if `$m` is a `fun`
    | ?h : t | ?_ : t                named hole of type `t`
    | ?(tac) : t                     hole of type `t`, solved right away by the tactic `tac`
    | ?[] : t                        instance of type `t`, found by typeclass resolution right away
    | cases[.{l}] t : T motive t [with h] { c₁ x… => t | c₂ y… => t … }
    | if_let[.{l}] c x… := t : T motive t [with h] then t else t

l ::= n | u | (max l l) | (imax l l) | (succ l) | l+n
```

* Names: `@` = global constant, bare = local, `$` = meta-let. Constants are never
  namespace-resolved. Name components can be quoted as `«…»`; numeric components are allowed.
* Meta-lets express sharing: a closed `$m` becomes one shared `Expr` pointer; an open one is
  lifted at most once per binder depth. `raw_meta $m := raw⟦…⟧`
  defines a meta-let for all later raw blocks of the file.
* `cases` compiles to `I.casesOn`, and everything it needs is explicit:
  * The type of the major premise, `T = (@I.{us} params… indices…)`, is given. The inductive, its
    universe levels, parameters and indices are read off its application spine.
  * The motive is given, e.g. `motive (fun (i…) (x : (@I ps i…)) => R)`.
  * The motive's universe `l` is given as `cases.{l}`; omit it if `I` only eliminates into `Prop`.

  Alternatives may come in any order; constructor names may be short (`succ`) or qualified
  (`@Nat.succ`). `with h` binds `h : I.ctorIdx x = k` in the alternative for the `k`-th
  constructor.
* `if_let` compiles to a single `I.casesOn` where all other constructors share one else branch
  (continuation-passing style, the else branch occurs once). It takes the same explicit type,
  motive and universe as `cases`. `with h` binds `h : I.ctorIdx x ≠ k` in the else branch.
* **No type inference.** The parser does no type inference, unification or normalization.
  Everything it needs is written explicitly: the types of holes and `let`s, the type of a `cases`
  scrutinee, motives and universe levels. Type correctness is left to the kernel. Since terms are
  self-delimiting, a typed hole as an argument reads `(f (?h : T) x)`.
* `set_option raw.check true` kernel-checks each raw term right away. If that fails, the term is
  parsed again recording source positions and checked bottom-up in a single pass (Meta-level,
  shared `inferType` cache, all transparency), and the error is reported at the innermost
  ill-typed subterm.
* Holes become synthetic-opaque goals in the local context of the enclosing binders. Binders are
  turned into free variables once (lazily) and all holes below them share that local context. The
  term contains `?n x₁ … xₙ` with `?n` delayed-assigned to the hole, built directly from the
  binder stack (what `elimMVarDeps` would produce, without its dependency analysis).

## Entry points

* `raw⟦ … ⟧` — term elaborator; use with `refine` if it has holes.
* `raw_refine⟦ … ⟧` — tactic in `sym =>` mode; holes become `sym` goals (sharing the parent
  goal's grind state). Binder types and hole types are hash-consed with Sym's `shareCommon` as
  they are created, once per binder rather than once per hole, so the holes' local contexts
  satisfy the `SymM` invariants (checked under `set_option sym.debug true`).
* `raw_meta $m := raw⟦ … ⟧` — file-level meta-let.
* `show_raw_term t` (term) and `show_raw_term tac` (tactic) — like `show_term`: suggest
  `raw⟦ … ⟧`, resp. `exact raw⟦ … ⟧` or `refine raw⟦ … ⟧` with the remaining goals as typed holes.
  Auxiliary declarations created while elaborating `t` or running `tac` (matchers, proofs
  abstracted by `omega` or `grind`) are inlined, since the suggestion replaces the code that
  created them.
* `#print raw c` — the type and value of the constant `c` in raw syntax, for debugging (no
  attributes or other properties of `c`).
* Delaboration (`RawLean/Delab.lean`): closed subterms that occur more than once become meta-lets.
* `#raw_roundtrip c…` — delaborate, parse, compare (`==`).

## Benchmarks

See `bench/` (a separate lake package depending on Mathlib, whose packages live in `_tmp/`).
`bench/bench.py X.lean` exports the declarations listed in `-- EXPORT:` to raw syntax using the
delaborator and compares elaboration of the surface file with the raw file.

`bench/list/run.sh [SIZES]` measures parser throughput on a long list of numerals of
configurable length, against Lean's parser and elaborator (it needs only this package).

Results: [`bench/RESULTS.md`](bench/RESULTS.md).

## Examples

From `tests/Examples.lean` (all checked):

```lean
-- Bind each overloaded operation once (instances explicit, or found once by `?[]`)
def poly : Rat → Rat → Rat := raw⟦
  let $add := (@HAdd.hAdd.{0,0,0} @Rat @Rat @Rat (?[] : (@HAdd.{0,0,0} @Rat @Rat @Rat)));
  let $mul := (@HMul.hMul.{0,0,0} @Rat @Rat @Rat (@instHMul.{0} @Rat @Rat.instMul));
  fun (x y : @Rat) => ($add ($mul x x) ($add ($mul x y) ($mul y y))) ⟧

-- Numerals: a meta-let with literal parameters
  let $q := fun n : @Nat => (@OfNat.ofNat.{0} @Rat n (@Rat.instOfNat n));
  … ($q 3) … ($q 42) …
-- (Mathlib's ℝ numerals need more literals: `($ofNat 865 864 863)`, see `show_raw_term`)

-- Meta-lets under binders, e.g. operations and numerals in an abstract ring
def twice : {R : Type} → [Lean.Grind.CommRing R] → R → R := raw⟦
  fun {R : Type} [inst : (@Lean.Grind.CommRing.{0} R)] =>
    let $add := (@HAdd.hAdd.{0,0,0} R R R (?[] : (@HAdd.{0,0,0} R R R)));  -- found via `inst`
    let $mul := (@HMul.hMul.{0,0,0} R R R (?[] : (@HMul.{0,0,0} R R R)));
    let $num := fun n : @Nat => (@OfNat.ofNat.{0} R n (?[] : (@OfNat.{0} R n)));
    fun x : R => ($add ($mul ($num 2) x) ($num 1)) ⟧

-- File-level meta-lets, shared by many declarations
raw_meta $addQ := raw⟦ (@HAdd.hAdd.{0,0,0} @Rat @Rat @Rat (?[] : (@HAdd.{0,0,0} @Rat @Rat @Rat))) ⟧
theorem comm : raw⟦ ∀ (x y : @Rat), (@Eq.{1} @Rat ($addQ x y) ($addQ y x)) ⟧ := Rat.add_comm

-- Pattern matching: explicit scrutinee type, motive and motive universe
def pred' : Nat → Nat := raw⟦ fun n : @Nat =>
  cases.{1} n : @Nat motive (fun _ : @Nat => @Nat) { zero => 0 | succ m => m } ⟧
def headOr (d : Nat) : List Nat → Nat := raw⟦ fun l : (@List.{0} @Nat) =>
  if_let.{1} cons x _ := l : (@List.{0} @Nat) motive (fun _ : (@List.{0} @Nat) => @Nat)
    with h then x else d ⟧                                  -- h : l.ctorIdx ≠ 1

-- A VC: one raw proof skeleton; the typed holes become `sym` goals sharing the binders' context
theorem vc : ∀ a b : Nat, a + b = b + a ∧ a ≤ a + b := by
  sym =>
    raw_refine⟦
      let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (?[] : (@HAdd.{0,0,0} @Nat @Nat @Nat)));
      fun (a b : @Nat) =>
        let $comm := (@Eq.{1} @Nat ($add a b) ($add b a));
        let $le := (@LE.le.{0} @Nat (?[] : (@LE.{0} @Nat)) a ($add a b));
        (@And.intro $comm $le (?comm : $comm) (?le : $le)) ⟧
    finish
    finish

-- Small side goals solved in place
theorem t : ∀ n : Nat, n + 0 = n :=
  raw⟦ fun n : @Nat => (?(simp) : (@Eq.{1} @Nat (@Nat.add n 0) n)) ⟧

-- Raw syntax of an existing term
example : Rat → Rat := show_raw_term fun x => x * x + 3 / 4
```

## Next steps

* Delab: share application patterns parametrised over non-literal subterms too, e.g.
  `($c 248 tl)` for `($cons ($ofNat 248) tl)` in big list literals (the CFSG raw file is 4.8× the
  surface text, a hand-written one 1.7×). The parameter types would have to be found by the
  delaborator.
* Hash-cons while parsing (Sym invariants, kernel sharing).
* Maybe: literal arithmetic `{n - 1}` in meta-lets (for now: explicit literal parameters).
* Parser: name/constant cache keyed by source bytes.
* `raw_meta` across imports (persistent extension)?
* `?(tac)`: the tactic text extends to the matching `)` (no string/comment awareness); it runs in
  the term elaborator's context captured at the start of the block.
* Benchmarks: real VC-generator workloads.
* `sym`: hole terms are `?n x₁ … xₙ` (O(depth) per hole, so quadratic for deep VCs); `finish`
  per goal also grows with depth.

## Tests

`lake build && for f in tests/*.lean; do lake env lean $f; done`

## License

Apache 2.0, see `LICENSE`.
