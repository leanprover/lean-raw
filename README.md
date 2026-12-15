# Raw Lean

Raw terms `raw⟦ … ⟧`, a fast, fully explicit input format for Lean terms, are part of Lean from
v4.38.0 on ([leanprover/lean4#16919](https://github.com/leanprover/lean4/pull/16919)). This
package is a preview that offers the same feature on Lean v4.36.0 and v4.37.0. When moving to
v4.38.0 or later, remove the dependency on this package and the `import RawLean`; the raw terms
themselves stay as they are.

```lean
import RawLean

def t : Nat := raw⟦
  raw_let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat));
  fun x : @Nat => ($add x x) ⟧
```

The body of `raw⟦ … ⟧` is read as one opaque token and parsed by a hand-written
recursive-descent parser directly into `Expr`: no `Syntax` tree, no macro expansion, no
unification, no typeclass resolution, no coercions, no elaboration of numerals. The grammar is
described in the module docstring of [`RawLean/Parser.lean`](RawLean/Parser.lean).

## Relation to Lean core

The implementation and tests are copied from Lean core by `script/sync_from_core.py
LEAN4_CHECKOUT`: `RawLean/{Lexer,Subst,Case,Check,Parser,Delab,Roundtrip,RawRefine}.lean` and
`tests/` are the core files, with module headers turned into package imports, in core's namespace
`Lean.Elab.RawTerm`. Only these parts differ, as v4.36.0 and v4.37.0 lack what Lean v4.38.0
changes in core:
* `RawLean/Elab.lean` declares the syntax with `syntax`/`@[term_parser]` instead of builtin
  parsers, and wraps `raw⟦ … ⟧` and `show_raw_term` in `no_implicit_lambda%` instead of extending
  `blockImplicitLambda`; the elaborators are core's.
* `RawLean/Sym.lean` declares `refine raw⟦ … ⟧` in `sym =>` mode itself, since the general
  `refine` in `sym =>` mode (leanprover/lean4#16918) is new in v4.38.0.
* Byte array literals `b"…"` are not available, as these releases have no
  `Literal.byteArrayVal`; `script/sync_from_core.py` lists these adaptations in `COMPAT`.

The package's `lean-toolchain` is v4.36.0; it builds and passes its tests unchanged on v4.37.0.

## Entry points

* `raw⟦ … ⟧`: the term elaborator; use it with `refine` if it has holes.
* `sym => refine raw⟦ … ⟧`: the holes become `sym` goals, sharing the preprocessed local context
  of the binders above them.
* `show_raw_term e` (term) and `show_raw_term tac` (tactic): like `show_term`, suggest
  `raw⟦ … ⟧`, resp. `exact raw⟦ … ⟧` or `refine raw⟦ … ⟧` with the remaining goals as typed
  holes. Auxiliary declarations created on the way (matchers, proofs abstracted by `omega` or
  `grind`) are inlined.
* `#print raw c`: the type and value of the constant `c` as raw terms, for debugging.
* `set_option raw.check true`: type check each raw term right away, reporting type errors at
  the innermost ill-typed subterm.

## Examples

From the tests (all checked):

```lean
-- Bind each overloaded operation once (instances explicit, or found once by `?[]`)
def poly : Rat → Rat → Rat := raw⟦
  raw_let $add := (@HAdd.hAdd.{0,0,0} @Rat @Rat @Rat (?[] : (@HAdd.{0,0,0} @Rat @Rat @Rat)));
  raw_let $mul := (@HMul.hMul.{0,0,0} @Rat @Rat @Rat (@instHMul.{0} @Rat @Rat.instMul));
  fun (x y : @Rat) => ($add ($mul x x) ($add ($mul x y) ($mul y y))) ⟧

-- Numerals: a meta-let with a literal parameter
  raw_let $q := fun n : @Nat => (@OfNat.ofNat.{0} @Rat n (@Rat.instOfNat n));
  … ($q 3) … ($q 42) …

-- Long chains in the last argument: `(f a <| g b <| …)` is `(f a (g b …))`
example : raw⟦ (@List.cons.{0} @Nat 1 <| @List.cons.{0} @Nat 2 <| @List.nil.{0} @Nat) ⟧ = [1, 2] := rfl

-- Case analysis: explicit scrutinee type, motive and motive universe; a non-dependent
-- motive is given by its return type, a dependent one as a `fun`
def pred' : Nat → Nat := raw⟦ fun n : @Nat =>
  case.{1} n : @Nat returns @Nat { zero => 0 | succ m => m } ⟧
def toFin (n : Nat) : Fin (n + 1) := raw⟦
  case.{1} n : @Nat motive fun k : @Nat => (@Fin (@Nat.succ k))
  { zero => (@Fin.mk 1 0 (@Nat.zero_lt_one)) | succ m => (@Fin.last (@Nat.succ m)) } ⟧
-- a catch-all `_` makes it a sparse `casesOn`
def getD (o : Option Nat) : Nat := raw⟦
  case.{1} o : (@Option.{0} @Nat) returns @Nat { some x => x | _ => 42 } ⟧

-- A VC: one raw proof skeleton; the typed holes become `sym` goals sharing the binders' context
theorem vc : ∀ a b : Nat, a + b = b + a ∧ a ≤ a + b := by
  sym =>
    refine raw⟦
      raw_let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (?[] : (@HAdd.{0,0,0} @Nat @Nat @Nat)));
      fun (a b : @Nat) =>
        raw_let $comm := (@Eq.{1} @Nat ($add a b) ($add b a));
        raw_let $le := (@LE.le.{0} @Nat (?[] : (@LE.{0} @Nat)) a ($add a b));
        (@And.intro $comm $le (?comm : $comm) (?le : $le)) ⟧
    finish
    finish

-- Small side goals solved in place
theorem t : ∀ n : Nat, n + 0 = n :=
  raw⟦ fun n : @Nat => (?(simp) : (@Eq.{1} @Nat (@Nat.add n 0) n)) ⟧

-- Raw syntax of an existing term
example : Rat → Rat := show_raw_term fun x => x * x + 3 / 4
```

## Tests

`lake build && script/test.sh`. The tests are core's; `tests/bench/` are its benchmarks, which
also run as tests (set `TEST_BENCH=1` for the benchmark sizes).

## Benchmarks

See `bench/` (a separate lake package depending on Mathlib, whose packages live in `_tmp/`).
`bench/bench.py X.lean` exports the declarations listed in `-- EXPORT:` to raw terms with the
delaborator and compares elaboration of the surface file with the raw file. Results:
[`bench/RESULTS.md`](bench/RESULTS.md).

## License

Apache 2.0, see `LICENSE`.
