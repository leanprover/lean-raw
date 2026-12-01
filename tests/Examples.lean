import RawLean
/-! Examples of typical raw Lean usage (these are also shown in the README). -/

-- 1. Overloaded operations: bind each operation once, use it many times.
def poly1 : Rat → Rat → Rat := raw⟦
  let $add := (@HAdd.hAdd.{0,0,0} @Rat @Rat @Rat (@instHAdd.{0} @Rat @Rat.instAdd));
  let $mul := (@HMul.hMul.{0,0,0} @Rat @Rat @Rat (@instHMul.{0} @Rat @Rat.instMul));
  fun (x y : @Rat) => ($add ($mul x x) ($add ($mul x y) ($mul y y))) ⟧

-- 2. The same, letting typeclass resolution find the instances (once per meta-let).
def poly2 : Rat → Rat → Rat := raw⟦
  let $add := (@HAdd.hAdd.{0,0,0} @Rat @Rat @Rat (?[] : (@HAdd.{0,0,0} @Rat @Rat @Rat)));
  let $mul := (@HMul.hMul.{0,0,0} @Rat @Rat @Rat (?[] : (@HMul.{0,0,0} @Rat @Rat @Rat)));
  fun (x y : @Rat) => ($add ($mul x x) ($add ($mul x y) ($mul y y))) ⟧

example : poly1 = poly2 := rfl

-- 3. Numerals: a meta-let with a literal parameter, applied to raw literals.
def poly3 : Rat → Rat := raw⟦
  let $add := (@HAdd.hAdd.{0,0,0} @Rat @Rat @Rat (?[] : (@HAdd.{0,0,0} @Rat @Rat @Rat)));
  let $mul := (@HMul.hMul.{0,0,0} @Rat @Rat @Rat (?[] : (@HMul.{0,0,0} @Rat @Rat @Rat)));
  let $q := fun n : @Nat => (@OfNat.ofNat.{0} @Rat n (@Rat.instOfNat n));
  fun x : @Rat => ($add ($mul ($q 3) x) ($q 42)) ⟧

example : poly3 = fun x => 3 * x + 42 := rfl

-- 4. File-level meta-lets, shared by many declarations.
raw_meta $addQ := raw⟦ (@HAdd.hAdd.{0,0,0} @Rat @Rat @Rat (?[] : (@HAdd.{0,0,0} @Rat @Rat @Rat))) ⟧
raw_meta $eqQ := raw⟦ (@Eq.{1} @Rat) ⟧

theorem comm1 : raw⟦ ∀ (x y : @Rat), ($eqQ ($addQ x y) ($addQ y x)) ⟧ := Rat.add_comm

-- 5. Pattern matching: `cases` (all constructors) and `if_let` (one constructor + else).
def pred' : Nat → Nat := raw⟦ fun n : @Nat => cases.{1} n : @Nat motive (fun _ : @Nat => @Nat) { zero => 0 | succ m => m } ⟧

def headOr (d : Nat) : List Nat → Nat := raw⟦ fun l : (@List.{0} @Nat) =>
  if_let.{1} cons x _ := l : (@List.{0} @Nat) motive (fun _ : (@List.{0} @Nat) => @Nat) then x else d ⟧

-- `with h` binds the constructor index of the scrutinee
def headOr' (d : Nat) : List Nat → Nat := raw⟦ fun l : (@List.{0} @Nat) =>
  if_let.{1} cons x _ := l : (@List.{0} @Nat) motive (fun _ : (@List.{0} @Nat) => @Nat) with h then x else d ⟧

-- 6. A proof with holes, solved in `sym =>` mode: one `raw_refine`, then sym tactics on all
-- goals (which share the local context of the binders above them).
theorem vc : ∀ a b : Nat, a + b = b + a ∧ (a ≤ a + b) := by
  sym =>
    raw_refine⟦
      let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (?[] : (@HAdd.{0,0,0} @Nat @Nat @Nat)));
      fun (a b : @Nat) =>
        let $comm := (@Eq.{1} @Nat ($add a b) ($add b a));
        let $le := (@LE.le.{0} @Nat (?[] : (@LE.{0} @Nat)) a ($add a b));
        (@And.intro $comm $le (?comm : $comm) (?le : $le)) ⟧
    finish
    finish

-- 7. Holes solved by a tactic right away: `?(tac)`.
theorem t : ∀ n : Nat, n + 0 = n := raw⟦ fun n : @Nat => (?(simp) : (@Eq.{1} @Nat (@Nat.add n 0) n)) ⟧

-- 8. Getting raw syntax for a term (as a "Try this" suggestion).
example : Rat → Rat := show_raw_term fun x => x * x + 3 / 4

-- 9. Meta-lets under binders: operations and numerals in an abstract ring. The meta-lets
-- mention the bound `R` (and `?[]` finds instances via the local `[CommRing R]`).
def twice : {R : Type} → [Lean.Grind.CommRing R] → R → R := raw⟦
  fun {R : Type} [inst : (@Lean.Grind.CommRing.{0} R)] =>
    let $add := (@HAdd.hAdd.{0,0,0} R R R (?[] : (@HAdd.{0,0,0} R R R)));
    let $mul := (@HMul.hMul.{0,0,0} R R R (?[] : (@HMul.{0,0,0} R R R)));
    let $num := fun n : @Nat => (@OfNat.ofNat.{0} R n (?[] : (@OfNat.{0} R n)));
    fun x : R => ($add ($mul ($num 2) x) ($num 1)) ⟧

example {R : Type} [Lean.Grind.CommRing R] (x : R) : twice x = 2 * x + 1 := rfl
