import RawLean

set_option raw.check true

-- well-typed terms pass
def ok1 : Nat := raw⟦ (@Nat.add 1 2) ⟧
theorem ok2 : ∀ n : Nat, n + 0 = n := by
  refine raw⟦ fun n : @Nat => (?h : (@Eq.{1} @Nat (@Nat.add n 0) n)) ⟧
  case h => rfl

-- an ill-typed argument deep inside: reported at the innermost ill-typed subterm
/--
error: raw: this term is not type correct:
  application type mismatch
    Nat.succ "oops"
  argument
    "oops"
  has type
    String
  but is expected to have type
    Nat
-/
#guard_msgs in
def bad1 : Nat := raw⟦
  let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat));
  fun x : @Nat => ($add x ($add x (@Nat.succ "oops"))) ⟧

-- ill-typed under binders and in a meta-let
/--
error: raw: this term is not type correct:
  application type mismatch
    x.add true
  argument
    true
  has type
    Bool
  but is expected to have type
    Nat
-/
#guard_msgs in
def bad2 : Nat → Nat := raw⟦
  fun x : @Nat => let $y := (@Nat.add x @Bool.true); (@Nat.add $y $y) ⟧

-- wrong universe
/--
error: raw: this term is not type correct:
  application type mismatch
    List.cons
  argument
    Nat
  has type
    Type
  but is expected to have type
    Type 1
-/
#guard_msgs in
def bad3 := raw⟦ (@List.cons.{1} @Nat 1 (@List.nil.{0} @Nat)) ⟧

-- holes need a type annotation (the parser does no type inference)
/-- error: missing type annotation for this hole, use `?h : T` -/
#guard_msgs in
theorem noAnn : True := by refine raw⟦ ?h ⟧
