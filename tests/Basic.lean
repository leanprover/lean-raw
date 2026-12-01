import RawLean

def t1 : Nat := raw⟦ (@Nat.add 1 2) ⟧
#print t1

def t2 : Nat → Nat := raw⟦ fun x : @Nat => (@Nat.add x x) ⟧
#print t2

def t3 := raw⟦ fun (α : Type) (xs : (@List.{0} α)) => (@List.length.{0} α xs) ⟧
#check t3

-- meta-lets with beta reduction
def t4 : Nat := raw⟦
  let $add := fun a : @Nat => fun b : @Nat => (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat) a b);
  let $two := (@OfNat.ofNat.{0} @Nat 2 (@instOfNatNat 2));
  ($add $two ($add $two $two)) ⟧
#print t4
example : t4 = 6 := rfl

-- let / have / proj / string
def t5 : Nat × String := raw⟦ let x : @Nat := 3; have y : @String := "a\"b\n"; (@Prod.mk.{0,0} @Nat @String x y) ⟧
#print t5
def t6 : Nat := raw⟦ proj @Prod 0 @t5 ⟧
example : t6 = 3 := rfl

-- universes
def t7.{u} := raw⟦ fun (α : Sort.{u}) (a : α) => a ⟧
#check t7
def t8.{u,v} := raw⟦ ∀ (α : Type.{u}) (β : Type.{v}), Sort.{(max u v)+1} ⟧
#check t8

-- cases
def pred : Nat → Nat := raw⟦ fun n : @Nat => cases.{1} n : @Nat motive (fun _ : @Nat => @Nat) { zero => 0 | succ m => m } ⟧
example : pred 5 = 4 := rfl
def isSome' : Option Nat → Bool := raw⟦ fun o : (@Option.{0} @Nat) => cases.{1} o : (@Option.{0} @Nat) motive (fun _ : (@Option.{0} @Nat) => @Bool) { none => @Bool.false | some x => @Bool.true } ⟧
example : isSome' (some 3) = true := rfl

-- cases with ctorIdx hypothesis
def t9 : (o : Option Nat) → Nat := raw⟦ fun o : (@Option.{0} @Nat) =>
  cases.{1} o : (@Option.{0} @Nat) motive (fun _ : (@Option.{0} @Nat) => @Nat) with h { none => 0 | some x => x } ⟧
#print t9

-- if_let
def getD (o : Option Nat) : Nat := raw⟦ if_let.{1} some x := o : (@Option.{0} @Nat) motive (fun _ : (@Option.{0} @Nat) => @Nat) then x else 42 ⟧
example : getD (some 3) = 3 := rfl
example : getD none = 42 := rfl

def t10 (o : Option Nat) : Nat := raw⟦ if_let.{1} some x := o : (@Option.{0} @Nat) motive (fun _ : (@Option.{0} @Nat) => @Nat) with h then x else 42 ⟧
#print t10

-- dependent motive
def t11 (n : Nat) : Fin (n+1) := raw⟦
  cases.{1} n : @Nat motive (fun k : @Nat => (@Fin (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat) k 1)))
  { zero => (@Fin.mk 1 0 (@Nat.zero_lt_one))
  | succ m => (@Fin.last (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat) m 1)) } ⟧

-- holes
theorem t12 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  refine raw⟦ (@And.intro p q (?left : p) (?right : q)) ⟧
  case left => exact hp
  case right => exact hq

theorem t13 : ∀ n : Nat, n + 0 = n := by
  refine raw⟦ fun n : @Nat => (?h : (@Eq.{1} @Nat (@Nat.add n 0) n)) ⟧
  case h => rfl

-- delaboration
example : Nat → Nat → Nat := show_raw_term fun x y => x + y * 2 + y * 2
#show_raw_decl Nat.add_comm
#raw_roundtrip Nat.add_comm List.map List.foldl Nat.rec t9 t10 t11

-- implicit binders in the expected type: no implicit lambda is inserted around `raw⟦⟧`
def t14 : ∀ {α : Type} [Inhabited α], α := raw⟦ fun {α : Type} [inst : (@Inhabited.{1} α)] => (@Inhabited.default.{1} α inst) ⟧
#print t14

-- holes under `let` / `have` binders
theorem t15 : ∀ n : Nat, n + 0 = n := by
  refine raw⟦ fun n : @Nat => let m : @Nat := n; have k : @Nat := m; (?h : (@Eq.{1} @Nat (@Nat.add n 0) n)) ⟧
  case h =>
    show n + 0 = n
    rfl

-- `?(tac)`: holes solved right away by a tactic, here typeclass inference
def t16 : Nat → Nat → Nat := raw⟦
  let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (?(infer_instance) : (@HAdd.{0,0,0} @Nat @Nat @Nat)));
  fun (a b : @Nat) => ($add a ($add b b)) ⟧
example : t16 1 2 = 5 := rfl

-- with a type annotation, e.g. as the value of a meta-let
def t17 : Nat := raw⟦
  let $inst := ?(infer_instance) : (@Add.{0} @Nat);
  (@Add.add.{0} @Nat $inst 2 3) ⟧
example : t17 = 5 := rfl

-- under binders: the tactic sees the local context
theorem t18 : ∀ n : Nat, n + 0 = n := raw⟦ fun n : @Nat => (?(simp) : (@Eq.{1} @Nat (@Nat.add n 0) n)) ⟧

-- in `raw_meta`
raw_meta $mulNat := raw⟦ (@HMul.hMul.{0,0,0} @Nat @Nat @Nat (?(infer_instance) : (@HMul.{0,0,0} @Nat @Nat @Nat))) ⟧
example : raw⟦ ($mulNat 6 7) ⟧ = 42 := rfl

-- open meta-let values: all uses at the same depth share one `Expr`
open Lean Meta in
#eval show MetaM Unit from do
  let r ← RawLean.parse "fun x : @Nat => let $x2 := (@Nat.add x x); fun y : @Nat => (@Prod.mk.{0,0} @Nat @Nat $x2 $x2)"
  let .lam _ _ (.lam _ _ body _) _ := r.expr | throwError "unexpected"
  let args := body.getAppArgs
  unless ptrEq args[2]! args[3]! do throwError "not shared"

-- `?[]`: shorthand for an instance found by typeclass resolution
def t19 : Nat → Nat := raw⟦
  let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (?[] : (@HAdd.{0,0,0} @Nat @Nat @Nat)));
  fun a : @Nat => ($add a a) ⟧
example : t19 3 = 6 := rfl
def t20 : Nat := raw⟦ let $inst := ?[] : (@Add.{0} @Nat); (@Add.add.{0} @Nat $inst 2 3) ⟧
example : t20 = 5 := rfl
