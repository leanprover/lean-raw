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
def pred : Nat → Nat := raw⟦ fun n : @Nat => cases n { zero => 0 | succ m => m } ⟧
example : pred 5 = 4 := rfl
def isSome' : Option Nat → Bool := raw⟦ fun o : (@Option.{0} @Nat) => cases o return @Bool { none => @Bool.false | some x => @Bool.true } ⟧
example : isSome' (some 3) = true := rfl

-- cases with ctorIdx hypothesis
def t9 : (o : Option Nat) → Nat := raw⟦ fun o : (@Option.{0} @Nat) =>
  cases o with h { none => 0 | some x => x } ⟧
#print t9

-- iflet
def getD (o : Option Nat) : Nat := raw⟦ iflet some x := o then x else 42 ⟧
example : getD (some 3) = 3 := rfl
example : getD none = 42 := rfl

def t10 (o : Option Nat) : Nat := raw⟦ iflet some x := o with h then x else 42 ⟧
#print t10

-- dependent motive
def t11 (n : Nat) : Fin (n+1) := raw⟦
  cases n as k return (@Fin (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat) k 1))
  { zero => (@Fin.mk 1 0 (@Nat.zero_lt_one))
  | succ m => (@Fin.last (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat) m 1)) } ⟧

-- holes
theorem t12 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  refine raw⟦ (@And.intro p q ?left ?right) ⟧
  case left => exact hp
  case right => exact hq

theorem t13 : ∀ n : Nat, n + 0 = n := by
  refine raw⟦ fun n : @Nat => ?h ⟧
  case h => rfl

-- delaboration
#show_raw fun (x y : Nat) => x + y * 2 + y * 2
#show_raw_decl Nat.add_comm
#raw_roundtrip Nat.add_comm List.map List.foldl Nat.rec t9 t10 t11

-- implicit binders in the expected type: no implicit lambda is inserted around `raw⟦⟧`
def t14 : ∀ {α : Type} [Inhabited α], α := raw⟦ fun {α : Type} [inst : (@Inhabited.{1} α)] => (@Inhabited.default.{1} α inst) ⟧
#print t14

-- holes under `let` / `have` binders
theorem t15 : ∀ n : Nat, n + 0 = n := by
  refine raw⟦ fun n : @Nat => let m : @Nat := n; have k : @Nat := m; ?h ⟧
  case h =>
    show n + 0 = n
    rfl
