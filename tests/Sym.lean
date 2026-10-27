import RawLean
set_option sym.debug true

theorem s1 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  sym =>
    raw_refine⟦ (@And.intro p q ?left ?right) ⟧
    finish
    finish

theorem s2 : ∀ a b : Nat, a + b = b + a ∧ a * 1 = a := by
  sym =>
    raw_refine⟦
      let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat));
      let $mul := (@HMul.hMul.{0,0,0} @Nat @Nat @Nat (@instHMul.{0} @Nat @instMulNat));
      let $eq := (@Eq.{1} @Nat);
      fun (a b : @Nat) => (@And.intro ($eq ($add a b) ($add b a)) ($eq ($mul a (@OfNat.ofNat.{0} @Nat 1 (@instOfNatNat 1))) a) ?l ?r) ⟧
    finish
    finish

-- holes inside `cases` alternatives, with the `ctorIdx` hypothesis in scope
theorem s3 : ∀ n : Nat, n = 0 ∨ 0 < n := by
  sym =>
    raw_refine⟦
      let $z := (@OfNat.ofNat.{0} @Nat 0 (@instOfNatNat 0));
      fun n : @Nat => cases.{0} n : @Nat
        motive (fun k : @Nat => (@Or (@Eq.{1} @Nat k $z) (@LT.lt.{0} @Nat @instLTNat $z k)))
        with h { zero => ?zero | succ m => ?succ } ⟧
    · apply Or.inl
      finish
    · apply Or.inr
      finish

theorem s4 : ∀ n : Nat, n + 0 = n ∧ n * 1 = n := by
  sym =>
    raw_refine⟦
      let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat));
      let $mul := (@HMul.hMul.{0,0,0} @Nat @Nat @Nat (@instHMul.{0} @Nat @instMulNat));
      let $eq := (@Eq.{1} @Nat);
      fun n : @Nat => let m : @Nat := n; have k : @Nat := m;
        (@And.intro ($eq ($add n (@OfNat.ofNat.{0} @Nat 0 (@instOfNatNat 0))) n)
                    ($eq ($mul n (@OfNat.ofNat.{0} @Nat 1 (@instOfNatNat 1))) n) ?a ?b) ⟧
    finish
    finish

theorem s5 : ∀ n : Nat, n + 0 = n := by
  sym =>
    raw_refine⟦ fun n : @Nat => (@Eq.trans.{1} @Nat (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat ?(infer_instance) n 0) n n ?(simp) (@Eq.refl.{1} @Nat n)) ⟧
