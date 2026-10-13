import RawLean

theorem s1 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  sym =>
    raw_refine raw⟦ (@And.intro p q ?left ?right) ⟧
    finish
    finish

theorem s2 : ∀ a b : Nat, a + b = b + a ∧ a * 1 = a := by
  sym =>
    raw_refine raw⟦
      let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat));
      let $mul := (@HMul.hMul.{0,0,0} @Nat @Nat @Nat (@instHMul.{0} @Nat @instMulNat));
      let $eq := (@Eq.{1} @Nat);
      fun (a b : @Nat) => (@And.intro ($eq ($add a b) ($add b a)) ($eq ($mul a (@OfNat.ofNat.{0} @Nat 1 (@instOfNatNat 1))) a) ?l ?r) ⟧
    finish
    finish
