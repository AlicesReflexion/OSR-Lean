module

public import OSR.HeadSemantics
public import OSR.Rubi.C3.S3_1_5.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_1_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule50_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" rule50.conditions rule50.body rule50.result rule50.integrals := by
  refine L.shared_reduction (V := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e")
      (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))
    (V' := derivative% {rule50 with
      result := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var
          "f") (.pow (.var "x") (.var "m")))) (.var "r"))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.var
        "r")) (.var "I2"))))
    (T' := derivative% {rule50 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m"))
          (.var "r")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule50, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "d" * P.pow (env "e" + (env "f" * P.pow x (env "m"))) (env "r")) :=
      by tauto
  obtain ⟨s0, o0⟩ := FnDeriv.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "e" + (env "f" * P.pow x (env "m"))) (env "r") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "e" + (env "f" * P.pow x (env "m"))) (env "r" + -1) = P.pow (env "e" + (env
      "f" * P.pow x (env "m"))) (env "r") * (env "e" + (env "f" * P.pow x (env "m")))⁻¹ := by
    have := L.pow.pow_eq (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : 𝕜)) = env "r" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  have d11 : P.powDefined x (env "m") := by tauto
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq (-1) n11 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5, r11]; field_simp <;> ring1)

theorem rule50_v2fractional_real : CRule.HoldsFX rule50.heads rule50 .real :=
  ⟨by simp [Supported, rule50.heads], fun E _ => rule50_by_parts (.realWith E) (LogCalc.realWith E)⟩

theorem listRule42_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" listRule42.conditions listRule42.body listRule42.result
        listRule42.integrals := by
  refine L.shared_reduction (V := (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))
    (V' := derivative% {listRule42 with
      result := (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "I2")))
    (T' := derivative% {listRule42 with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule42, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Smooth, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FnDeriv.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem listRule42_v2fractional_real : CRule.HoldsFX listRule42.heads listRule42 .real :=
  ⟨by simp [Supported, listRule42.heads], fun E _ => listRule42_by_parts (.realWith E)
      (LogCalc.realWith E)⟩

theorem listRule50_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" listRule50.conditions listRule50.body listRule50.result
        listRule50.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .mul (.var "f") (.pow (.var "x") (.var "r")))))))
    (V' := derivative% {listRule50 with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f")
          (.pow (.var "x") (.var "r"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2")))
    (T' := derivative% {listRule50 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule50, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Smooth, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" * P.pow x (env "r")) := by tauto
  obtain ⟨s0, o0⟩ := FnDeriv.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "r") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "r" + -1) = P.pow x (env "r") * x⁻¹ := by
    have := L.pow.pow_eq (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : 𝕜)) = env "r" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem listRule50_v2fractional_real : CRule.HoldsFX listRule50.heads listRule50 .real :=
  ⟨by simp [Supported, listRule50.heads], fun E _ => listRule50_by_parts (.realWith E)
      (LogCalc.realWith E)⟩

theorem listRule51_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" listRule51.conditions listRule51.body listRule51.result
        listRule51.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .mul (.var "f") (.pow (.var "x") (.var "r")))))))
    (V' := derivative% {listRule51 with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f")
          (.pow (.var "x") (.var "r"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2")))
    (T' := derivative% {listRule51 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule51, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Smooth, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" * P.pow x (env "r")) := by tauto
  obtain ⟨s0, o0⟩ := FnDeriv.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "r") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "r" + -1) = P.pow x (env "r") * x⁻¹ := by
    have := L.pow.pow_eq (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : 𝕜)) = env "r" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem listRule51_v2fractional_real : CRule.HoldsFX listRule51.heads listRule51 .real :=
  ⟨by simp [Supported, listRule51.heads], fun E _ => listRule51_by_parts (.realWith E)
      (LogCalc.realWith E)⟩

theorem listRule53_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" listRule53.conditions listRule53.body listRule53.result
        listRule53.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln
      (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
    (V' := derivative% {listRule53 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var
          "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))
        (.var "p")) (.var "I2")))
    (T' := derivative% {listRule53 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "n")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule53, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") :=
      by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p" + -1) =
      P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") * (env "a" + (env
      "b" * I.ln (env "c" * P.pow x (env "n"))))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s6, o6⟩ := FnDeriv.ln lc l6 rfl
  have n6 := lc.ln_ne _ l6
  have a6 := left_ne_zero_of_mul n6
  have b6 := right_ne_zero_of_mul n6
  have d11 : P.powDefined x (env "n") := by tauto
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq (-1) n11 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, r11]; field_simp <;> ring1)

theorem listRule53_v2fractional_real : CRule.HoldsFX listRule53.heads listRule53 .real :=
  ⟨by simp [Supported, listRule53.heads], fun E _ => listRule53_by_parts (.realWith E)
      (LogCalc.realWith E)⟩

theorem listRule54_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" listRule54.conditions listRule54.body listRule54.result
        listRule54.integrals := by
  refine L.shared_reduction (V := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e")
      (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))
    (V' := derivative% {listRule54 with
      result := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var
          "f") (.pow (.var "x") (.var "m")))) (.var "r"))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m"))
        (.var "r")) (.var "I2")))
    (T' := derivative% {listRule54 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var
          "m")) (.var "r")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule54, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "d" * P.pow (env "e" + (env "f" * P.pow x (env "m"))) (env "r")) :=
      by tauto
  obtain ⟨s0, o0⟩ := FnDeriv.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "e" + (env "f" * P.pow x (env "m"))) (env "r") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "e" + (env "f" * P.pow x (env "m"))) (env "r" + -1) = P.pow (env "e" + (env
      "f" * P.pow x (env "m"))) (env "r") * (env "e" + (env "f" * P.pow x (env "m")))⁻¹ := by
    have := L.pow.pow_eq (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : 𝕜)) = env "r" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  have d11 : P.powDefined x (env "m") := by tauto
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq (-1) n11 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5, r11]; field_simp <;> ring1)

theorem listRule54_v2fractional_real : CRule.HoldsFX listRule54.heads listRule54 .real :=
  ⟨by simp [Supported, listRule54.heads], fun E _ => listRule54_by_parts (.realWith E)
      (LogCalc.realWith E)⟩

theorem listRule55_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" listRule55.conditions listRule55.body listRule55.result
        listRule55.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {listRule55 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {listRule55 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule55, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, Smooth, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FnDeriv.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem listRule55_v2fractional_real : CRule.HoldsFX listRule55.heads listRule55 .real :=
  ⟨by simp [Supported, listRule55.heads], fun E _ => listRule55_by_parts (.realWith E)
      (LogCalc.realWith E)⟩

theorem listRule56_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" listRule56.conditions listRule56.body listRule56.result
        listRule56.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln
      (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
    (V' := derivative% {listRule56 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var
          "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))
        (.var "p")) (.var "I2")))
    (T' := derivative% {listRule56 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "n")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule56, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") :=
      by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p" + -1) =
      P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") * (env "a" + (env
      "b" * I.ln (env "c" * P.pow x (env "n"))))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s6, o6⟩ := FnDeriv.ln lc l6 rfl
  have n6 := lc.ln_ne _ l6
  have a6 := left_ne_zero_of_mul n6
  have b6 := right_ne_zero_of_mul n6
  have d11 : P.powDefined x (env "n") := by tauto
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq (-1) n11 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, r11]; field_simp <;> ring1)

theorem listRule56_v2fractional_real : CRule.HoldsFX listRule56.heads listRule56 .real :=
  ⟨by simp [Supported, listRule56.heads], fun E _ => listRule56_by_parts (.realWith E)
      (LogCalc.realWith E)⟩

end

end OSR.Rubi.S3_1_5
