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

theorem rule3_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.shared_reduction (V := (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))
    (V' := derivative% {rule3 with
      result := (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "I2"))))
    (T' := derivative% {rule3 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule3, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ => rule3_by_parts (.realWith E) (LogCalc.realWith E)⟩

theorem rule4_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rule4 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rule4 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule4, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_by_parts (.realWith E) (LogCalc.realWith E)⟩

theorem rule33_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .mul (.var "f") (.pow (.var "x") (.var "r")))))))
    (V' := derivative% {rule33 with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f")
          (.pow (.var "x") (.var "r"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.var "I2"))))
    (T' := derivative% {rule33 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule33, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun E _ => rule33_by_parts (.realWith E) (LogCalc.realWith E)⟩

theorem rule38_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .mul (.var "f") (.pow (.var "x") (.var "r")))))))
    (V' := derivative% {rule38 with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f")
          (.pow (.var "x") (.var "r"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.var "I2"))))
    (T' := derivative% {rule38 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule38, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads], fun E _ => rule38_by_parts (.realWith E) (LogCalc.realWith E)⟩

theorem rule42_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" rule42.conditions rule42.body rule42.result rule42.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln
      (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
    (V' := derivative% {rule42 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var
          "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var
        "p")) (.var "I2"))))
    (T' := derivative% {rule42 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n"))
          (.var "p")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule42, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real :=
  ⟨by simp [Supported, rule42.heads], fun E _ => rule42_by_parts (.realWith E) (LogCalc.realWith E)⟩

theorem rule43_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals := by
  refine L.shared_reduction (V := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e")
      (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))
    (V' := derivative% {rule43 with
      result := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var
          "f") (.pow (.var "x") (.var "m")))) (.var "r"))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.var
        "r")) (.var "I2"))))
    (T' := derivative% {rule43 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m"))
          (.var "r")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule43, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun E _ => rule43_by_parts (.realWith E) (LogCalc.realWith E)⟩

theorem rule48_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rule48 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rule48 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule48, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rule48_v2fractional_real : CRule.HoldsFX rule48.heads rule48 .real :=
  ⟨by simp [Supported, rule48.heads], fun E _ => rule48_by_parts (.realWith E) (LogCalc.realWith E)⟩

theorem rule49_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" rule49.conditions rule49.body rule49.result rule49.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln
      (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
    (V' := derivative% {rule49 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var
          "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var
        "p")) (.var "I2"))))
    (T' := derivative% {rule49 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n"))
          (.var "p")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule49, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rule49_v2fractional_real : CRule.HoldsFX rule49.heads rule49 .real :=
  ⟨by simp [Supported, rule49.heads], fun E _ => rule49_by_parts (.realWith E) (LogCalc.realWith E)⟩

end

end OSR.Rubi.S3_1_5
