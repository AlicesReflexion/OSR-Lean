module

public import OSR.HeadSemantics
public import OSR.Rubi.C3.S3_4.Stated2
public import OSR.Rubi.C3.S3_4.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule25_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var
      "n")))) (.var "p")))))))
    (V' := derivative% {rule25 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var
          "p"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.var "e")) (.var "n")) (.var "p")) (.var "I2")))
    (T' := derivative% {rule25 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var
          "b")) (.var "e")) (.var "n")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule25, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, one_mul, mul_one, IsEmpty.forall_iff, Smooth,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow (env "d" + (env "e" * P.pow x (env "n"))) (env "p")) :=
      by tauto
  obtain ⟨s0, o0⟩ := FnDeriv.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "d" + (env "e" * P.pow x (env "n"))) (env "p") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "d" + (env "e" * P.pow x (env "n"))) (env "p" + -1) = P.pow (env "d" + (env
      "e" * P.pow x (env "n"))) (env "p") * (env "d" + (env "e" * P.pow x (env "n")))⁻¹ := by
    have := L.pow.pow_eq (-1) n5 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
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
  all_goals first | assumption | tauto | ring1 | (simp only [r5, r11]; field_simp <;> ring1)

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_by_parts (.realWith E) (LogCalc.realWith E)⟩

theorem rule38_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var
      "n")))) (.var "p")))))))
    (V' := derivative% {rule38 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var
          "p"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var
        "e")) (.var "n")) (.var "p")) (.var "I2"))))
    (T' := derivative% {rule38 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b")
          (.var "e")) (.var "n")) (.var "p")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule38, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, Smooth, evalF, evalArgsF, DefinedF,
    DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow (env "d" + (env "e" * P.pow x (env "n"))) (env "p")) :=
      by tauto
  obtain ⟨s0, o0⟩ := FnDeriv.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "d" + (env "e" * P.pow x (env "n"))) (env "p") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "d" + (env "e" * P.pow x (env "n"))) (env "p" + -1) = P.pow (env "d" + (env
      "e" * P.pow x (env "n"))) (env "p") * (env "d" + (env "e" * P.pow x (env "n")))⁻¹ := by
    have := L.pow.pow_eq (-1) n5 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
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
  all_goals first | assumption | tauto | ring1 | (simp only [r5, r11]; field_simp <;> ring1)

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads], fun E _ => rule38_by_parts (.realWith E) (LogCalc.realWith E)⟩

theorem listRule39_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" listRule39.conditions listRule39.body listRule39.result
        listRule39.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var
      "n")))) (.var "p")))))))
    (V' := derivative% {listRule39 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var
          "p"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.var "e")) (.var "n")) (.var "p")) (.var "I2")))
    (T' := derivative% {listRule39 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var
          "b")) (.var "e")) (.var "n")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule39, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, Smooth, evalF, evalArgsF, DefinedF,
    DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow (env "d" + (env "e" * P.pow x (env "n"))) (env "p")) :=
      by tauto
  obtain ⟨s0, o0⟩ := FnDeriv.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "d" + (env "e" * P.pow x (env "n"))) (env "p") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "d" + (env "e" * P.pow x (env "n"))) (env "p" + -1) = P.pow (env "d" + (env
      "e" * P.pow x (env "n"))) (env "p") * (env "d" + (env "e" * P.pow x (env "n")))⁻¹ := by
    have := L.pow.pow_eq (-1) n5 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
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
  all_goals first | assumption | tauto | ring1 | (simp only [r5, r11]; field_simp <;> ring1)

theorem listRule39_v2fractional_real : CRule.HoldsFX listRule39.heads listRule39 .real :=
  ⟨by simp [Supported, listRule39.heads], fun E _ => listRule39_by_parts (.realWith E)
      (LogCalc.realWith E)⟩

end

end OSR.Rubi.S3_4
