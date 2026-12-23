module

public import OSR.HeadSemantics
public import OSR.Rubi.C2.S2_3.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule52_by_parts [CharZero 𝕜] (L : Laws I P) :
    AntiderivSharedHoldsF I P "x" rule52.conditions rule52.body rule52.result rule52.integrals := by
  refine L.shared_reduction (V := (.pow (.var "x") (.var "m")))
    (V' := derivative% {rule52 with
      result := (.pow (.var "x") (.var "m"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2"))))
    (T' := derivative% {rule52 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule52, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_one,
    Smooth, evalF, evalArgsF, DefinedF, DefinedArgsF] at hF hN hz ⊢
  have d0 : P.powDefined x (env "m") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads, Heads.identity], fun E _ => rule52_by_parts (.realWith E) ⟩

theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  ⟨by simp [Supported, rule52.heads, Heads.identity], fun E _ => rule52_by_parts (.complexWith E) ⟩

theorem rule75_by_parts [CharZero 𝕜] (L : Laws I P) :
    AntiderivSharedHoldsF I P "x" rule75.conditions rule75.body rule75.result rule75.integrals := by
  refine L.shared_reduction (V := (.pow (.var "x") (.var "m")))
    (V' := derivative% {rule75 with
      result := (.pow (.var "x") (.var "m"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
    (T' := derivative% {rule75 with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule75, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, one_mul, mul_one, Smooth, evalF, evalArgsF,
    DefinedF, DefinedArgsF] at hF hN hz ⊢
  have d0 : P.powDefined x (env "m") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rule75_v2fractional_real : CRule.HoldsFX rule75.heads rule75 .real :=
  ⟨by simp [Supported, rule75.heads, Heads.identity], fun E _ => rule75_by_parts (.realWith E) ⟩

theorem rule75_v2fractional_complex : CRule.HoldsFX rule75.heads rule75 .complex :=
  ⟨by simp [Supported, rule75.heads, Heads.identity], fun E _ => rule75_by_parts (.complexWith E) ⟩

theorem listRule94_by_parts [CharZero 𝕜] (L : Laws I P) :
    AntiderivSharedHoldsF I P "x" listRule94.conditions listRule94.body listRule94.result
        listRule94.integrals := by
  refine L.shared_reduction (V := (.pow (.var "x") (.var "m")))
    (V' := derivative% {listRule94 with
      result := (.pow (.var "x") (.var "m"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
    (T' := derivative% {listRule94 with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule94, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_one,
    Smooth, evalF, evalArgsF, DefinedF, DefinedArgsF] at hF hN hz ⊢
  have d0 : P.powDefined x (env "m") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem listRule94_v2fractional_real : CRule.HoldsFX listRule94.heads listRule94 .real :=
  ⟨by simp [Supported, listRule94.heads, Heads.identity], fun E _ => listRule94_by_parts
      (.realWith E) ⟩

theorem listRule94_v2fractional_complex : CRule.HoldsFX listRule94.heads listRule94 .complex :=
  ⟨by simp [Supported, listRule94.heads, Heads.identity], fun E _ => listRule94_by_parts
      (.complexWith E) ⟩

end

end OSR.Rubi.S2_3
