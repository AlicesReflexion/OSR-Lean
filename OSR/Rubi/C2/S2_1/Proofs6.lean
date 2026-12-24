module

public import OSR.HeadSemantics
public import OSR.Rubi.C2.S2_1.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 2.1: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule13_by_parts [CharZero 𝕜] (L : Laws I P) :
    AntiderivSharedHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.var "m")))
    (V' := derivative% {rule13 with
      result := (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.var "I2"))))
    (T' := derivative% {rule13 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule13, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_one,
    Smooth] at hF hN hz ⊢
  have d0 : P.powDefined (env "c" + (env "d" * x)) (env "m") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "c" + (env "d" * x)) (env "m" + -1) = P.pow (env "c" + (env "d" * x)) (env
      "m") * (env "c" + (env "d" * x))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_by_parts (.realWith E) ⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_by_parts (.complexWith E) ⟩

theorem listRule13_by_parts [CharZero 𝕜] (L : Laws I P) :
    AntiderivSharedHoldsF I P "x" listRule13.conditions listRule13.body listRule13.result
        listRule13.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.var "m")))
    (V' := derivative% {listRule13 with
      result := (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.var "I2")))
    (T' := derivative% {listRule13 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule13, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_one,
    Smooth] at hF hN hz ⊢
  have d0 : P.powDefined (env "c" + (env "d" * x)) (env "m") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "c" + (env "d" * x)) (env "m" + -1) = P.pow (env "c" + (env "d" * x)) (env
      "m") * (env "c" + (env "d" * x))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem listRule13_v2fractional_real : CRule.HoldsFX listRule13.heads listRule13 .real :=
  ⟨by simp [Supported, listRule13.heads], fun E _ => listRule13_by_parts (.realWith E) ⟩

theorem listRule13_v2fractional_complex : CRule.HoldsFX listRule13.heads listRule13 .complex :=
  ⟨by simp [Supported, listRule13.heads], fun E _ => listRule13_by_parts (.complexWith E) ⟩

end

end OSR.Rubi.S2_1
