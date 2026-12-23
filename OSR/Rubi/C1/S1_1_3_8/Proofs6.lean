module

public import OSR.HeadSemantics
public import OSR.Rubi.C1.S1_1_3_8.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.8: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_8

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule9_by_parts [CharZero 𝕜] (L : Laws I P) :
    AntiderivSharedHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var
      "x") (.var "n")))) (.var "p")))
    (V' := derivative% {rule9 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
          (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))
        (.var "p")) (.var "I2")))
    (T' := derivative% {rule9 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "n")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule9, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, mul_one,
    Smooth, evalF, evalArgsF, DefinedF, DefinedArgsF] at hb hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * P.pow x (env "n"))) (env "p") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * P.pow x (env "n"))) (env "p" + -1) = P.pow (env "a" + (env
      "b" * P.pow x (env "n"))) (env "p") * (env "a" + (env "b" * P.pow x (env "n")))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have d6 : P.powDefined x (env "n") := by tauto
  have n6 := L.pow.ne_zero _ _ d6
  have m6 := L.alg.ne_zero _ _ d6
  have t6 := L.pow.shift_defined _ _ (-1) d6
  have r6 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq (-1) n6 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t6
  obtain ⟨-, ⟨k, hk⟩, -⟩ := hb
  have v0 : P.powDefined x (env "m") := by tauto
  have v1 : P.powDefined x (env "m" + env "n") := hk ▸ L.pow.shift_defined _ _ k v0
  have v2 : P.pow x (env "m" + env "n") = P.pow x (env "m") * P.pow x (env "n") := by
    rw [hk, L.pow.pow_add_int _ _ _ n6, L.pow.pow_int]
  have v3 : P.powDefined x (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 v0
  have v4 : P.pow x (env "m" + 1) = P.pow x (env "m") * x := by
    simpa using L.pow.pow_add_int x (env "m") 1 n6
  have v5 := L.alg.ne_zero _ _ v0
  have v6 := L.alg.ne_zero _ _ v3
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, r6, v2, v4]; field_simp <;> ring1)

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E _ =>
      rule9_by_parts (.realWith E) ⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E _ =>
      rule9_by_parts (.complexWith E) ⟩

end

end OSR.Rubi.S1_1_3_8
