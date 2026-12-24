module

public import OSR.Rubi.C1.S1_1_3_4.Stated
public import OSR.Rubi.C1.S1_1_3_4.StatedCubeRoots
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.SubstitutionPowers
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.FractionalRoots
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.ReductionScale
public import OSR.Rubi.Stated.Common
public import OSR.HeadSemantics

@[expose] public section

/-! # Section 1.1.3.4: substitutions with cube and fourth roots -/

namespace OSR.Rubi.S1_1_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.IntegrationNum1 OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule51_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals
      rule51.substs := by
  refine L.subst_second_derived (derivative% (Toolkit.inner rule51)) (derivative% (transformed rule51))
    (derivative% (second rule51)) rfl rfl rfl (by decide) fun env hc t hF hN => ?_
  have h2 : Dom I P env (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) :=
    (L.read _ _).2.1 hc.2.1
  simp only [rule51] at hc hF ⊢
  read_derived at hc hF h2 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF h2 ⊢
  obtain ⟨h1, -, c0⟩ := hc
  have hd := Laws.of_frac 1 3 (by decide) (by norm_num) h2.2
  obtain ⟨q1, q2, q0, h0, -⟩ := L.root_of_power (q := 3⁻¹) 3 1 1 0 hd
    (by norm_num) (by norm_num) (by norm_num)
  have a0 : a ≠ 0 := fun h => right_ne_zero_of_mul h0 (by rw [h, inv_zero])
  obtain ⟨k1, k2, k3, k4, k5⟩ := cube_root_parts L h1 a0 (mul_ne_zero c0 q0) (by rw [q2]; field_simp) hF.1
    (right_ne_zero_of_mul hF.2)
  have g : ¬a = 0 ∧ ((∃ n : ℤ, (3 : 𝕜)⁻¹ = n ∧ (n < 0 → ¬b * a⁻¹ = 0)) ∨ P.powDefined (b * a⁻¹) 3⁻¹) := ⟨a0, .inr q1⟩
  exact ⟨⟨g, hF.1, k1⟩, ⟨⟨g, hF.1⟩, k2⟩, k3, ⟨⟨g, mul_ne_zero three_ne_zero k4⟩, g, k4⟩, k5⟩

theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨by simp [Supported, rule51.heads], fun E _ => rule51_subst (Laws.realWith E)⟩

theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  ⟨by simp [Supported, rule51.heads], fun E _ => rule51_subst (Laws.complexWith E)⟩

theorem rule51_negative_ratio_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule51_negative_ratio.conditions rule51_negative_ratio.body rule51_negative_ratio.result rule51_negative_ratio.integrals
      rule51_negative_ratio.substs := by
  refine L.subst_second_derived (derivative% (Toolkit.inner rule51_negative_ratio)) (derivative% (transformed rule51_negative_ratio))
    (derivative% (second rule51_negative_ratio)) rfl rfl rfl (by decide) fun env hc t hF hN => ?_
  have h2 : Dom I P env (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) :=
    (L.read _ _).2.1 hc.2.1
  simp only [rule51_negative_ratio] at hc hF ⊢
  read_derived at hc hF h2 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF h2 ⊢
  obtain ⟨h1, -, c0⟩ := hc
  have hd := Laws.of_frac 1 3 (by decide) (by norm_num) h2.2
  obtain ⟨q1, q2, q0, h0, -⟩ := L.root_of_power (q := 3⁻¹) 3 1 1 0 hd
    (by norm_num) (by norm_num) (by norm_num)
  have a0 : a ≠ 0 := fun h => right_ne_zero_of_mul h0 (by rw [h, inv_zero])
  obtain ⟨k1, k2, k3, k4, k5⟩ := cube_root_parts L h1 a0 (mul_ne_zero c0 (mul_ne_zero (neg_ne_zero.2 one_ne_zero) q0))
    (by rw [mul_pow, q2]; field_simp) hF.1
    (right_ne_zero_of_mul hF.2)
  have g : ¬a = 0 ∧ ((∃ n : ℤ, (3 : 𝕜)⁻¹ = n ∧ (n < 0 → ¬-1 * b * a⁻¹ = 0)) ∨ P.powDefined (-1 * b * a⁻¹) 3⁻¹) := ⟨a0, .inr q1⟩
  exact ⟨⟨g, hF.1, k1⟩, ⟨⟨g, hF.1⟩, k2⟩, k3, ⟨⟨g, mul_ne_zero three_ne_zero k4⟩, g, k4⟩, k5⟩

theorem rule51_negative_ratio_v2fractional_real : CRule.HoldsFX rule51_negative_ratio.heads rule51_negative_ratio .real :=
  ⟨by simp [Supported, rule51_negative_ratio.heads], fun E _ => rule51_negative_ratio_subst (Laws.realWith E)⟩

theorem rule51_negative_ratio_v2fractional_complex : CRule.HoldsFX rule51_negative_ratio.heads rule51_negative_ratio .complex :=
  ⟨by simp [Supported, rule51_negative_ratio.heads], fun E _ => rule51_negative_ratio_subst (Laws.complexWith E)⟩

end OSR.Rubi.S1_1_3_4
