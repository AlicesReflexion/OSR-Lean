module

public import OSR.Rubi.C1.S1_1_3_3.Stated
public import OSR.Rubi.C1.S1_1_3_3.StatedCubeRoots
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

/-! # Section 1.1.3.3: substitutions with cube and fourth roots -/

namespace OSR.Rubi.S1_1_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.IntegrationNum1 OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule43_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals
      rule43.substs := by
  refine L.subst_derived (derivative% (inner rule43)) (derivative% (transformed rule43)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  have h2 : Dom I P env (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) :=
    (L.read _ _).2.1 hc.2.1
  simp only [rule43] at hc hF ⊢
  read_derived at hc hF h2 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF h2 ⊢
  obtain ⟨h1, -, c0⟩ := hc
  have hd := Laws.of_frac 1 3 (by decide) (by norm_num) h2.2
  obtain ⟨q1, q2, q0, h0, -⟩ := L.root_of_power (q := 3⁻¹) 3 1 1 0 hd
    (by norm_num) (by norm_num) (by norm_num)
  have a0 : a ≠ 0 := fun h => right_ne_zero_of_mul h0 (by rw [h, inv_zero])
  obtain ⟨k1, k2, k3⟩ := cube_root_substitution L h1 a0 (mul_ne_zero c0 q0) (by rw [q2]; field_simp) hF.1 hF.2
  exact ⟨⟨⟨a0, .inr q1⟩, hF.1, k1⟩, k2, ⟨⟨a0, .inr q1⟩, mul_ne_zero c0 q0⟩, k3⟩

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun E _ => rule43_subst (Laws.realWith E)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads], fun E _ => rule43_subst (Laws.complexWith E)⟩

theorem rule43_negative_ratio_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule43_negative_ratio.conditions rule43_negative_ratio.body rule43_negative_ratio.result rule43_negative_ratio.integrals
      rule43_negative_ratio.substs := by
  refine L.subst_derived (derivative% (inner rule43_negative_ratio)) (derivative% (transformed rule43_negative_ratio)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  have h2 : Dom I P env (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) :=
    (L.read _ _).2.1 hc.2.1
  simp only [rule43_negative_ratio] at hc hF ⊢
  read_derived at hc hF h2 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF h2 ⊢
  obtain ⟨h1, -, c0⟩ := hc
  have hd := Laws.of_frac 1 3 (by decide) (by norm_num) h2.2
  obtain ⟨q1, q2, q0, h0, -⟩ := L.root_of_power (q := 3⁻¹) 3 1 1 0 hd
    (by norm_num) (by norm_num) (by norm_num)
  have a0 : a ≠ 0 := fun h => right_ne_zero_of_mul h0 (by rw [h, inv_zero])
  obtain ⟨k1, k2, k3⟩ := cube_root_substitution L h1 a0 (mul_ne_zero c0 (mul_ne_zero (neg_ne_zero.2 one_ne_zero) q0))
    (by rw [mul_pow, q2]; field_simp) hF.1 hF.2
  exact ⟨⟨⟨a0, .inr q1⟩, hF.1, k1⟩, k2, ⟨⟨a0, .inr q1⟩, mul_ne_zero c0 (mul_ne_zero (neg_ne_zero.2 one_ne_zero) q0)⟩, k3⟩

theorem rule43_negative_ratio_v2fractional_real : CRule.HoldsFX rule43_negative_ratio.heads rule43_negative_ratio .real :=
  ⟨by simp [Supported, rule43_negative_ratio.heads], fun E _ => rule43_negative_ratio_subst (Laws.realWith E)⟩

theorem rule43_negative_ratio_v2fractional_complex : CRule.HoldsFX rule43_negative_ratio.heads rule43_negative_ratio .complex :=
  ⟨by simp [Supported, rule43_negative_ratio.heads], fun E _ => rule43_negative_ratio_subst (Laws.complexWith E)⟩

end OSR.Rubi.S1_1_3_3
