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

theorem rule43_any_root_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule43_any_root.conditions rule43_any_root.body rule43_any_root.result rule43_any_root.integrals
      rule43_any_root.substs := by
  refine L.subst_derived (derivative% (inner rule43_any_root)) (derivative% (transformed rule43_any_root)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule43_any_root, rule43] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "q" = q at hc hF ⊢
  obtain ⟨h1, h2, b0, c0⟩ := hc
  have a0 : a ≠ 0 := fun h => b0 (by rw [← h2, h, zero_mul])
  have q0 : q ≠ 0 := fun h => b0 (by rw [← h2, h]; ring)
  obtain ⟨k1, k2, k3⟩ := cube_root_substitution L h1 a0 (mul_ne_zero c0 q0) h2 hF.1 hF.2
  exact ⟨⟨hF.1, k1⟩, k2, mul_ne_zero c0 q0, k3⟩

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun E _ => rule43_subst (Laws.realWith E)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads], fun E _ => rule43_subst (Laws.complexWith E)⟩

theorem rule43_any_root_fractional_real : rule43_any_root.HoldsF .real := rule43_any_root_subst Laws.real

theorem rule43_any_root_fractional_complex : rule43_any_root.HoldsF .complex := rule43_any_root_subst Laws.complex

end OSR.Rubi.S1_1_3_3
