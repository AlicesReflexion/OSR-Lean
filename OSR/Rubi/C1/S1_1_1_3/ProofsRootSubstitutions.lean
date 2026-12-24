module

public import OSR.Rubi.C1.S1_1_1_3.Stated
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

/-! # Section 1.1.1.3: substitutions with cube and fourth roots -/

namespace OSR.Rubi.S1_1_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.IntegrationNum1 OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule32_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" listRule32.conditions listRule32.body listRule32.result listRule32.integrals
      listRule32.substs := by
  refine L.subst_derived (derivative% (inner listRule32)) (derivative% (transformed listRule32)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule32] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨⟨r1, h1⟩, h0⟩ := hF
  obtain ⟨h2, h3, s0, u0, h4⟩ := L.root_of_power (q := 1 * 4⁻¹) 4 1 1 0 (Laws.of_frac 1 4 (by decide) (by norm_num) h1)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := L.root_sq _ r1
  rw [L.pow_pred h2]
  simp only [h3] at h0 ⊢
  generalize P.pow (e + f * t) (1 * 4⁻¹) = s at *
  obtain ⟨⟨a0, r0⟩, -⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
  have e1 : c + -1 * d * e * f⁻¹ + d * (e + f * t) * f⁻¹ = c + d * t := by field_simp; ring
  have e2 : b * e + -1 * a * f + -1 * b * (e + f * t) = -f * (a + b * t) := by ring
  have e3 : c + d * t ≠ 0 := by rw [← h5]; exact pow_ne_zero 2 r0
  rw [e1, e2]
  refine ⟨.inr h2, ⟨⟨⟨⟨hc, hc⟩, r1⟩, mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hc) a0) r0⟩, e3⟩, ?_⟩
  rw [← h3]
  field_simp


theorem rule35_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals
      rule35.substs := by
  refine L.subst_derived (derivative% (inner rule35)) (derivative% (transformed rule35)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule35] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨⟨r1, h1⟩, h0⟩ := hF
  obtain ⟨h2, h3, s0, u0, h4⟩ := L.root_of_power (q := 1 * 4⁻¹) 4 1 1 0 (Laws.of_frac 1 4 (by decide) (by norm_num) h1)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := L.root_sq _ r1
  rw [L.pow_pred h2]
  simp only [h3] at h0 ⊢
  generalize P.pow (e + f * t) (1 * 4⁻¹) = s at *
  obtain ⟨⟨a0, r0⟩, -⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
  have e1 : c + -1 * d * e * f⁻¹ + d * (e + f * t) * f⁻¹ = c + d * t := by field_simp; ring
  have e2 : b * e + -1 * a * f + -1 * b * (e + f * t) = -f * (a + b * t) := by ring
  have e3 : c + d * t ≠ 0 := by rw [← h5]; exact pow_ne_zero 2 r0
  rw [e1, e2]
  refine ⟨.inr h2, ⟨⟨⟨⟨hc, hc⟩, r1⟩, mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hc) a0) r0⟩, e3⟩, ?_⟩
  rw [← h3]
  field_simp


theorem listRule34_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" listRule34.conditions listRule34.body listRule34.result listRule34.integrals
      listRule34.substs := by
  refine L.subst_derived (derivative% (inner listRule34)) (derivative% (transformed listRule34)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule34] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨⟨r1, h1⟩, h0⟩ := hF
  obtain ⟨h2, h3, s0, u0, h4⟩ := L.root_of_power (q := 1 * 4⁻¹) 4 3 3 (-2) (Laws.of_frac 3 4 (by decide) (by norm_num) h1)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := L.root_sq _ r1
  rw [L.pow_pred h2]
  simp only [h4, h3] at h0 ⊢
  generalize P.pow (e + f * t) (1 * 4⁻¹) = s at *
  obtain ⟨⟨a0, r0⟩, -⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
  have e1 : c + -1 * d * e * f⁻¹ + d * (e + f * t) * f⁻¹ = c + d * t := by field_simp; ring
  have e2 : b * e + -1 * a * f + -1 * b * (e + f * t) = -f * (a + b * t) := by ring
  have e3 : c + d * t ≠ 0 := by rw [← h5]; exact pow_ne_zero 2 r0
  rw [e1, e2]
  refine ⟨.inr h2, ⟨⟨⟨⟨hc, hc⟩, r1⟩, mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hc) a0) r0⟩, e3⟩, ?_⟩
  rw [← h3]
  field_simp


theorem rule37_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals
      rule37.substs := by
  refine L.subst_derived (derivative% (inner rule37)) (derivative% (transformed rule37)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule37] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨⟨r1, h1⟩, h0⟩ := hF
  obtain ⟨h2, h3, s0, u0, h4⟩ := L.root_of_power (q := 1 * 4⁻¹) 4 3 3 (-2) (Laws.of_frac 3 4 (by decide) (by norm_num) h1)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := L.root_sq _ r1
  rw [L.pow_pred h2]
  simp only [h4, h3] at h0 ⊢
  generalize P.pow (e + f * t) (1 * 4⁻¹) = s at *
  obtain ⟨⟨a0, r0⟩, -⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
  have e1 : c + -1 * d * e * f⁻¹ + d * (e + f * t) * f⁻¹ = c + d * t := by field_simp; ring
  have e2 : b * e + -1 * a * f + -1 * b * (e + f * t) = -f * (a + b * t) := by ring
  have e3 : c + d * t ≠ 0 := by rw [← h5]; exact pow_ne_zero 2 r0
  rw [e1, e2]
  refine ⟨.inr h2, ⟨⟨⟨⟨hc, hc⟩, r1⟩, mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hc) a0) r0⟩, e3⟩, ?_⟩
  rw [← h3]
  field_simp

theorem listRule32_fractional_real : listRule32.HoldsF .real := listRule32_subst Laws.real

theorem listRule32_fractional_complex : listRule32.HoldsF .complex := listRule32_subst Laws.complex

theorem rule35_fractional_real : rule35.HoldsF .real := rule35_subst Laws.real

theorem rule35_fractional_complex : rule35.HoldsF .complex := rule35_subst Laws.complex

theorem listRule34_fractional_real : listRule34.HoldsF .real := listRule34_subst Laws.real

theorem listRule34_fractional_complex : listRule34.HoldsF .complex := listRule34_subst Laws.complex

theorem rule37_fractional_real : rule37.HoldsF .real := rule37_subst Laws.real

theorem rule37_fractional_complex : rule37.HoldsF .complex := rule37_subst Laws.complex

end OSR.Rubi.S1_1_1_3
