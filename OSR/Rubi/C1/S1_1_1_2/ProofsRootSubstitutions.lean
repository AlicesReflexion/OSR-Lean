module

public import OSR.Rubi.C1.S1_1_1_2.Stated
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

/-! # Section 1.1.1.2: substitutions with cube and fourth roots -/

namespace OSR.Rubi.S1_1_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.IntegrationNum1 OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule10_subst [CharZero 𝕜] (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals
      rule10.substs := by
  refine L.subst_derived (derivative% (inner rule10)) (derivative% (transformed rule10)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule10] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨⟨r1, r2⟩, h0⟩ := hF
  obtain ⟨u0, w0⟩ := mul_ne_zero_iff.1 h0
  have c0 := (L.root_of_pos c h2).2
  have cr := (L.root_of_pos c h2).1
  have a0 : a ≠ 0 := fun h => by subst h; exact mul_ne_zero h3 c0 (by linear_combination h1)
  have e : 2 + -1 * (a + b * t) * a⁻¹ = c⁻¹ * (c + d * t) := by
    field_simp; linear_combination -t * h1
  have h4 := L.root_sq _ r1
  have h5 := L.root_sq _ r2
  have h6 : c * (c⁻¹ * (c + d * t)) = c + d * t := by field_simp
  obtain ⟨r3, h7⟩ := O.root_scale c (c⁻¹ * (c + d * t)) h2 (by rw [h6]; exact r2)
  rw [h6] at h7
  have w1 : I.root (c⁻¹ * (c + d * t)) 2 ≠ 0 := fun h => w0 (by rw [h7, h, mul_zero])
  have w2 : c⁻¹ * (c + d * t) ≠ 0 := by rw [← L.root_sq _ r3]; exact pow_ne_zero 2 w1
  have u2 : a + b * t ≠ 0 := by rw [← h4]; exact pow_ne_zero 2 u0
  have c2 : I.root c 2 ≠ 0 := fun h => w0 (by rw [h7, h, zero_mul])
  rw [h4, e, h7]
  refine ⟨⟨r1, u2⟩, ⟨⟨⟨a0, r3⟩, w1⟩, w2⟩, ⟨cr, mul_ne_zero h3 c2⟩, ?_⟩
  generalize I.root (a + b * t) 2 = r at *
  generalize I.root (c⁻¹ * (c + d * t)) 2 = w at *
  rw [← h4]
  field_simp

theorem rule10_fractional_real : rule10.HoldsF .real := rule10_subst Laws.real .real

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_subst Laws.complex .complex

end OSR.Rubi.S1_1_1_2
