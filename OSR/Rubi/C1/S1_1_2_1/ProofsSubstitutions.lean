module

public import OSR.Rubi.C1.S1_1_2_1.Stated
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.LinearCombinationNear

/-! # Section 1.1.2.1: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi.S1_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule18_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals
      rule18.substs := by
  refine L.subst_derived_one (derivative% (inner rule18)) (derivative% (transformed rule18)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule18] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t ^ 2) 2 = s1 at *
  have k1 : s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 = (s1) * (1) by rational, h0, zero_mul])
  have ns1 : a + b * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  obtain rfl : a = s1 ^ 2 - (b * t ^ 2) := by rw [hs1]; rational
  have e3 : s1 ≠ 0 := k2
  have k4 : -b * t ^ 2 + s1 ^ 2 ≠ 0 := fun h0 => c1 (by
    rw [show s1 ^ 2 - (b * t ^ 2) = (-b * t ^ 2 + s1 ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = -b * t ^ 2 + s1 ^ 2 := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  have e5 : 1 + -1 * b * (t * s1⁻¹) ^ 2 = (w1) / (s1 ^ 2) := by rational [hw1]
  have e5n : 1 + -1 * b * (t * s1⁻¹) ^ 2 ≠ 0 := by rw [e5]; exact (div_ne_zero k4w (pow_ne_zero 2 k2))
  substitution_goals [e5] [← hs1]
  all_goals rational [hw1]

theorem rule18_fractional_real : rule18.HoldsF .real := rule18_subst Laws.real

theorem rule18_fractional_complex : rule18.HoldsF .complex := rule18_subst Laws.complex

end OSR.Rubi.S1_1_2_1
