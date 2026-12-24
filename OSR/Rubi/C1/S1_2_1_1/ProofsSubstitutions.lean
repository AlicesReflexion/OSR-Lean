module

public import OSR.Rubi.C1.S1_2_1_1.Stated
public import OSR.Rubi.C1.S1_2_1_1.Stated2
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.LinearCombinationNear

/-! # Section 1.2.1.1: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi.S1_2_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule8_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals
      rule8.substs := by
  refine L.subst_derived (derivative% (inner rule8)) (derivative% (transformed rule8)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule8] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2⟩ := hc
  split_hypotheses
  have k1 : a + b * t + c * t ^ 2 ≠ 0 := by assumption
  have k2 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + b * t + c * t ^ 2 = (a + b * t + c * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k2w : w1 ≠ 0 := hw1 ▸ k2
  have e3 : a + b * t + c * t ^ 2 = w1 := by rational [hw1]
  have e3n : a + b * t + c * t ^ 2 ≠ 0 := by rw [e3]; exact k2w
  have k4 : b ≠ 0 := fun h0 => c1 (by
    rw [show b = (b) * (1) by rational [hw1], h0, zero_mul])
  have e5 : b ≠ 0 := k4
  have e6 : b ^ 2 ≠ 0 := (pow_ne_zero 2 k4)
  have k7 : c ≠ 0 := fun h0 => c2 (by
    rw [show c = (c) * (1) by rational [hw1], h0, zero_mul])
  have e8 : 1 + -1 * 4 * (a * c * (b ^ 2)⁻¹) + -1 * (1 + 2 * c * t * b⁻¹) ^ 2 = ((-4) * (c * w1)) / (b ^ 2) := by
    rational [hw1]
  have e8n : 1 + -1 * 4 * (a * c * (b ^ 2)⁻¹) + -1 * (1 + 2 * c * t * b⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero k7 k2w)) (pow_ne_zero 2 k4))
  substitution_goals [e3, e8] []
  all_goals rational [hw1]

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_subst Laws.real

theorem rule8_fractional_complex : rule8.HoldsF .complex := rule8_subst Laws.complex

theorem listRule17_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" listRule17.conditions listRule17.body listRule17.result listRule17.integrals
      listRule17.substs := by
  refine L.subst_derived (derivative% (inner listRule17)) (derivative% (transformed listRule17)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule17] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2⟩ := hc
  split_hypotheses
  have k1 : a + b * t + c * t ^ 2 ≠ 0 := by assumption
  have k2 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + b * t + c * t ^ 2 = (a + b * t + c * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k2w : w1 ≠ 0 := hw1 ▸ k2
  have e3 : a + b * t + c * t ^ 2 = w1 := by rational [hw1]
  have e3n : a + b * t + c * t ^ 2 ≠ 0 := by rw [e3]; exact k2w
  have k4 : b ≠ 0 := fun h0 => c1 (by
    rw [show b = (b) * (1) by rational [hw1], h0, zero_mul])
  have e5 : b ≠ 0 := k4
  have e6 : b ^ 2 ≠ 0 := (pow_ne_zero 2 k4)
  have k7 : c ≠ 0 := fun h0 => c2 (by
    rw [show c = (c) * (1) by rational [hw1], h0, zero_mul])
  have e8 : 1 + -1 * 4 * (a * c * (b ^ 2)⁻¹) + -1 * (1 + 2 * c * t * b⁻¹) ^ 2 = ((-4) * (c * w1)) / (b ^ 2) := by
    rational [hw1]
  have e8n : 1 + -1 * 4 * (a * c * (b ^ 2)⁻¹) + -1 * (1 + 2 * c * t * b⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero k7 k2w)) (pow_ne_zero 2 k4))
  substitution_goals [e3, e8] []
  all_goals rational [hw1]

theorem listRule17_fractional_real : listRule17.HoldsF .real := listRule17_subst Laws.real

theorem listRule17_fractional_complex : listRule17.HoldsF .complex := listRule17_subst Laws.complex

theorem rule9_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals
      rule9.substs := by
  refine L.subst_derived (derivative% (inner rule9)) (derivative% (transformed rule9)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule9] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have k1 : a + b * t + c * t ^ 2 ≠ 0 := by assumption
  have k2 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + b * t + c * t ^ 2 = (a + b * t + c * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k2w : w1 ≠ 0 := hw1 ▸ k2
  have e3 : a + b * t + c * t ^ 2 = w1 := by rational [hw1]
  have e3n : a + b * t + c * t ^ 2 ≠ 0 := by rw [e3]; exact k2w
  have k4 : c ≠ 0 := fun h0 => c1 (by
    rw [show c = (c) * (1) by rational [hw1], h0, zero_mul])
  have e5 : b ^ 2 + -1 * 4 * a * c + -1 * (b + 2 * c * t) ^ 2 = (-4) * (c * w1) := by rational [hw1]
  have e5n : b ^ 2 + -1 * 4 * a * c + -1 * (b + 2 * c * t) ^ 2 ≠ 0 := by
    rw [e5]; exact (mul_ne_zero (by norm_num) (mul_ne_zero k4 k2w))
  substitution_goals [e3, e5] []
  all_goals rational [hw1]

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_subst Laws.real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_subst Laws.complex

theorem listRule9_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" listRule9.conditions listRule9.body listRule9.result listRule9.integrals
      listRule9.substs := by
  refine L.subst_derived (derivative% (inner listRule9)) (derivative% (transformed listRule9)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule9] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have k1 : a + b * t + c * t ^ 2 ≠ 0 := by assumption
  have k2 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + b * t + c * t ^ 2 = (a + b * t + c * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k2w : w1 ≠ 0 := hw1 ▸ k2
  have e3 : a + b * t + c * t ^ 2 = w1 := by rational [hw1]
  have e3n : a + b * t + c * t ^ 2 ≠ 0 := by rw [e3]; exact k2w
  have k4 : c ≠ 0 := fun h0 => c1 (by
    rw [show c = (c) * (1) by rational [hw1], h0, zero_mul])
  have e5 : b ^ 2 + -1 * 4 * a * c + -1 * (b + 2 * c * t) ^ 2 = (-4) * (c * w1) := by rational [hw1]
  have e5n : b ^ 2 + -1 * 4 * a * c + -1 * (b + 2 * c * t) ^ 2 ≠ 0 := by
    rw [e5]; exact (mul_ne_zero (by norm_num) (mul_ne_zero k4 k2w))
  substitution_goals [e3, e5] []
  all_goals rational [hw1]

theorem listRule9_fractional_real : listRule9.HoldsF .real := listRule9_subst Laws.real

theorem listRule9_fractional_complex : listRule9.HoldsF .complex := listRule9_subst Laws.complex

theorem rule19_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals
      rule19.substs := by
  refine L.subst_derived (derivative% (inner rule19)) (derivative% (transformed rule19)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule19] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "b" = b, env "c" = c at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (b * t + c * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (b * t + c * t ^ 2) 2 = s1 at *
  have k1 : s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 = (s1) * (1) by rational, h0, zero_mul])
  have ns1 : b * t + c * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : t ≠ 0 := fun h0 => ns1 (by
    rw [show b * t + c * t ^ 2 = (t) * (b + c * t) by rational, h0, zero_mul])
  obtain rfl : b = (s1 ^ 2 * (1) - (c * t ^ 2)) / (t) := by
    rw [eq_div_iff k3, hs1]; rational
  have e4 : s1 ≠ 0 := k2
  have k5 : -c * t ^ 2 + s1 ^ 2 ≠ 0 := fun h0 => c1 (by
    rw [show (s1 ^ 2 * (1) - (c * t ^ 2)) / (t) = (-c * t ^ 2 + s1 ^ 2) * ((1) / (t)) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = -c * t ^ 2 + s1 ^ 2 := ⟨_, rfl⟩
  have k5w : w1 ≠ 0 := hw1 ▸ k5
  have e6 : 1 + -1 * c * (t * s1⁻¹) ^ 2 = (w1) / (s1 ^ 2) := by rational [hw1]
  have e6n : 1 + -1 * c * (t * s1⁻¹) ^ 2 ≠ 0 := by rw [e6]; exact (div_ne_zero k5w (pow_ne_zero 2 k2))
  substitution_goals [e6] [← hs1]
  all_goals rational [hw1]

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_subst Laws.real

theorem rule19_fractional_complex : rule19.HoldsF .complex := rule19_subst Laws.complex

end OSR.Rubi.S1_2_1_1
