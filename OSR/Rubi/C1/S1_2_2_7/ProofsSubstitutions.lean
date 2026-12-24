module

public import OSR.Rubi.C1.S1_2_2_7.Stated
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.LinearCombinationNear

/-! # Section 1.2.2.7: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi.S1_2_2_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals
      rule5.substs := by
  refine L.subst_derived (derivative% (inner rule5)) (derivative% (transformed rule5)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule5] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2, c3, c4⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t ^ 2 + c * t ^ 4) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t ^ 2 + c * t ^ 4) 2 = s1 at *
  have k1 : (d + e * t ^ 2) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t ^ 2) * s1 = (s1) * (d + e * t ^ 2) by rational, h0, zero_mul])
  have ns1 : a + b * t ^ 2 + c * t ^ 4 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : d ≠ 0 := fun h0 => c4 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  obtain rfl : c = (a * e ^ 2) / (d ^ 2) := (eq_div_iff (pow_ne_zero 2 k3)).2 (by linear_combination c1)
  obtain rfl : B = (-A * e) / (d) := (eq_div_iff k3).2 (by linear_combination c2)
  have k4 : d + e * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t ^ 2) * s1 = (d + e * t ^ 2) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = d + e * t ^ 2 := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  have e5 : (d + e * t ^ 2) * s1 = s1 * w1 := by rational [hw1]
  have e5n : (d + e * t ^ 2) * s1 ≠ 0 := by rw [e5]; exact (mul_ne_zero k2 k4w)
  have e6 : s1 ≠ 0 := k2
  have k7 : a ≠ 0 := fun h0 => c3 (by
    rw [show a = (a) * (1) by rational [hw1], h0, zero_mul])
  have e8 : d + -1 * (b * d + -1 * 2 * a * e) * (t * s1⁻¹) ^ 2 = (a * w1 ^ 2) / (d * s1 ^ 2) := sub_eq_zero.1
      (Eq.trans
    (show d + -1 * (b * d + -1 * 2 * a * e) * (t * s1⁻¹) ^ 2 - ((a * w1 ^ 2) / (d * s1 ^ 2)) = ((d) / (s1 ^ 2)) *
        (s1 ^ 2 - (a + b * t ^ 2 + (a * e ^ 2) / (d ^ 2) * t ^ 4)) by rational [hw1]) (by rw [hs1, sub_self,
        mul_zero]))
  have e8n : d + -1 * (b * d + -1 * 2 * a * e) * (t * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero k7 (pow_ne_zero 2 k4w)) (mul_ne_zero k3 (pow_ne_zero 2 k2)))
  substitution_goals [e5, e8] [← hs1]
  all_goals refine sub_eq_zero.1 (Eq.trans (b := ((-A * d) / (a * s1 * w1 ^ 2)) * (s1 ^ 2 - (a + b * t ^ 2 + (a * e
      ^ 2) / (d ^ 2) * t ^ 4))) ?_
    (by rw [hs1, sub_self, mul_zero]))
  all_goals rational [hw1]

theorem rule5_fractional_real : rule5.HoldsF .real := rule5_subst Laws.real

theorem rule5_fractional_complex : rule5.HoldsF .complex := rule5_subst Laws.complex

theorem rule6_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals
      rule6.substs := by
  refine L.subst_derived (derivative% (inner rule6)) (derivative% (transformed rule6)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule6] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2, c3, c4⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + c * t ^ 4) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + c * t ^ 4) 2 = s1 at *
  have k1 : (d + e * t ^ 2) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t ^ 2) * s1 = (s1) * (d + e * t ^ 2) by rational, h0, zero_mul])
  have ns1 : a + c * t ^ 4 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : d ≠ 0 := fun h0 => c4 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  obtain rfl : c = (a * e ^ 2) / (d ^ 2) := (eq_div_iff (pow_ne_zero 2 k3)).2 (by linear_combination c1)
  obtain rfl : B = (-A * e) / (d) := (eq_div_iff k3).2 (by linear_combination c2)
  have k4 : d ^ 2 + e ^ 2 * t ^ 4 ≠ 0 := fun h0 => ns1 (by
    rw [show a + (a * e ^ 2) / (d ^ 2) * t ^ 4 = (d ^ 2 + e ^ 2 * t ^ 4) * ((a) / (d ^ 2)) by rational, h0,
        zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = d ^ 2 + e ^ 2 * t ^ 4 := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  obtain rfl : a = (s1 ^ 2 * (d ^ 2)) / (w1) := by
    rw [eq_div_iff k4w, hs1]; rational [hw1]
  have k5 : d + e * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t ^ 2) * s1 = (d + e * t ^ 2) * (s1) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = d + e * t ^ 2 := ⟨_, rfl⟩
  have k5w : w2 ≠ 0 := hw2 ▸ k5
  have e6 : (d + e * t ^ 2) * s1 = s1 * w2 := by rational [hw1, hw2]
  have e6n : (d + e * t ^ 2) * s1 ≠ 0 := by rw [e6]; exact (mul_ne_zero k2 k5w)
  have e7 : s1 ≠ 0 := k2
  have e8 : d + 2 * ((s1 ^ 2 * (d ^ 2)) / (w1)) * e * (t * s1⁻¹) ^ 2 = (d * w2 ^ 2) / (w1) := by rational [hw1, hw2]
  have e8n : d + 2 * ((s1 ^ 2 * (d ^ 2)) / (w1)) * e * (t * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero k3 (pow_ne_zero 2 k5w)) k4w)
  substitution_goals [e6, e8] [← hs1]
  all_goals rational [hw1, hw2]

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_subst Laws.real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_subst Laws.complex

theorem listRule9_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" listRule9.conditions listRule9.body listRule9.result listRule9.integrals
      listRule9.substs := by
  refine L.subst_derived (derivative% (inner listRule9)) (derivative% (transformed listRule9)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule9] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2, c3, c4⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t ^ 2 + c * t ^ 4) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t ^ 2 + c * t ^ 4) 2 = s1 at *
  have k1 : (d + e * t ^ 2) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t ^ 2) * s1 = (s1) * (d + e * t ^ 2) by rational, h0, zero_mul])
  have ns1 : a + b * t ^ 2 + c * t ^ 4 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : d ≠ 0 := fun h0 => c4 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  obtain rfl : c = (a * e ^ 2) / (d ^ 2) := (eq_div_iff (pow_ne_zero 2 k3)).2 (by linear_combination c1)
  obtain rfl : B = (-A * e) / (d) := (eq_div_iff k3).2 (by linear_combination c2)
  have k4 : d + e * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t ^ 2) * s1 = (d + e * t ^ 2) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = d + e * t ^ 2 := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  have e5 : (d + e * t ^ 2) * s1 = s1 * w1 := by rational [hw1]
  have e5n : (d + e * t ^ 2) * s1 ≠ 0 := by rw [e5]; exact (mul_ne_zero k2 k4w)
  have e6 : s1 ≠ 0 := k2
  have k7 : a ≠ 0 := fun h0 => c3 (by
    rw [show a = (a) * (1) by rational [hw1], h0, zero_mul])
  have e8 : d + -1 * (b * d + -1 * 2 * a * e) * (t * s1⁻¹) ^ 2 = (a * w1 ^ 2) / (d * s1 ^ 2) := sub_eq_zero.1
      (Eq.trans
    (show d + -1 * (b * d + -1 * 2 * a * e) * (t * s1⁻¹) ^ 2 - ((a * w1 ^ 2) / (d * s1 ^ 2)) = ((d) / (s1 ^ 2)) *
        (s1 ^ 2 - (a + b * t ^ 2 + (a * e ^ 2) / (d ^ 2) * t ^ 4)) by rational [hw1]) (by rw [hs1, sub_self,
        mul_zero]))
  have e8n : d + -1 * (b * d + -1 * 2 * a * e) * (t * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero k7 (pow_ne_zero 2 k4w)) (mul_ne_zero k3 (pow_ne_zero 2 k2)))
  substitution_goals [e5, e8] [← hs1]
  all_goals refine sub_eq_zero.1 (Eq.trans (b := ((-A * d) / (a * s1 * w1 ^ 2)) * (s1 ^ 2 - (a + b * t ^ 2 + (a * e
      ^ 2) / (d ^ 2) * t ^ 4))) ?_
    (by rw [hs1, sub_self, mul_zero]))
  all_goals rational [hw1]

theorem listRule9_fractional_real : listRule9.HoldsF .real := listRule9_subst Laws.real

theorem listRule9_fractional_complex : listRule9.HoldsF .complex := listRule9_subst Laws.complex

end OSR.Rubi.S1_2_2_7
