module

public import OSR.Rubi.C1.S1_2_1_4.Stated
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.LinearCombinationNear

/-! # Section 1.2.1.4: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi.S1_2_1_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule23_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals
      rule23.substs := by
  refine L.subst_derived (derivative% (inner rule23)) (derivative% (transformed rule23)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule23] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t + f * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t + f * t ^ 2) 2 = s1 at *
  have k1 : (a + b * t + c * t ^ 2) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t + c * t ^ 2) * s1 = (s1) * (a + b * t + c * t ^ 2) by rational, h0, zero_mul])
  have ns1 : d + e * t + f * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : e ≠ 0 := fun h0 => c2 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : c = (b * f) / (e) := (eq_div_iff k3).2 (by linear_combination c1)
  obtain rfl : d = s1 ^ 2 - (e * t + f * t ^ 2) := by rw [hs1]; rational
  have k4 : a * e + b * e * t + b * f * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t + (b * f) / (e) * t ^ 2) * s1 = (a * e + b * e * t + b * f * t ^ 2) * ((s1) / (e)) by
        rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a * e + b * e * t + b * f * t ^ 2 := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  have e5 : (a + b * t + (b * f) / (e) * t ^ 2) * s1 = (s1 * w1) / (e) := by rational [hw1]
  have e5n : (a + b * t + (b * f) / (e) * t ^ 2) * s1 ≠ 0 := by rw [e5]; exact (div_ne_zero (mul_ne_zero k2 k4w) k3)
  have e6 : s1 ≠ 0 := k2
  have k7 : -e ^ 2 - 4 * e * f * t - 4 * f ^ 2 * t ^ 2 + 4 * f * s1 ^ 2 ≠ 0 := fun h0 => c3 (by
    rw [show e ^ 2 + -1 * 4 * (s1 ^ 2 - (e * t + f * t ^ 2)) * f = (-e ^ 2 - 4 * e * f * t - 4 * f ^ 2 * t ^ 2 + 4
        * f * s1 ^ 2) * (-1) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = -e ^ 2 - 4 * e * f * t - 4 * f ^ 2 * t ^ 2 + 4 * f * s1 ^ 2 := ⟨_, rfl⟩
  have k7w : w2 ≠ 0 := hw2 ▸ k7
  have e8 : e * (b * e + -1 * 4 * a * f) + -1 * (b * (s1 ^ 2 - (e * t + f * t ^ 2)) + -1 * a * e) * ((e + 2 * f *
      t) * s1⁻¹) ^ 2 = ((-1) * (w1 * w2)) / (s1 ^ 2) := by
    rational [hw1, hw2]
  have e8n : e * (b * e + -1 * 4 * a * f) + -1 * (b * (s1 ^ 2 - (e * t + f * t ^ 2)) + -1 * a * e) * ((e + 2 * f *
      t) * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero k4w k7w)) (pow_ne_zero 2 k2))
  substitution_goals [e5, e8] [← hs1]
  all_goals rational [hw1, hw2]

theorem rule23_fractional_real : rule23.HoldsF .real := rule23_subst Laws.real

theorem rule23_fractional_complex : rule23.HoldsF .complex := rule23_subst Laws.complex

end OSR.Rubi.S1_2_1_4
