module

public import OSR.Rubi.C1.S1_1_1_2.Stated
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.LinearCombinationNear

/-! # Section 1.1.1.2: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi.S1_1_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals
      rule11.substs := by
  refine L.subst_derived (derivative% (inner rule11)) (derivative% (transformed rule11)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule11] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t) 2 = s1 at *
  have ds2 : I.rootDefined (c + d * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (c + d * t) 2 = s2 at *
  have k1 : s1 * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s1) * (s2) by rational, h0, zero_mul])
  have ns1 : a + b * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s2) * (s1) by rational, h0, zero_mul])
  have ns2 : c + d * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  obtain rfl : a = s1 ^ 2 - (b * t) := by rw [hs1]; rational
  obtain rfl : c = s2 ^ 2 - (d * t) := by rw [hs2]; rational
  have e4 : s1 * s2 ≠ 0 := (mul_ne_zero k2 k3)
  have e5 : s2 ≠ 0 := k3
  have k6 : -b * s2 ^ 2 + d * s1 ^ 2 ≠ 0 := fun h0 => c1 (by
    rw [show b * (s2 ^ 2 - (d * t)) + -1 * ((s1 ^ 2 - (b * t)) * d) = (-b * s2 ^ 2 + d * s1 ^ 2) * (-1) by
        rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = -b * s2 ^ 2 + d * s1 ^ 2 := ⟨_, rfl⟩
  have k6w : w1 ≠ 0 := hw1 ▸ k6
  have e7 : b + -1 * d * (s1 * s2⁻¹) ^ 2 = ((-1) * w1) / (s2 ^ 2) := by rational [hw1]
  have e7n : b + -1 * d * (s1 * s2⁻¹) ^ 2 ≠ 0 := by
    rw [e7]; exact (div_ne_zero (mul_ne_zero (by norm_num) k6w) (pow_ne_zero 2 k3))
  substitution_goals [e7] [← hs1, ← hs2]
  all_goals rational [hw1]

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_subst Laws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_subst Laws.complex

theorem rule32_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals
      rule32.substs := by
  refine L.subst_derived (derivative% (inner rule32)) (derivative% (transformed rule32)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule32] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t) 2 = s1 at *
  have ds2 : I.rootDefined (c + d * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (c + d * t) 2 = s2 at *
  have k1 : s1 * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s1) * (s2) by rational, h0, zero_mul])
  have ns1 : a + b * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s2) * (s1) by rational, h0, zero_mul])
  have ns2 : c + d * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  obtain rfl : a = s1 ^ 2 - (b * t) := by rw [hs1]; rational
  obtain rfl : c = s2 ^ 2 - (d * t) := by rw [hs2]; rational
  have e4 : s1 * s2 ≠ 0 := (mul_ne_zero k2 k3)
  have k5 : b ≠ 0 := fun h0 => c1 (by
    rw [show b = (b) * (1) by rational, h0, zero_mul])
  have e6 : b ≠ 0 := k5
  have r7 : s2 ^ 2 - (d * t) + -1 * (s1 ^ 2 - (b * t)) * d * b⁻¹ + d * s1 ^ 2 * b⁻¹ = s2 ^ 2 - (d * t) + d * t := by
    rational
  have e8 : s2 ≠ 0 := k3
  simp only [r7, gs2]
  substitution_goals [] [← hs1, ← hs2]
  all_goals rational

theorem rule32_fractional_real : rule32.HoldsF .real := rule32_subst Laws.real

theorem rule32_fractional_complex : rule32.HoldsF .complex := rule32_subst Laws.complex

theorem rule33_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals
      rule33.substs := by
  refine L.subst_derived (derivative% (inner rule33)) (derivative% (transformed rule33)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule33] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (b * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (b * t) 2 = s1 at *
  have ds2 : I.rootDefined (c + d * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (c + d * t) 2 = s2 at *
  have k1 : s1 * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s1) * (s2) by rational, h0, zero_mul])
  have ns1 : b * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s2) * (s1) by rational, h0, zero_mul])
  have ns2 : c + d * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : t ≠ 0 := fun h0 => ns1 (by
    rw [show b * t = (t) * (b) by rational, h0, zero_mul])
  obtain rfl : b = (s1 ^ 2 * (1)) / (t) := by
    rw [eq_div_iff k4, hs1]; rational
  obtain rfl : c = s2 ^ 2 - (d * t) := by rw [hs2]; rational
  have e5 : s1 * s2 ≠ 0 := (mul_ne_zero k2 k3)
  have e6 : s2 ≠ 0 := k3
  have k7 : -d * t + s2 ^ 2 ≠ 0 := fun h0 => c1 (by
    rw [show s2 ^ 2 - (d * t) = (-d * t + s2 ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = -d * t + s2 ^ 2 := ⟨_, rfl⟩
  have k7w : w1 ≠ 0 := hw1 ▸ k7
  have e8 : (s1 ^ 2 * (1)) / (t) + -1 * d * (s1 * s2⁻¹) ^ 2 = (s1 ^ 2 * w1) / (t * s2 ^ 2) := by rational [hw1]
  have e8n : (s1 ^ 2 * (1)) / (t) + -1 * d * (s1 * s2⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero (pow_ne_zero 2 k2) k7w) (mul_ne_zero k4 (pow_ne_zero 2 k3)))
  substitution_goals [e8] [← hs1, ← hs2]
  all_goals rational [hw1]

theorem rule33_fractional_real : rule33.HoldsF .real := rule33_subst Laws.real

theorem rule33_fractional_complex : rule33.HoldsF .complex := rule33_subst Laws.complex

end OSR.Rubi.S1_1_1_2
