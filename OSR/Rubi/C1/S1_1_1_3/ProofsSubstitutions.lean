module

public import OSR.Rubi.C1.S1_1_1_3.Stated
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.LinearCombinationNear

/-! # Section 1.1.1.3: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi.S1_1_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule22_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals
      rule22.substs := by
  refine L.subst_derived (derivative% (inner rule22)) (derivative% (transformed rule22)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule22] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨c1, c2, c3, c4⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t) 2 = s1 at *
  have ds2 : I.rootDefined (c + d * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (c + d * t) 2 = s2 at *
  have k1 : s1 * s2 * (e + f * t) ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 * (e + f * t) = (s1) * (s2 * (e + f * t)) by rational, h0, zero_mul])
  have ns1 : a + b * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 * (e + f * t) = (s2) * (s1 * (e + f * t)) by rational, h0, zero_mul])
  have ns2 : c + d * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : d ≠ 0 := fun h0 => c3 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  have k5 : f ≠ 0 := fun h0 => c4 (by
    rw [show f = (f) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (b * c * f - 2 * b * d * e) / ((-1) * (d * f)) := (eq_div_iff (mul_ne_zero (by norm_num)
      (mul_ne_zero k4 k5))).2 (by linear_combination c1)
  have k6 : b ≠ 0 := fun h0 => ns1 (by
    rw [show (b * c * f - 2 * b * d * e) / ((-1) * (d * f)) + b * t = (b) * ((-c * f + 2 * d * e + d * f * t) / (d
        * f)) by rational, h0, zero_mul])
  obtain rfl : c = (s1 ^ 2 * (d * f) - (2 * b * d * e + b * d * f * t)) / ((-1) * (b * f)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero k6 k5)), hs1]; rational
  obtain rfl : e = (s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero k6 k4)), hs2]; rational
  have k7 : b * s2 ^ 2 + d * s1 ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) + f * t) = (b *
        s2 ^ 2 + d * s1 ^ 2) * ((f * s1 * s2) / (2 * (b * d))) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = b * s2 ^ 2 + d * s1 ^ 2 := ⟨_, rfl⟩
  have k7w : w1 ≠ 0 := hw1 ▸ k7
  have e8 : s1 * s2 * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) + f * t) = (f * s1
      * s2 * w1) / (2 * (b * d)) := by
    rational [hw1]
  have e8n : s1 * s2 * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) + f * t) ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero k5 k2) k3) k7w) (mul_ne_zero (by norm_num)
        (mul_ne_zero k6 k4)))
  have e9 : d * (b * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + -1 * ((b * ((s1
      ^ 2 * (d * f) - (2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + b
      * d * f * t)) / ((-1) * (b * f))) * f - 2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^
      2)) / (2 * (b * d)))) / ((-1) * (d * f))) * f) ^ 2 + b * f ^ 2 * (s1 * s2) ^ 2 = (f ^ 2 * w1 ^ 2) / (4 * d)
      := by
    rational [hw1]
  have e9n : d * (b * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + -1 * ((b * ((s1
      ^ 2 * (d * f) - (2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + b
      * d * f * t)) / ((-1) * (b * f))) * f - 2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^
      2)) / (2 * (b * d)))) / ((-1) * (d * f))) * f) ^ 2 + b * f ^ 2 * (s1 * s2) ^ 2 ≠ 0 := by
    rw [e9]; exact (div_ne_zero (mul_ne_zero (pow_ne_zero 2 k5) (pow_ne_zero 2 k7w)) (mul_ne_zero (by norm_num) k4))
  substitution_goals [e8, e9] [← hs1, ← hs2]
  all_goals rational [hw1]

theorem rule22_fractional_real : rule22.HoldsF .real := rule22_subst Laws.real

theorem rule22_fractional_complex : rule22.HoldsF .complex := rule22_subst Laws.complex

theorem listRule20_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" listRule20.conditions listRule20.body listRule20.result listRule20.integrals
      listRule20.substs := by
  refine L.subst_derived (derivative% (inner listRule20)) (derivative% (transformed listRule20)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule20] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨c1, c2, c3, c4⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t) 2 = s1 at *
  have ds2 : I.rootDefined (c + d * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (c + d * t) 2 = s2 at *
  have k1 : s1 * s2 * (e + f * t) ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 * (e + f * t) = (s1) * (s2 * (e + f * t)) by rational, h0, zero_mul])
  have ns1 : a + b * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 * (e + f * t) = (s2) * (s1 * (e + f * t)) by rational, h0, zero_mul])
  have ns2 : c + d * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : d ≠ 0 := fun h0 => c3 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  have k5 : f ≠ 0 := fun h0 => c4 (by
    rw [show f = (f) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (b * c * f - 2 * b * d * e) / ((-1) * (d * f)) := (eq_div_iff (mul_ne_zero (by norm_num)
      (mul_ne_zero k4 k5))).2 (by linear_combination c1)
  have k6 : b ≠ 0 := fun h0 => ns1 (by
    rw [show (b * c * f - 2 * b * d * e) / ((-1) * (d * f)) + b * t = (b) * ((-c * f + 2 * d * e + d * f * t) / (d
        * f)) by rational, h0, zero_mul])
  obtain rfl : c = (s1 ^ 2 * (d * f) - (2 * b * d * e + b * d * f * t)) / ((-1) * (b * f)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero k6 k5)), hs1]; rational
  obtain rfl : e = (s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero k6 k4)), hs2]; rational
  have k7 : b * s2 ^ 2 + d * s1 ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) + f * t) = (b *
        s2 ^ 2 + d * s1 ^ 2) * ((f * s1 * s2) / (2 * (b * d))) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = b * s2 ^ 2 + d * s1 ^ 2 := ⟨_, rfl⟩
  have k7w : w1 ≠ 0 := hw1 ▸ k7
  have e8 : s1 * s2 * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) + f * t) = (f * s1
      * s2 * w1) / (2 * (b * d)) := by
    rational [hw1]
  have e8n : s1 * s2 * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d)) + f * t) ≠ 0 := by
    rw [e8]; exact (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero k5 k2) k3) k7w) (mul_ne_zero (by norm_num)
        (mul_ne_zero k6 k4)))
  have e9 : d * (b * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + -1 * ((b * ((s1
      ^ 2 * (d * f) - (2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + b
      * d * f * t)) / ((-1) * (b * f))) * f - 2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^
      2)) / (2 * (b * d)))) / ((-1) * (d * f))) * f) ^ 2 + b * f ^ 2 * (s1 * s2) ^ 2 = (f ^ 2 * w1 ^ 2) / (4 * d)
      := by
    rational [hw1]
  have e9n : d * (b * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + -1 * ((b * ((s1
      ^ 2 * (d * f) - (2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^ 2)) / (2 * (b * d))) + b
      * d * f * t)) / ((-1) * (b * f))) * f - 2 * b * d * ((s2 ^ 2 * (b * f) - (2 * b * d * f * t - d * f * s1 ^
      2)) / (2 * (b * d)))) / ((-1) * (d * f))) * f) ^ 2 + b * f ^ 2 * (s1 * s2) ^ 2 ≠ 0 := by
    rw [e9]; exact (div_ne_zero (mul_ne_zero (pow_ne_zero 2 k5) (pow_ne_zero 2 k7w)) (mul_ne_zero (by norm_num) k4))
  substitution_goals [e8, e9] [← hs1, ← hs2]
  all_goals rational [hw1]

theorem listRule20_fractional_real : listRule20.HoldsF .real := listRule20_subst Laws.real

theorem listRule20_fractional_complex : listRule20.HoldsF .complex := listRule20_subst Laws.complex

end OSR.Rubi.S1_1_1_3
