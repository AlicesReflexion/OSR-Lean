module

public import OSR.Rubi.C1.S1_1_2_8.Stated
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.LinearCombinationNear

/-! # Section 1.1.2.8: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi.S1_1_2_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule87_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule87.conditions rule87.body rule87.result rule87.integrals
      rule87.substs := by
  refine L.subst_derived (derivative% (inner rule87)) (derivative% (transformed rule87)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule87] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + b * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + b * t ^ 2) 2 = s2 at *
  have k1 : s1 * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s1) * (s2) by rational, h0, zero_mul])
  have ns1 : c + d * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s2) * (s1) by rational, h0, zero_mul])
  have ns2 : a + b * t ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  obtain rfl : a = s2 ^ 2 - (b * t ^ 2) := by rw [hs2]; rational
  have e4 : s1 * s2 ≠ 0 := (mul_ne_zero k2 k3)
  have k5 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  have e6 : d ^ 2 ≠ 0 := (pow_ne_zero 2 k5)
  have r7 : (b * (s1 ^ 2 - (d * t)) ^ 2 + (s2 ^ 2 - (b * t ^ 2)) * d ^ 2) * (d ^ 2)⁻¹ + -1 * 2 * b * (s1 ^ 2 - (d *
      t)) * s1 ^ 2 * (d ^ 2)⁻¹ + b * s1 ^ 4 * (d ^ 2)⁻¹ = s2 ^ 2 - (b * t ^ 2) + b * t ^ 2 := by
    rational
  have e8 : s2 ≠ 0 := k3
  simp only [r7, gs2]
  substitution_goals [] [← hs1, ← hs2]
  all_goals rational

theorem rule87_fractional_real : rule87.HoldsF .real := rule87_subst Laws.real

theorem rule87_fractional_complex : rule87.HoldsF .complex := rule87_subst Laws.complex

theorem rule118_subst [CharZero 𝕜] (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule118.conditions rule118.body rule118.result rule118.integrals
      rule118.substs := by
  refine L.subst_derived (derivative% (inner rule118)) (derivative% (transformed rule118)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule118] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "c" + env "d" * t ≠ 0 := O.radicand_linear (f := fun v => env "c" + env "d" * v)
    (a := env "c") (b := env "d") (hN.mono fun v hv => by
      simp only [rule118] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ns1 ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + b * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + b * t ^ 2) 2 = s2 at *
  have k1 : t * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show t * s2 = (s2) * (t) by rational, h0, zero_mul])
  have ns2 : a + b * t ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  obtain rfl : a = s2 ^ 2 - (b * t ^ 2) := by rw [hs2]; rational
  have k4 : t ≠ 0 := fun h0 => k1 (by
    rw [show t * s2 = (t) * (s2) by rational, h0, zero_mul])
  have e5 : t * s2 = s2 * t := by rational
  have e5n : t * s2 ≠ 0 := by rw [e5]; exact (mul_ne_zero k3 k4)
  have k6 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  have e7 : d ^ 2 ≠ 0 := (pow_ne_zero 2 k6)
  have r8 : (b * (s1 ^ 2 - (d * t)) ^ 2 + (s2 ^ 2 - (b * t ^ 2)) * d ^ 2) * (d ^ 2)⁻¹ + -1 * 2 * b * (s1 ^ 2 - (d *
      t)) * s1 ^ 2 * (d ^ 2)⁻¹ + b * s1 ^ 4 * (d ^ 2)⁻¹ = s2 ^ 2 - (b * t ^ 2) + b * t ^ 2 := by
    rational
  have e9 : (s1 ^ 2 - (d * t) + -1 * s1 ^ 2) * s2 = (-1) * (d * s2 * t) := by rational
  have e9n : (s1 ^ 2 - (d * t) + -1 * s1 ^ 2) * s2 ≠ 0 := by
    rw [e9]; exact (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero k6 k3) k4))
  simp only [r8, gs2]
  substitution_goals [e9] [← hs1, ← hs2]
  all_goals rational

theorem rule118_fractional_real : rule118.HoldsF .real := rule118_subst Laws.real .real

theorem rule118_fractional_complex : rule118.HoldsF .complex := rule118_subst Laws.complex .complex

theorem rule119_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule119.conditions rule119.body rule119.result rule119.integrals
      rule119.substs := by
  refine L.subst_derived (derivative% (inner rule119)) (derivative% (transformed rule119)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule119] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + b * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + b * t ^ 2) 2 = s2 at *
  have k1 : t * s1 * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show t * s1 * s2 = (s1) * (s2 * t) by rational, h0, zero_mul])
  have ns1 : c + d * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show t * s1 * s2 = (s2) * (s1 * t) by rational, h0, zero_mul])
  have ns2 : a + b * t ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  obtain rfl : a = s2 ^ 2 - (b * t ^ 2) := by rw [hs2]; rational
  have k4 : t ≠ 0 := fun h0 => k1 (by
    rw [show t * s1 * s2 = (t) * (s1 * s2) by rational, h0, zero_mul])
  have e5 : t * s1 * s2 = s1 * s2 * t := by rational
  have e5n : t * s1 * s2 ≠ 0 := by rw [e5]; exact (mul_ne_zero (mul_ne_zero k2 k3) k4)
  have k6 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  have e7 : d ^ 2 ≠ 0 := (pow_ne_zero 2 k6)
  have r8 : (b * (s1 ^ 2 - (d * t)) ^ 2 + (s2 ^ 2 - (b * t ^ 2)) * d ^ 2) * (d ^ 2)⁻¹ + -1 * 2 * b * (s1 ^ 2 - (d *
      t)) * s1 ^ 2 * (d ^ 2)⁻¹ + b * s1 ^ 4 * (d ^ 2)⁻¹ = s2 ^ 2 - (b * t ^ 2) + b * t ^ 2 := by
    rational
  have e9 : (s1 ^ 2 - (d * t) + -1 * s1 ^ 2) * s2 = (-1) * (d * s2 * t) := by rational
  have e9n : (s1 ^ 2 - (d * t) + -1 * s1 ^ 2) * s2 ≠ 0 := by
    rw [e9]; exact (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero k6 k3) k4))
  simp only [r8, gs2]
  substitution_goals [e9] [← hs1, ← hs2]
  all_goals rational

theorem rule119_fractional_real : rule119.HoldsF .real := rule119_subst Laws.real

theorem rule119_fractional_complex : rule119.HoldsF .complex := rule119_subst Laws.complex

theorem rule59_subst [CharZero 𝕜] (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule59.conditions rule59.body rule59.result rule59.integrals
      rule59.substs := by
  refine L.subst_derived (derivative% (inner rule59)) (derivative% (transformed rule59)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule59] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "c" + env "d" * t ≠ 0 := O.radicand_linear (f := fun v => env "c" + env "d" * v)
    (a := env "c") (b := env "d") (hN.mono fun v hv => by
      simp only [rule59] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ns1 ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + b * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + b * t ^ 2) 2 = s2 at *
  have k1 : t * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show t * s2 = (s2) * (t) by rational, h0, zero_mul])
  have ns2 : a + b * t ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : d ≠ 0 := fun h0 => c3 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (-b * c ^ 2) / (d ^ 2) := (eq_div_iff (pow_ne_zero 2 k4)).2 (by linear_combination c1)
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  have k5 : -2 * d * t + s1 ^ 2 ≠ 0 := fun h0 => ns2 (by
    rw [show (-b * (s1 ^ 2 - (d * t)) ^ 2) / (d ^ 2) + b * t ^ 2 = (-2 * d * t + s1 ^ 2) * ((-b * s1 ^ 2) / (d ^
        2)) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = -2 * d * t + s1 ^ 2 := ⟨_, rfl⟩
  have k5w : w1 ≠ 0 := hw1 ▸ k5
  obtain rfl : b = (s2 ^ 2 * (d ^ 2)) / ((-1) * (s1 ^ 2 * w1)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 k2) k5w)), hs2]; rational [hw1]
  have k6 : t ≠ 0 := fun h0 => k1 (by
    rw [show t * s2 = (t) * (s2) by rational [hw1], h0, zero_mul])
  have e7 : t * s2 = s2 * t := by rational [hw1]
  have e7n : t * s2 ≠ 0 := by rw [e7]; exact (mul_ne_zero k3 k6)
  have e8 : s1 ≠ 0 := k2
  have k9 : -d * t + s1 ^ 2 ≠ 0 := fun h0 => c2 (by
    rw [show s1 ^ 2 - (d * t) = (-d * t + s1 ^ 2) * (1) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = -d * t + s1 ^ 2 := ⟨_, rfl⟩
  have k9w : w2 ≠ 0 := hw2 ▸ k9
  have e10 : (-((s2 ^ 2 * (d ^ 2)) / ((-1) * (s1 ^ 2 * w1))) * (s1 ^ 2 - (d * t)) ^ 2) / (d ^ 2) + -1 * (s1 ^ 2 -
      (d * t)) * (s2 * s1⁻¹) ^ 2 = (d * t * s2 ^ 2 * w2) / (s1 ^ 2 * w1) := by
    rational [hw1, hw2]
  have e10n : (-((s2 ^ 2 * (d ^ 2)) / ((-1) * (s1 ^ 2 * w1))) * (s1 ^ 2 - (d * t)) ^ 2) / (d ^ 2) + -1 * (s1 ^ 2 -
      (d * t)) * (s2 * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e10]; exact (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero k4 k6) (pow_ne_zero 2 k3)) k9w)
        (mul_ne_zero (pow_ne_zero 2 k2) k5w))
  substitution_goals [e10] [← hs1, ← hs2]
  all_goals rational [hw1, hw2]

theorem rule59_fractional_real : rule59.HoldsF .real := rule59_subst Laws.real .real

theorem rule59_fractional_complex : rule59.HoldsF .complex := rule59_subst Laws.complex .complex

theorem rule113_subst [CharZero 𝕜] (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule113.conditions rule113.body rule113.result rule113.integrals
      rule113.substs := by
  refine L.subst_derived (derivative% (inner rule113)) (derivative% (transformed rule113)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule113] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "a" + env "b" * t ^ 2 ≠ 0 := O.radicand_square (f := fun v => env "a" + env "b" * v ^ 2)
    (a := env "a") (b := env "b") (hN.mono fun v hv => by
      simp only [rule113] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto) (by intro h; simp [h] at hF)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ns1 ⊢
  obtain ⟨c1, c2⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t ^ 2) 2 = s1 at *
  have ds2 : I.rootDefined (c + d * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (c + d * t) 2 = s2 at *
  have k1 : t * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show t * s2 = (s2) * (t) by rational, h0, zero_mul])
  have ns2 : c + d * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  obtain rfl : a = s1 ^ 2 - (b * t ^ 2) := by rw [hs1]; rational
  obtain rfl : c = s2 ^ 2 - (d * t) := by rw [hs2]; rational
  have k4 : t ≠ 0 := fun h0 => k1 (by
    rw [show t * s2 = (t) * (s2) by rational, h0, zero_mul])
  have e5 : t * s2 = s2 * t := by rational
  have e5n : t * s2 ≠ 0 := by rw [e5]; exact (mul_ne_zero k3 k4)
  have k6 : d ≠ 0 := fun h0 => c2 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  have e7 : d ^ 2 ≠ 0 := (pow_ne_zero 2 k6)
  have r8 : (b * (s2 ^ 2 - (d * t)) ^ 2 + (s1 ^ 2 - (b * t ^ 2)) * d ^ 2) * (d ^ 2)⁻¹ + -1 * 2 * b * (s2 ^ 2 - (d *
      t)) * s2 ^ 2 * (d ^ 2)⁻¹ + b * s2 ^ 4 * (d ^ 2)⁻¹ = s1 ^ 2 - (b * t ^ 2) + b * t ^ 2 := by
    rational
  have e9 : s2 ^ 2 - (d * t) + -1 * s2 ^ 2 = (-1) * (d * t) := by rational
  have e9n : s2 ^ 2 - (d * t) + -1 * s2 ^ 2 ≠ 0 := by rw [e9]; exact (mul_ne_zero (by norm_num) (mul_ne_zero k6 k4))
  simp only [r8, gs1]
  substitution_goals [e9] [← hs1, ← hs2]
  all_goals rational

theorem rule113_fractional_real : rule113.HoldsF .real := rule113_subst Laws.real .real

theorem rule113_fractional_complex : rule113.HoldsF .complex := rule113_subst Laws.complex .complex

end OSR.Rubi.S1_1_2_8
