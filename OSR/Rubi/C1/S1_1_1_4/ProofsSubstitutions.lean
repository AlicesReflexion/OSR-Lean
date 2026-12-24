module

public import OSR.Rubi.C1.S1_1_1_4.Stated
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.LinearCombinationNear

/-! # Section 1.1.1.4: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi.S1_1_1_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule28_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals
      rule28.substs := by
  refine L.subst_derived (derivative% (inner rule28)) (derivative% (transformed rule28)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule28] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
      env "h" = h at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have ds2 : I.rootDefined (e + f * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (e + f * t) 2 = s2 at *
  have ds3 : I.rootDefined (g + h * t) 2 := by assumption
  have hs3 := L.root_sq _ ds3
  generalize gs3 : I.root (g + h * t) 2 = s3 at *
  have k1 : (a + b * t) * s1 * s2 * s3 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s1) * (s2 * s3 * (a + b * t)) by rational, h0, zero_mul])
  have ns1 : c + d * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s2) * (s1 * s3 * (a + b * t)) by rational, h0, zero_mul])
  have ns2 : e + f * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : s3 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s3) * (s1 * s2 * (a + b * t)) by rational, h0, zero_mul])
  have ns3 : g + h * t ≠ 0 := by rw [← hs3]; exact pow_ne_zero 2 k4
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  obtain rfl : e = s2 ^ 2 - (f * t) := by rw [hs2]; rational
  obtain rfl : g = s3 ^ 2 - (h * t) := by rw [hs3]; rational
  have k5 : a + b * t ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (a + b * t) * (s1 * s2 * s3) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t := ⟨_, rfl⟩
  have k5w : w1 ≠ 0 := hw1 ▸ k5
  have e6 : (a + b * t) * s1 * s2 * s3 = s1 * s2 * s3 * w1 := by rational [hw1]
  have e6n : (a + b * t) * s1 * s2 * s3 ≠ 0 := by
    rw [e6]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero k2 k3) k4) k5w)
  have k7 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational [hw1], h0, zero_mul])
  have e8 : d ≠ 0 := k7
  have r9 : (d * (s2 ^ 2 - (f * t)) + -1 * (s1 ^ 2 - (d * t)) * f) * d⁻¹ + f * s1 ^ 2 * d⁻¹ = s2 ^ 2 - (f * t) + f
      * t := by
    rational [hw1]
  have r10 : (d * (s3 ^ 2 - (h * t)) + -1 * (s1 ^ 2 - (d * t)) * h) * d⁻¹ + h * s1 ^ 2 * d⁻¹ = s3 ^ 2 - (h * t) + h
      * t := by
    rational [hw1]
  have e11 : (b * (s1 ^ 2 - (d * t)) + -1 * a * d + -1 * b * s1 ^ 2) * s2 * s3 = (-1) * (d * s2 * s3 * w1) := by
    rational [hw1]
  have e11n : (b * (s1 ^ 2 - (d * t)) + -1 * a * d + -1 * b * s1 ^ 2) * s2 * s3 ≠ 0 := by
    rw [e11]; exact (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero k7 k3) k4) k5w))
  simp only [r9, gs2, r10, gs3]
  substitution_goals [e6, e11] [← hs1, ← hs2, ← hs3]
  all_goals rational [hw1]

theorem rule28_fractional_real : rule28.HoldsF .real := rule28_subst Laws.real

theorem rule28_fractional_complex : rule28.HoldsF .complex := rule28_subst Laws.complex

theorem rule29_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals
      rule29.substs := by
  refine L.subst_derived (derivative% (inner rule29)) (derivative% (transformed rule29)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule29] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
      env "h" = h at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have ds2 : I.rootDefined (e + f * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (e + f * t) 2 = s2 at *
  have ds3 : I.rootDefined (g + h * t) 2 := by assumption
  have hs3 := L.root_sq _ ds3
  generalize gs3 : I.root (g + h * t) 2 = s3 at *
  have k1 : (a + b * t) * s1 * s2 * s3 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s1) * (s2 * s3 * (a + b * t)) by rational, h0, zero_mul])
  have ns1 : c + d * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s2) * (s1 * s3 * (a + b * t)) by rational, h0, zero_mul])
  have ns2 : e + f * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : s3 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s3) * (s1 * s2 * (a + b * t)) by rational, h0, zero_mul])
  have ns3 : g + h * t ≠ 0 := by rw [← hs3]; exact pow_ne_zero 2 k4
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  obtain rfl : e = s2 ^ 2 - (f * t) := by rw [hs2]; rational
  obtain rfl : g = s3 ^ 2 - (h * t) := by rw [hs3]; rational
  have k5 : a + b * t ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (a + b * t) * (s1 * s2 * s3) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t := ⟨_, rfl⟩
  have k5w : w1 ≠ 0 := hw1 ▸ k5
  have e6 : (a + b * t) * s1 * s2 * s3 = s1 * s2 * s3 * w1 := by rational [hw1]
  have e6n : (a + b * t) * s1 * s2 * s3 ≠ 0 := by
    rw [e6]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero k2 k3) k4) k5w)
  have k7 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational [hw1], h0, zero_mul])
  have e8 : d ≠ 0 := k7
  have r9 : (d * (s2 ^ 2 - (f * t)) + -1 * (s1 ^ 2 - (d * t)) * f) * d⁻¹ + f * s1 ^ 2 * d⁻¹ = s2 ^ 2 - (f * t) + f
      * t := by
    rational [hw1]
  have r10 : (d * (s3 ^ 2 - (h * t)) + -1 * (s1 ^ 2 - (d * t)) * h) * d⁻¹ + h * s1 ^ 2 * d⁻¹ = s3 ^ 2 - (h * t) + h
      * t := by
    rational [hw1]
  have e11 : (b * (s1 ^ 2 - (d * t)) + -1 * a * d + -1 * b * s1 ^ 2) * s2 * s3 = (-1) * (d * s2 * s3 * w1) := by
    rational [hw1]
  have e11n : (b * (s1 ^ 2 - (d * t)) + -1 * a * d + -1 * b * s1 ^ 2) * s2 * s3 ≠ 0 := by
    rw [e11]; exact (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero k7 k3) k4) k5w))
  simp only [r9, gs2, r10, gs3]
  substitution_goals [e6, e11] [← hs1, ← hs2, ← hs3]
  all_goals rational [hw1]

theorem rule29_fractional_real : rule29.HoldsF .real := rule29_subst Laws.real

theorem rule29_fractional_complex : rule29.HoldsF .complex := rule29_subst Laws.complex

theorem listRule29_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" listRule29.conditions listRule29.body listRule29.result listRule29.integrals
      listRule29.substs := by
  refine L.subst_derived (derivative% (inner listRule29)) (derivative% (transformed listRule29)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule29] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
      env "h" = h at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (c + d * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (c + d * t) 2 = s1 at *
  have ds2 : I.rootDefined (e + f * t) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (e + f * t) 2 = s2 at *
  have ds3 : I.rootDefined (g + h * t) 2 := by assumption
  have hs3 := L.root_sq _ ds3
  generalize gs3 : I.root (g + h * t) 2 = s3 at *
  have k1 : (a + b * t) * s1 * s2 * s3 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s1) * (s2 * s3 * (a + b * t)) by rational, h0, zero_mul])
  have ns1 : c + d * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s2) * (s1 * s3 * (a + b * t)) by rational, h0, zero_mul])
  have ns2 : e + f * t ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : s3 ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (s3) * (s1 * s2 * (a + b * t)) by rational, h0, zero_mul])
  have ns3 : g + h * t ≠ 0 := by rw [← hs3]; exact pow_ne_zero 2 k4
  obtain rfl : c = s1 ^ 2 - (d * t) := by rw [hs1]; rational
  obtain rfl : e = s2 ^ 2 - (f * t) := by rw [hs2]; rational
  obtain rfl : g = s3 ^ 2 - (h * t) := by rw [hs3]; rational
  have k5 : a + b * t ≠ 0 := fun h0 => k1 (by
    rw [show (a + b * t) * s1 * s2 * s3 = (a + b * t) * (s1 * s2 * s3) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t := ⟨_, rfl⟩
  have k5w : w1 ≠ 0 := hw1 ▸ k5
  have e6 : (a + b * t) * s1 * s2 * s3 = s1 * s2 * s3 * w1 := by rational [hw1]
  have e6n : (a + b * t) * s1 * s2 * s3 ≠ 0 := by
    rw [e6]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero k2 k3) k4) k5w)
  have k7 : d ≠ 0 := fun h0 => c1 (by
    rw [show d = (d) * (1) by rational [hw1], h0, zero_mul])
  have e8 : d ≠ 0 := k7
  have r9 : (d * (s2 ^ 2 - (f * t)) + -1 * (s1 ^ 2 - (d * t)) * f) * d⁻¹ + f * s1 ^ 2 * d⁻¹ = s2 ^ 2 - (f * t) + f
      * t := by
    rational [hw1]
  have r10 : (d * (s3 ^ 2 - (h * t)) + -1 * (s1 ^ 2 - (d * t)) * h) * d⁻¹ + h * s1 ^ 2 * d⁻¹ = s3 ^ 2 - (h * t) + h
      * t := by
    rational [hw1]
  have e11 : (b * (s1 ^ 2 - (d * t)) + -1 * a * d + -1 * b * s1 ^ 2) * s2 * s3 = (-1) * (d * s2 * s3 * w1) := by
    rational [hw1]
  have e11n : (b * (s1 ^ 2 - (d * t)) + -1 * a * d + -1 * b * s1 ^ 2) * s2 * s3 ≠ 0 := by
    rw [e11]; exact (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero k7 k3) k4) k5w))
  simp only [r9, gs2, r10, gs3]
  substitution_goals [e6, e11] [← hs1, ← hs2, ← hs3]
  all_goals rational [hw1]

theorem listRule29_fractional_real : listRule29.HoldsF .real := listRule29_subst Laws.real

theorem listRule29_fractional_complex : listRule29.HoldsF .complex := listRule29_subst Laws.complex

end OSR.Rubi.S1_1_1_4
