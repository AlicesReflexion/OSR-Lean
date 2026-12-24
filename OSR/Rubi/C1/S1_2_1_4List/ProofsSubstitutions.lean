module

public import OSR.Rubi.C1.S1_2_1_4List.Stated
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.LinearCombinationNear

/-! # Section 1.2.1.4: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi.S1_2_1_4List

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule30_subst [CharZero 𝕜] (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" listRule30.conditions listRule30.body listRule30.result listRule30.integrals
      listRule30.substs := by
  refine L.subst_derived (derivative% (inner listRule30)) (derivative% (transformed listRule30)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule30] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "d" + env "e" * t ≠ 0 := O.radicand_linear (f := fun v => env "d" + env "e" * v)
    (a := env "d") (b := env "e") (hN.mono fun v hv => by
      simp only [listRule30] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b,
      env "c" = c at hc hF ns1 ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + b * t + c * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + b * t + c * t ^ 2) 2 = s2 at *
  have k1 : (f + g * t) * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show (f + g * t) * s2 = (s2) * (f + g * t) by rational, h0, zero_mul])
  have ns2 : a + b * t + c * t ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : e ≠ 0 := fun h0 => c2 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (b * d * e - c * d ^ 2) / (e ^ 2) := (eq_div_iff (pow_ne_zero 2 k4)).2 (by linear_combination c1)
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  obtain rfl : b = (s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^ 4)) / (e * s1 ^ 2) := by
    rw [eq_div_iff (mul_ne_zero k4 (pow_ne_zero 2 k2)), hs2]; rational
  have k5 : f + g * t ≠ 0 := fun h0 => k1 (by
    rw [show (f + g * t) * s2 = (f + g * t) * (s2) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = f + g * t := ⟨_, rfl⟩
  have k5w : w1 ≠ 0 := hw1 ▸ k5
  have e6 : (f + g * t) * s2 = s2 * w1 := by rational [hw1]
  have e6n : (f + g * t) * s2 ≠ 0 := by rw [e6]; exact (mul_ne_zero k3 k5w)
  have e7 : s1 ≠ 0 := k2
  have k8 : c ≠ 0 := fun h0 => c3 (by
    rw [show c = (c) * (1) by rational [hw1], h0, zero_mul])
  have e9 : c * (e * f + (s1 ^ 2 - (e * t)) * g) + -1 * ((s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^ 4))
      / (e * s1 ^ 2)) * e * g + e ^ 2 * g * (s2 * s1⁻¹) ^ 2 = c * e * w1 := by
    rational [hw1]
  have e9n : c * (e * f + (s1 ^ 2 - (e * t)) * g) + -1 * ((s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^
      4)) / (e * s1 ^ 2)) * e * g + e ^ 2 * g * (s2 * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e9]; exact (mul_ne_zero (mul_ne_zero k8 k4) k5w)
  substitution_goals [e6, e9] [← hs1, ← hs2]
  all_goals rational [hw1]

theorem listRule30_fractional_real : listRule30.HoldsF .real := listRule30_subst Laws.real .real

theorem listRule30_fractional_complex : listRule30.HoldsF .complex := listRule30_subst Laws.complex .complex

theorem listRule31_subst [CharZero 𝕜] (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" listRule31.conditions listRule31.body listRule31.result listRule31.integrals
      listRule31.substs := by
  refine L.subst_derived (derivative% (inner listRule31)) (derivative% (transformed listRule31)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule31] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "d" + env "e" * t ≠ 0 := O.radicand_linear (f := fun v => env "d" + env "e" * v)
    (a := env "d") (b := env "e") (hN.mono fun v hv => by
      simp only [listRule31] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "c" = c at hc hF ns1 ⊢
  obtain ⟨c1, c2⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + c * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + c * t ^ 2) 2 = s2 at *
  have k1 : (f + g * t) * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show (f + g * t) * s2 = (s2) * (f + g * t) by rational, h0, zero_mul])
  have ns2 : a + c * t ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : e ≠ 0 := fun h0 => c2 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (-c * d ^ 2) / (e ^ 2) := (eq_div_iff (pow_ne_zero 2 k4)).2 (by linear_combination c1)
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  have k5 : -2 * e * t + s1 ^ 2 ≠ 0 := fun h0 => ns2 (by
    rw [show (-c * (s1 ^ 2 - (e * t)) ^ 2) / (e ^ 2) + c * t ^ 2 = (-2 * e * t + s1 ^ 2) * ((-c * s1 ^ 2) / (e ^
        2)) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = -2 * e * t + s1 ^ 2 := ⟨_, rfl⟩
  have k5w : w1 ≠ 0 := hw1 ▸ k5
  obtain rfl : c = (s2 ^ 2 * (e ^ 2)) / ((-1) * (s1 ^ 2 * w1)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 k2) k5w)), hs2]; rational [hw1]
  have k6 : f + g * t ≠ 0 := fun h0 => k1 (by
    rw [show (f + g * t) * s2 = (f + g * t) * (s2) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = f + g * t := ⟨_, rfl⟩
  have k6w : w2 ≠ 0 := hw2 ▸ k6
  have e7 : (f + g * t) * s2 = s2 * w2 := by rational [hw1, hw2]
  have e7n : (f + g * t) * s2 ≠ 0 := by rw [e7]; exact (mul_ne_zero k3 k6w)
  have e8 : s1 ≠ 0 := k2
  have e9 : ((s2 ^ 2 * (e ^ 2)) / ((-1) * (s1 ^ 2 * w1))) * (e * f + (s1 ^ 2 - (e * t)) * g) + e ^ 2 * g * (s2 *
      s1⁻¹) ^ 2 = ((-1) * (s2 ^ 2 * e ^ 3 * w2)) / (s1 ^ 2 * w1) := by
    rational [hw1, hw2]
  have e9n : ((s2 ^ 2 * (e ^ 2)) / ((-1) * (s1 ^ 2 * w1))) * (e * f + (s1 ^ 2 - (e * t)) * g) + e ^ 2 * g * (s2 *
      s1⁻¹) ^ 2 ≠ 0 := by
    rw [e9]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 k3)
        (pow_ne_zero 3 k4)) k6w)) (mul_ne_zero (pow_ne_zero 2 k2) k5w))
  substitution_goals [e7, e9] [← hs1, ← hs2]
  all_goals rational [hw1, hw2]

theorem listRule31_fractional_real : listRule31.HoldsF .real := listRule31_subst Laws.real .real

theorem listRule31_fractional_complex : listRule31.HoldsF .complex := listRule31_subst Laws.complex .complex

end OSR.Rubi.S1_2_1_4List
