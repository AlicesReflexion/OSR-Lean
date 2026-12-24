module

public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.LinearCombinationNear

/-! # Section 1.2.1.3: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi.S1_2_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule17_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals
      rule17.substs := by
  refine L.subst_derived (derivative% (inner rule17)) (derivative% (transformed rule17)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule17] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have k1 : s1 * (a + b * t + c * t ^ 2) ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * (a + b * t + c * t ^ 2) = (s1) * (a + b * t + c * t ^ 2) by rational, h0, zero_mul])
  have ns1 : d + e * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  have k3 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * (a + b * t + c * t ^ 2) = (a + b * t + c * t ^ 2) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : s1 * (a + b * t + c * t ^ 2) = s1 * w1 := by rational [hw1]
  have e4n : s1 * (a + b * t + c * t ^ 2) ≠ 0 := by rw [e4]; exact (mul_ne_zero k2 k3w)
  have k5 : e ≠ 0 := fun h0 => c1 (by
    rw [show e = (e) * (1) by rational [hw1], h0, zero_mul])
  have e6 : c * (s1 ^ 2 - (e * t)) ^ 2 + -1 * b * (s1 ^ 2 - (e * t)) * e + a * e ^ 2 + -1 * (2 * c * (s1 ^ 2 - (e *
      t)) + -1 * b * e) * s1 ^ 2 + c * s1 ^ 4 = e ^ 2 * w1 := by
    rational [hw1]
  have e6n : c * (s1 ^ 2 - (e * t)) ^ 2 + -1 * b * (s1 ^ 2 - (e * t)) * e + a * e ^ 2 + -1 * (2 * c * (s1 ^ 2 - (e
      * t)) + -1 * b * e) * s1 ^ 2 + c * s1 ^ 4 ≠ 0 := by
    rw [e6]; exact (mul_ne_zero (pow_ne_zero 2 k5) k3w)
  substitution_goals [e4, e6] [← hs1]
  all_goals rational [hw1]

theorem rule17_fractional_real : rule17.HoldsF .real := rule17_subst Laws.real

theorem rule17_fractional_complex : rule17.HoldsF .complex := rule17_subst Laws.complex

theorem rule77_subst [CharZero 𝕜] (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule77.conditions rule77.body rule77.result rule77.integrals
      rule77.substs := by
  refine L.subst_derived (derivative% (inner rule77)) (derivative% (transformed rule77)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule77] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "d" + env "e" * t ≠ 0 := O.radicand_linear (f := fun v => env "d" + env "e" * v)
    (a := env "d") (b := env "e") (hN.mono fun v hv => by
      simp only [rule77] at hv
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

theorem rule77_fractional_real : rule77.HoldsF .real := rule77_subst Laws.real .real

theorem rule77_fractional_complex : rule77.HoldsF .complex := rule77_subst Laws.complex .complex

theorem rule59_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule59.conditions rule59.body rule59.result rule59.integrals
      rule59.substs := by
  refine L.subst_derived (derivative% (inner rule59)) (derivative% (transformed rule59)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule59] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2, c3, c4⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t + c * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t + c * t ^ 2) 2 = s1 at *
  have k1 : (d + e * t) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (s1) * (d + e * t) by rational, h0, zero_mul])
  have ns1 : a + b * t + c * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : a - d ≠ 0 := fun h0 => c4 (by
    rw [show a + -1 * d = (a - d) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a - d := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  obtain rfl : c = (b ^ 2 - 2 * b * e + e ^ 2) / (4 * w1) := (eq_div_iff (mul_ne_zero (by norm_num) k3w)).2 (by
      first | linear_combination c1 | (simp only [hw1]; linear_combination c1))
  have k4 : a * e - b * d ≠ 0 := fun h0 => c3 (by
    rw [show b * d + -1 * a * e = (a * e - b * d) * (-1) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = a * e - b * d := ⟨_, rfl⟩
  have k4w : w2 ≠ 0 := hw2 ▸ k4
  obtain rfl : g = (-b * e * f + e ^ 2 * f) / (2 * w2) := (eq_div_iff (mul_ne_zero (by norm_num) k4w)).2 (by first
      | linear_combination c2 | (simp only [hw1, hw2]; linear_combination c2))
  have k5 : d + e * t ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (d + e * t) * (s1) by rational [hw1, hw2], h0, zero_mul])
  obtain ⟨w3, hw3⟩ : ∃ w, w = d + e * t := ⟨_, rfl⟩
  have k5w : w3 ≠ 0 := hw3 ▸ k5
  have e6 : (d + e * t) * s1 = s1 * w3 := by rational [hw1, hw2, hw3]
  have e6n : (d + e * t) * s1 ≠ 0 := by rw [e6]; exact (mul_ne_zero k2 k5w)
  have e7 : s1 ≠ 0 := k2
  have e8 : b * d + -1 * a * e = (-1) * w2 := by rational [hw1, hw2, hw3]
  have e8n : b * d + -1 * a * e ≠ 0 := by rw [e8]; exact (mul_ne_zero (by norm_num) k4w)
  have e9 : 4 * (a + -1 * d) + -1 * ((2 * (a + -1 * d) + (b + -1 * e) * t) * s1⁻¹) ^ 2 = (4 * (w1 * w3)) / (s1 ^ 2)
      := sub_eq_zero.1 (Eq.trans
    (show 4 * (a + -1 * d) + -1 * ((2 * (a + -1 * d) + (b + -1 * e) * t) * s1⁻¹) ^ 2 - ((4 * (w1 * w3)) / (s1 ^ 2))
        = ((4 * (a - d)) / (s1 ^ 2)) * (s1 ^ 2 - (a + b * t + ((b ^ 2 - 2 * b * e + e ^ 2) / (4 * w1)) * t ^ 2)) by
        rational [hw1, hw2, hw3]) (by rw [hs1, sub_self, mul_zero]))
  have e9n : 4 * (a + -1 * d) + -1 * ((2 * (a + -1 * d) + (b + -1 * e) * t) * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e9]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero k3w k5w)) (pow_ne_zero 2 k2))
  substitution_goals [e6, e8, e9] [← hs1]
  all_goals refine sub_eq_zero.1 (Eq.trans (b := ((f * (b - e)) / (w2 * s1 * w3)) * (s1 ^ 2 - (a + b * t + ((b ^ 2
      - 2 * b * e + e ^ 2) / (4 * w1)) * t ^ 2))) ?_
    (by rw [hs1, sub_self, mul_zero]))
  all_goals rational [hw1, hw2, hw3]

theorem rule59_fractional_real : rule59.HoldsF .real := rule59_subst Laws.real

theorem rule59_fractional_complex : rule59.HoldsF .complex := rule59_subst Laws.complex

end OSR.Rubi.S1_2_1_3
