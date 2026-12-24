module

public import OSR.Rubi.C1.S1_4_3.Stated
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.LinearCombinationNear

/-! # Section 1.4.3: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi.S1_4_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule37_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals
      rule37.substs := by
  refine L.subst_derived (derivative% (inner rule37)) (derivative% (transformed rule37)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule37] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ⊢
  obtain ⟨c1, c2, c3, c4⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t ^ 3) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t ^ 3) 2 = s1 at *
  have k1 : (c + d * t) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (c + d * t) * s1 = (s1) * (c + d * t) by rational, h0, zero_mul])
  have ns1 : a + b * t ^ 3 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : d ≠ 0 := fun h0 => c4 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (-b * c ^ 3) / ((-4) * d ^ 3) := (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 k3))).2
      (by linear_combination c1)
  obtain rfl : e = (-c * f) / (2 * d) := (eq_div_iff (mul_ne_zero (by norm_num) k3)).2 (by linear_combination c2)
  have k4 : c ^ 3 + 4 * d ^ 3 * t ^ 3 ≠ 0 := fun h0 => ns1 (by
    rw [show (-b * c ^ 3) / ((-4) * d ^ 3) + b * t ^ 3 = (c ^ 3 + 4 * d ^ 3 * t ^ 3) * ((b) / (4 * d ^ 3)) by
        rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = c ^ 3 + 4 * d ^ 3 * t ^ 3 := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  obtain rfl : b = (s1 ^ 2 * (4 * d ^ 3)) / (w1) := by
    rw [eq_div_iff k4w, hs1]; rational [hw1]
  have k5 : c + d * t ≠ 0 := fun h0 => k1 (by
    rw [show (c + d * t) * s1 = (c + d * t) * (s1) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = c + d * t := ⟨_, rfl⟩
  have k5w : w2 ≠ 0 := hw2 ▸ k5
  have e6 : (c + d * t) * s1 = s1 * w2 := by rational [hw1, hw2]
  have e6n : (c + d * t) * s1 ≠ 0 := by rw [e6]; exact (mul_ne_zero k2 k5w)
  have k7 : c ≠ 0 := fun h0 => c3 (by
    rw [show c = (c) * (1) by rational [hw1, hw2], h0, zero_mul])
  have e8 : c ≠ 0 := k7
  have e9 : s1 ≠ 0 := k2
  have e10 : d ≠ 0 := k3
  have e11 : 1 + 3 * ((-((s1 ^ 2 * (4 * d ^ 3)) / (w1)) * c ^ 3) / ((-4) * d ^ 3)) * ((1 + 2 * d * t * c⁻¹) * s1⁻¹)
      ^ 2 = (4 * w2 ^ 3) / (w1) := by
    rational [hw1, hw2]
  have e11n : 1 + 3 * ((-((s1 ^ 2 * (4 * d ^ 3)) / (w1)) * c ^ 3) / ((-4) * d ^ 3)) * ((1 + 2 * d * t * c⁻¹) *
      s1⁻¹) ^ 2 ≠ 0 := by
    rw [e11]; exact (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 k5w)) k4w)
  substitution_goals [e6, e11] [← hs1]
  all_goals rational [hw1, hw2]

theorem rule37_fractional_real : rule37.HoldsF .real := rule37_subst Laws.real

theorem rule37_fractional_complex : rule37.HoldsF .complex := rule37_subst Laws.complex

theorem rule38_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals
      rule38.substs := by
  refine L.subst_derived (derivative% (inner rule38)) (derivative% (transformed rule38)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule38] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ⊢
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t ^ 3) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t ^ 3) 2 = s1 at *
  have k1 : (c + d * t) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (c + d * t) * s1 = (s1) * (c + d * t) by rational, h0, zero_mul])
  have ns1 : a + b * t ^ 3 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : d ≠ 0 := fun h0 => c4 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (-b * c ^ 3) / (8 * d ^ 3) := (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 k3))).2 (by
      linear_combination c1)
  have k4 : e ≠ 0 := fun h0 => c5 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : d = (-c * f) / (2 * e) := (eq_div_iff (mul_ne_zero (by norm_num) k4)).2 (by linear_combination c2)
  have k5 : f ≠ 0 := fun h0 => c4 (by
    rw [show (-c * f) / (2 * e) = (f) * ((-c) / (2 * e)) by rational, h0, zero_mul])
  have k6 : e + f * t ≠ 0 := fun h0 => ns1 (by
    rw [show (-b * c ^ 3) / (8 * ((-c * f) / (2 * e)) ^ 3) + b * t ^ 3 = (e + f * t) * ((b * (e ^ 2 - e * f * t + f
        ^ 2 * t ^ 2)) / (f ^ 3)) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = e + f * t := ⟨_, rfl⟩
  have k6w : w1 ≠ 0 := hw1 ▸ k6
  have k7 : e ^ 2 - e * f * t + f ^ 2 * t ^ 2 ≠ 0 := fun h0 => ns1 (by
    rw [show (-b * c ^ 3) / (8 * ((-c * f) / (2 * e)) ^ 3) + b * t ^ 3 = (e ^ 2 - e * f * t + f ^ 2 * t ^ 2) * ((b
        * (e + f * t)) / (f ^ 3)) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = e ^ 2 - e * f * t + f ^ 2 * t ^ 2 := ⟨_, rfl⟩
  have k7w : w2 ≠ 0 := hw2 ▸ k7
  obtain rfl : b = (s1 ^ 2 * (f ^ 3)) / (w1 * w2) := by
    rw [eq_div_iff (mul_ne_zero k6w k7w), hs1]; rational [hw1, hw2]
  have k8 : c ≠ 0 := fun h0 => k1 (by
    rw [show (c + ((-c * f) / (2 * e)) * t) * s1 = (c) * ((-s1 * (-2 * e + f * t)) / (2 * e)) by rational [hw1,
        hw2], h0, zero_mul])
  have k9 : -2 * e + f * t ≠ 0 := fun h0 => k1 (by
    rw [show (c + ((-c * f) / (2 * e)) * t) * s1 = (-2 * e + f * t) * ((-c * s1) / (2 * e)) by rational [hw1, hw2],
        h0, zero_mul])
  obtain ⟨w3, hw3⟩ : ∃ w, w = -2 * e + f * t := ⟨_, rfl⟩
  have k9w : w3 ≠ 0 := hw3 ▸ k9
  have e10 : (c + ((-c * f) / (2 * e)) * t) * s1 = ((-1) * (c * s1 * w3)) / (2 * e) := by rational [hw1, hw2, hw3]
  have e10n : (c + ((-c * f) / (2 * e)) * t) * s1 ≠ 0 := by
    rw [e10]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero k8 k2) k9w)) (mul_ne_zero (by
        norm_num) k4))
  have e11 : e ≠ 0 := k4
  have e12 : s1 ≠ 0 := k2
  have e13 : (-c * f) / (2 * e) = ((-1) * (c * f)) / (2 * e) := by rational [hw1, hw2, hw3]
  have e13n : (-c * f) / (2 * e) ≠ 0 := by
    rw [e13]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero k8 k5)) (mul_ne_zero (by norm_num) k4))
  have e14 : 9 + -1 * ((-((s1 ^ 2 * (f ^ 3)) / (w1 * w2)) * c ^ 3) / (8 * ((-c * f) / (2 * e)) ^ 3)) * ((1 + f * t
      * e⁻¹) ^ 2 * s1⁻¹) ^ 2 = ((-1) * w3 ^ 3) / (e * w2) := by
    rational [hw1, hw2, hw3]
  have e14n : 9 + -1 * ((-((s1 ^ 2 * (f ^ 3)) / (w1 * w2)) * c ^ 3) / (8 * ((-c * f) / (2 * e)) ^ 3)) * ((1 + f * t
      * e⁻¹) ^ 2 * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e14]; exact (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 k9w)) (mul_ne_zero k4 k7w))
  substitution_goals [e10, e14] [← hs1]
  all_goals rational [hw1, hw2, hw3]

theorem rule38_fractional_real : rule38.HoldsF .real := rule38_subst Laws.real

theorem rule38_fractional_complex : rule38.HoldsF .complex := rule38_subst Laws.complex

theorem rule46_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals
      rule46.substs := by
  refine L.subst_derived (derivative% (inner rule46)) (derivative% (transformed rule46)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule46] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "h" = h, env "c" = c, env "d" = d, env "e" = e, env "a" = a,
      env "b" = b at hc hF ⊢
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t ^ 3) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t ^ 3) 2 = s1 at *
  have k1 : (c + d * t + e * t ^ 2) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (c + d * t + e * t ^ 2) * s1 = (s1) * (c + d * t + e * t ^ 2) by rational, h0, zero_mul])
  have ns1 : a + b * t ^ 3 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : h ≠ 0 := fun h0 => c5 (by
    rw [show h = (h) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (-b * g ^ 3) / ((-8) * h ^ 3) := (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 k3))).2
      (by linear_combination c1)
  obtain rfl : f = (-g ^ 2) / (2 * h) := (eq_div_iff (mul_ne_zero (by norm_num) k3)).2 (by linear_combination c2)
  have k4 : b ≠ 0 := fun h0 => ns1 (by
    rw [show (-b * g ^ 3) / ((-8) * h ^ 3) + b * t ^ 3 = (b) * (((g + 2 * h * t) * (g ^ 2 - 2 * g * h * t + 4 * h ^
        2 * t ^ 2)) / (8 * h ^ 3)) by rational, h0, zero_mul])
  have k5 : g ≠ 0 := fun h0 => c4 (by
    rw [show g = (g) * (1) by rational, h0, zero_mul])
  have q2 : (b * d * ((-g ^ 2) / (2 * h)) + b * c * g + -1 * 4 * ((-b * g ^ 3) / ((-8) * h ^ 3)) * e * h) * (2 * h
      ^ 2) = e * ((-1) * (b * g ^ 3)) + (2 * b * c * g * h ^ 2 - b * d * g ^ 2 * h) := by
    rational
  rw [c3, zero_mul] at q2
  obtain rfl : e = (-2 * b * c * g * h ^ 2 + b * d * g ^ 2 * h) / ((-1) * (b * g ^ 3)) := (eq_div_iff (mul_ne_zero
      (by norm_num) (mul_ne_zero k4 (pow_ne_zero 3 k5)))).2 (by linear_combination -q2)
  have k6 : g + 2 * h * t ≠ 0 := fun h0 => ns1 (by
    rw [show (-b * g ^ 3) / ((-8) * h ^ 3) + b * t ^ 3 = (g + 2 * h * t) * ((b * (g ^ 2 - 2 * g * h * t + 4 * h ^ 2
        * t ^ 2)) / (8 * h ^ 3)) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = g + 2 * h * t := ⟨_, rfl⟩
  have k6w : w1 ≠ 0 := hw1 ▸ k6
  have k7 : g ^ 2 - 2 * g * h * t + 4 * h ^ 2 * t ^ 2 ≠ 0 := fun h0 => ns1 (by
    rw [show (-b * g ^ 3) / ((-8) * h ^ 3) + b * t ^ 3 = (g ^ 2 - 2 * g * h * t + 4 * h ^ 2 * t ^ 2) * ((b * (g + 2
        * h * t)) / (8 * h ^ 3)) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = g ^ 2 - 2 * g * h * t + 4 * h ^ 2 * t ^ 2 := ⟨_, rfl⟩
  have k7w : w2 ≠ 0 := hw2 ▸ k7
  obtain rfl : b = (s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2) := by
    rw [eq_div_iff (mul_ne_zero k6w k7w), hs1]; rational [hw1, hw2]
  have k8 : c * g ^ 2 + 2 * c * h ^ 2 * t ^ 2 + d * g ^ 2 * t - d * g * h * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show (c + d * t + ((-2 * ((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * c * g * h ^ 2 + ((s1 ^ 2 * (8 * h ^ 3)) /
        (w1 * w2)) * d * g ^ 2 * h) / ((-1) * (((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * g ^ 3))) * t ^ 2) * s1 = (c *
        g ^ 2 + 2 * c * h ^ 2 * t ^ 2 + d * g ^ 2 * t - d * g * h * t ^ 2) * ((s1) / (g ^ 2)) by rational [hw1,
        hw2], h0, zero_mul])
  obtain ⟨w3, hw3⟩ : ∃ w, w = c * g ^ 2 + 2 * c * h ^ 2 * t ^ 2 + d * g ^ 2 * t - d * g * h * t ^ 2 := ⟨_, rfl⟩
  have k8w : w3 ≠ 0 := hw3 ▸ k8
  have e9 : (c + d * t + ((-2 * ((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * c * g * h ^ 2 + ((s1 ^ 2 * (8 * h ^ 3)) /
      (w1 * w2)) * d * g ^ 2 * h) / ((-1) * (((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * g ^ 3))) * t ^ 2) * s1 = (s1 *
      w3) / (g ^ 2) := by
    rational [hw1, hw2, hw3]
  have e9n : (c + d * t + ((-2 * ((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * c * g * h ^ 2 + ((s1 ^ 2 * (8 * h ^ 3)) /
      (w1 * w2)) * d * g ^ 2 * h) / ((-1) * (((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * g ^ 3))) * t ^ 2) * s1 ≠ 0 := by
    rw [e9]; exact (div_ne_zero (mul_ne_zero k2 k8w) (pow_ne_zero 2 k5))
  have e10 : g ≠ 0 := k5
  have e11 : s1 ≠ 0 := k2
  have e12 : 2 * ((-2 * ((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * c * g * h ^ 2 + ((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2))
      * d * g ^ 2 * h) / ((-1) * (((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * g ^ 3))) * h + -1 * ((s1 ^ 2 * (8 * h ^
      3)) / (w1 * w2) * d * ((-g ^ 2) / (2 * h)) + -1 * 2 * ((-((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * g ^ 3) /
      ((-8) * h ^ 3)) * ((-2 * ((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * c * g * h ^ 2 + ((s1 ^ 2 * (8 * h ^ 3)) / (w1
      * w2)) * d * g ^ 2 * h) / ((-1) * (((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * g ^ 3))) * h) * ((1 + 2 * h * t *
      g⁻¹) * s1⁻¹) ^ 2 = (8 * (h ^ 3 * w3)) / (g ^ 2 * w2) := by
    rational [hw1, hw2, hw3]
  have e12n : 2 * ((-2 * ((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * c * g * h ^ 2 + ((s1 ^ 2 * (8 * h ^ 3)) / (w1 *
      w2)) * d * g ^ 2 * h) / ((-1) * (((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * g ^ 3))) * h + -1 * ((s1 ^ 2 * (8 * h
      ^ 3)) / (w1 * w2) * d * ((-g ^ 2) / (2 * h)) + -1 * 2 * ((-((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * g ^ 3) /
      ((-8) * h ^ 3)) * ((-2 * ((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * c * g * h ^ 2 + ((s1 ^ 2 * (8 * h ^ 3)) / (w1
      * w2)) * d * g ^ 2 * h) / ((-1) * (((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * g ^ 3))) * h) * ((1 + 2 * h * t *
      g⁻¹) * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e12]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 3 k3) k8w)) (mul_ne_zero
        (pow_ne_zero 2 k5) k7w))
  substitution_goals [e9, e12] [← hs1]
  all_goals rational [hw1, hw2, hw3]

theorem rule46_fractional_real : rule46.HoldsF .real := rule46_subst Laws.real

theorem rule46_fractional_complex : rule46.HoldsF .complex := rule46_subst Laws.complex

theorem rule47_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule47.conditions rule47.body rule47.result rule47.integrals
      rule47.substs := by
  refine L.subst_derived (derivative% (inner rule47)) (derivative% (transformed rule47)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule47] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "h" = h, env "c" = c, env "e" = e, env "a" = a, env "b" = b at hc hF ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t ^ 3) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t ^ 3) 2 = s1 at *
  have k1 : (c + e * t ^ 2) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (c + e * t ^ 2) * s1 = (s1) * (c + e * t ^ 2) by rational, h0, zero_mul])
  have ns1 : a + b * t ^ 3 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : h ≠ 0 := fun h0 => c6 (by
    rw [show h = (h) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (-b * g ^ 3) / ((-8) * h ^ 3) := (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 k3))).2
      (by linear_combination c1)
  obtain rfl : f = (-g ^ 2) / (2 * h) := (eq_div_iff (mul_ne_zero (by norm_num) k3)).2 (by linear_combination c2)
  have k4 : b ≠ 0 := fun h0 => ns1 (by
    rw [show (-b * g ^ 3) / ((-8) * h ^ 3) + b * t ^ 3 = (b) * (((g + 2 * h * t) * (g ^ 2 - 2 * g * h * t + 4 * h ^
        2 * t ^ 2)) / (8 * h ^ 3)) by rational, h0, zero_mul])
  have k5 : g ≠ 0 := fun h0 => c5 (by
    rw [show g = (g) * (1) by rational, h0, zero_mul])
  have q2 : (b * c * g + -1 * 4 * ((-b * g ^ 3) / ((-8) * h ^ 3)) * e * h) * (2 * h ^ 2) = e * ((-1) * (b * g ^ 3))
      + (2 * b * c * g * h ^ 2) := by
    rational
  rw [c3, zero_mul] at q2
  obtain rfl : e = (-2 * b * c * g * h ^ 2) / ((-1) * (b * g ^ 3)) := (eq_div_iff (mul_ne_zero (by norm_num)
      (mul_ne_zero k4 (pow_ne_zero 3 k5)))).2 (by linear_combination -q2)
  have k6 : g + 2 * h * t ≠ 0 := fun h0 => ns1 (by
    rw [show (-b * g ^ 3) / ((-8) * h ^ 3) + b * t ^ 3 = (g + 2 * h * t) * ((b * (g ^ 2 - 2 * g * h * t + 4 * h ^ 2
        * t ^ 2)) / (8 * h ^ 3)) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = g + 2 * h * t := ⟨_, rfl⟩
  have k6w : w1 ≠ 0 := hw1 ▸ k6
  have k7 : g ^ 2 - 2 * g * h * t + 4 * h ^ 2 * t ^ 2 ≠ 0 := fun h0 => ns1 (by
    rw [show (-b * g ^ 3) / ((-8) * h ^ 3) + b * t ^ 3 = (g ^ 2 - 2 * g * h * t + 4 * h ^ 2 * t ^ 2) * ((b * (g + 2
        * h * t)) / (8 * h ^ 3)) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = g ^ 2 - 2 * g * h * t + 4 * h ^ 2 * t ^ 2 := ⟨_, rfl⟩
  have k7w : w2 ≠ 0 := hw2 ▸ k7
  obtain rfl : b = (s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2) := by
    rw [eq_div_iff (mul_ne_zero k6w k7w), hs1]; rational [hw1, hw2]
  have k8 : c ≠ 0 := fun h0 => k1 (by
    rw [show (c + ((-2 * ((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * c * g * h ^ 2) / ((-1) * (((s1 ^ 2 * (8 * h ^ 3)) /
        (w1 * w2)) * g ^ 3))) * t ^ 2) * s1 = (c) * ((s1 * (g ^ 2 + 2 * h ^ 2 * t ^ 2)) / (g ^ 2)) by rational
        [hw1, hw2], h0, zero_mul])
  have k9 : g ^ 2 + 2 * h ^ 2 * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show (c + ((-2 * ((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * c * g * h ^ 2) / ((-1) * (((s1 ^ 2 * (8 * h ^ 3)) /
        (w1 * w2)) * g ^ 3))) * t ^ 2) * s1 = (g ^ 2 + 2 * h ^ 2 * t ^ 2) * ((c * s1) / (g ^ 2)) by rational [hw1,
        hw2], h0, zero_mul])
  obtain ⟨w3, hw3⟩ : ∃ w, w = g ^ 2 + 2 * h ^ 2 * t ^ 2 := ⟨_, rfl⟩
  have k9w : w3 ≠ 0 := hw3 ▸ k9
  have e10 : (c + ((-2 * ((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * c * g * h ^ 2) / ((-1) * (((s1 ^ 2 * (8 * h ^ 3)) /
      (w1 * w2)) * g ^ 3))) * t ^ 2) * s1 = (c * s1 * w3) / (g ^ 2) := by
    rational [hw1, hw2, hw3]
  have e10n : (c + ((-2 * ((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * c * g * h ^ 2) / ((-1) * (((s1 ^ 2 * (8 * h ^ 3))
      / (w1 * w2)) * g ^ 3))) * t ^ 2) * s1 ≠ 0 := by
    rw [e10]; exact (div_ne_zero (mul_ne_zero (mul_ne_zero k8 k2) k9w) (pow_ne_zero 2 k5))
  have e11 : g ≠ 0 := k5
  have e12 : s1 ≠ 0 := k2
  have e13 : (-2 * ((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * c * g * h ^ 2) / ((-1) * (((s1 ^ 2 * (8 * h ^ 3)) / (w1 *
      w2)) * g ^ 3)) = (2 * (c * h ^ 2)) / (g ^ 2) := by
    rational [hw1, hw2, hw3]
  have e13n : (-2 * ((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * c * g * h ^ 2) / ((-1) * (((s1 ^ 2 * (8 * h ^ 3)) / (w1
      * w2)) * g ^ 3)) ≠ 0 := by
    rw [e13]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero k8 (pow_ne_zero 2 k3))) (pow_ne_zero 2 k5))
  have e14 : 1 + ((-((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * g ^ 3) / ((-8) * h ^ 3)) * ((1 + 2 * h * t * g⁻¹) *
      s1⁻¹) ^ 2 = (2 * w3) / (w2) := by
    rational [hw1, hw2, hw3]
  have e14n : 1 + ((-((s1 ^ 2 * (8 * h ^ 3)) / (w1 * w2)) * g ^ 3) / ((-8) * h ^ 3)) * ((1 + 2 * h * t * g⁻¹) *
      s1⁻¹) ^ 2 ≠ 0 := by
    rw [e14]; exact (div_ne_zero (mul_ne_zero (by norm_num) k9w) k7w)
  substitution_goals [e10, e14] [← hs1]
  all_goals rational [hw1, hw2, hw3]

theorem rule47_fractional_real : rule47.HoldsF .real := rule47_subst Laws.real

theorem rule47_fractional_complex : rule47.HoldsF .complex := rule47_subst Laws.complex

theorem rule32_subst [CharZero 𝕜] (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals
      rule32.substs := by
  refine L.subst_derived (derivative% (inner rule32)) (derivative% (transformed rule32)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule32] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns2 : env "c" * t ^ 2 + env "d" * I.root (env "a" + env "b" * t ^ 4) 2 ≠ 0 := fun h0 => by
    have q := L.root_sq (env "a" + env "b" * t ^ 4) (by tauto)
    have r : env "d" ^ 2 * env "a" = 0 := by
      linear_combination (env "d" * I.root (env "a" + env "b" * t ^ 4) 2 - env "c" * t ^ 2) * h0 -
        env "d" ^ 2 * q + t ^ 4 * hc.1
    exact (mul_ne_zero (pow_ne_zero 2 hc.2.2) hc.2.1) r
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ns2 ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t ^ 4) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t ^ 4) 2 = s1 at *
  have ds2 : I.rootDefined (c * t ^ 2 + d * s1) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (c * t ^ 2 + d * s1) 2 = s2 at *
  have k1 : s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 = (s1) * (1) by rational, h0, zero_mul])
  have ns1 : a + b * t ^ 4 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => ns2 (by rw [← hs2, h0]; ring)
  have k4 : d ≠ 0 := fun h0 => c3 (by
    rw [show d = (d) * (1) by rational, h0, zero_mul])
  obtain rfl : b = (-c ^ 2) / ((-1) * d ^ 2) := (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 k4))).2 (by
      linear_combination c1)
  obtain rfl : a = s1 ^ 2 - (c ^ 2 * t ^ 4 / d ^ 2) := by rw [hs1]; rational
  have e5 : s1 ≠ 0 := k2
  have e6 : s2 ≠ 0 := k3
  have k7 : -c * t ^ 2 + d * s1 ≠ 0 := fun h0 => c2 (by
    rw [show s1 ^ 2 - (c ^ 2 * t ^ 4 / d ^ 2) = (-c * t ^ 2 + d * s1) * ((c * t ^ 2 + d * s1) / (d ^ 2)) by
        rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = -c * t ^ 2 + d * s1 := ⟨_, rfl⟩
  have k7w : w1 ≠ 0 := hw1 ▸ k7
  have e8 : 1 + -1 * 2 * c * (t * s2⁻¹) ^ 2 = (w1) / (s2 ^ 2) := sub_eq_zero.1 (Eq.trans
    (show 1 + -1 * 2 * c * (t * s2⁻¹) ^ 2 - ((w1) / (s2 ^ 2)) = ((1) / (s2 ^ 2)) * (s2 ^ 2 - (c * t ^ 2 + d * s1))
        by rational [hw1]) (by rw [hs2, sub_self, mul_zero]))
  have e8n : 1 + -1 * 2 * c * (t * s2⁻¹) ^ 2 ≠ 0 := by rw [e8]; exact (div_ne_zero k7w (pow_ne_zero 2 k3))
  substitution_goals [e8] [← hs1, ← hs2]
  all_goals refine sub_eq_zero.1 (Eq.trans (b := ((-c * t ^ 2) / (s1 * s2 * w1)) * (s2 ^ 2 - (c * t ^ 2 + d * s1)))
      ?_
    (by rw [hs2, sub_self, mul_zero]))
  all_goals rational [hw1]

theorem rule32_fractional_real : rule32.HoldsF .real := rule32_subst Laws.real .real

theorem rule32_fractional_complex : rule32.HoldsF .complex := rule32_subst Laws.complex .complex

end OSR.Rubi.S1_4_3
