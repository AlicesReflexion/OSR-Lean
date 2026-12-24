module

public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.LinearCombinationNear

/-! # Section 1.2.1.2: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi.S1_2_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule54_subst [CharZero 𝕜] (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule54.conditions rule54.body rule54.result rule54.integrals
      rule54.substs := by
  refine L.subst_derived (derivative% (inner rule54)) (derivative% (transformed rule54)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule54] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "d" + env "e" * t ≠ 0 := O.radicand_linear (f := fun v => env "d" + env "e" * v)
    (a := env "d") (b := env "e") (hN.mono fun v hv => by
      simp only [rule54] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ns1 ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have k1 : a + b * t + c * t ^ 2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  have k3 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + b * t + c * t ^ 2 = (a + b * t + c * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : a + b * t + c * t ^ 2 = w1 := by rational [hw1]
  have e4n : a + b * t + c * t ^ 2 ≠ 0 := by rw [e4]; exact k3w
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

theorem rule54_fractional_real : rule54.HoldsF .real := rule54_subst Laws.real .real

theorem rule54_fractional_complex : rule54.HoldsF .complex := rule54_subst Laws.complex .complex

theorem rule57_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule57.conditions rule57.body rule57.result rule57.integrals
      rule57.substs := by
  refine L.subst_derived (derivative% (inner rule57)) (derivative% (transformed rule57)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule57] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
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

theorem rule57_fractional_real : rule57.HoldsF .real := rule57_subst Laws.real

theorem rule57_fractional_complex : rule57.HoldsF .complex := rule57_subst Laws.complex

theorem listRule72_subst [CharZero 𝕜] (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" listRule72.conditions listRule72.body listRule72.result listRule72.integrals
      listRule72.substs := by
  refine L.subst_derived (derivative% (inner listRule72)) (derivative% (transformed listRule72)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule72] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "d" + env "e" * t ≠ 0 := O.radicand_linear (f := fun v => env "d" + env "e" * v)
    (a := env "d") (b := env "e") (hN.mono fun v hv => by
      simp only [listRule72] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ns1 ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have k1 : a + b * t + c * t ^ 2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  have k3 : a + b * t + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + b * t + c * t ^ 2 = (a + b * t + c * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + b * t + c * t ^ 2 := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : a + b * t + c * t ^ 2 = w1 := by rational [hw1]
  have e4n : a + b * t + c * t ^ 2 ≠ 0 := by rw [e4]; exact k3w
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

theorem listRule72_fractional_real : listRule72.HoldsF .real := listRule72_subst Laws.real .real

theorem listRule72_fractional_complex : listRule72.HoldsF .complex := listRule72_subst Laws.complex .complex

theorem listRule73_subst [CharZero 𝕜] (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" listRule73.conditions listRule73.body listRule73.result listRule73.integrals
      listRule73.substs := by
  refine L.subst_derived (derivative% (inner listRule73)) (derivative% (transformed listRule73)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule73] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "d" + env "e" * t ≠ 0 := O.radicand_linear (f := fun v => env "d" + env "e" * v)
    (a := env "d") (b := env "e") (hN.mono fun v hv => by
      simp only [listRule73] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at hc hF ns1 ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have k1 : a + c * t ^ 2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  have k3 : a + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show a + c * t ^ 2 = (a + c * t ^ 2) * (1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + c * t ^ 2 := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : a + c * t ^ 2 = w1 := by rational [hw1]
  have e4n : a + c * t ^ 2 ≠ 0 := by rw [e4]; exact k3w
  have k5 : e ≠ 0 := fun h0 => c1 (by
    rw [show e = (e) * (1) by rational [hw1], h0, zero_mul])
  have e6 : c * (s1 ^ 2 - (e * t)) ^ 2 + a * e ^ 2 + -1 * 2 * c * (s1 ^ 2 - (e * t)) * s1 ^ 2 + c * s1 ^ 4 = e ^ 2
      * w1 := by
    rational [hw1]
  have e6n : c * (s1 ^ 2 - (e * t)) ^ 2 + a * e ^ 2 + -1 * 2 * c * (s1 ^ 2 - (e * t)) * s1 ^ 2 + c * s1 ^ 4 ≠ 0 :=
      by
    rw [e6]; exact (mul_ne_zero (pow_ne_zero 2 k5) k3w)
  substitution_goals [e4, e6] [← hs1]
  all_goals rational [hw1]

theorem listRule73_fractional_real : listRule73.HoldsF .real := listRule73_subst Laws.real .real

theorem listRule73_fractional_complex : listRule73.HoldsF .complex := listRule73_subst Laws.complex .complex

theorem listRule80_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" listRule80.conditions listRule80.body listRule80.result listRule80.integrals
      listRule80.substs := by
  refine L.subst_derived (derivative% (inner listRule80)) (derivative% (transformed listRule80)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule80] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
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

theorem listRule80_fractional_real : listRule80.HoldsF .real := listRule80_subst Laws.real

theorem listRule80_fractional_complex : listRule80.HoldsF .complex := listRule80_subst Laws.complex

theorem listRule81_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" listRule81.conditions listRule81.body listRule81.result listRule81.integrals
      listRule81.substs := by
  refine L.subst_derived (derivative% (inner listRule81)) (derivative% (transformed listRule81)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule81] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have k1 : s1 * (a + c * t ^ 2) ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * (a + c * t ^ 2) = (s1) * (a + c * t ^ 2) by rational, h0, zero_mul])
  have ns1 : d + e * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  have k3 : a + c * t ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * (a + c * t ^ 2) = (a + c * t ^ 2) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = a + c * t ^ 2 := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : s1 * (a + c * t ^ 2) = s1 * w1 := by rational [hw1]
  have e4n : s1 * (a + c * t ^ 2) ≠ 0 := by rw [e4]; exact (mul_ne_zero k2 k3w)
  have k5 : e ≠ 0 := fun h0 => c1 (by
    rw [show e = (e) * (1) by rational [hw1], h0, zero_mul])
  have e6 : c * (s1 ^ 2 - (e * t)) ^ 2 + a * e ^ 2 + -1 * 2 * c * (s1 ^ 2 - (e * t)) * s1 ^ 2 + c * s1 ^ 4 = e ^ 2
      * w1 := by
    rational [hw1]
  have e6n : c * (s1 ^ 2 - (e * t)) ^ 2 + a * e ^ 2 + -1 * 2 * c * (s1 ^ 2 - (e * t)) * s1 ^ 2 + c * s1 ^ 4 ≠ 0 :=
      by
    rw [e6]; exact (mul_ne_zero (pow_ne_zero 2 k5) k3w)
  substitution_goals [e4, e6] [← hs1]
  all_goals rational [hw1]

theorem listRule81_fractional_real : listRule81.HoldsF .real := listRule81_subst Laws.real

theorem listRule81_fractional_complex : listRule81.HoldsF .complex := listRule81_subst Laws.complex

theorem rule62_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule62.conditions rule62.body rule62.result rule62.integrals
      rule62.substs := by
  refine L.subst_derived (derivative% (inner rule62)) (derivative% (transformed rule62)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule62] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  have c1 := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t + c * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t + c * t ^ 2) 2 = s1 at *
  have k1 : (d + e * t) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (s1) * (d + e * t) by rational, h0, zero_mul])
  have ns1 : a + b * t + c * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  obtain rfl : a = s1 ^ 2 - (b * t + c * t ^ 2) := by rw [hs1]; rational
  have k3 : d + e * t ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (d + e * t) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = d + e * t := ⟨_, rfl⟩
  have k3w : w1 ≠ 0 := hw1 ▸ k3
  have e4 : (d + e * t) * s1 = s1 * w1 := by rational [hw1]
  have e4n : (d + e * t) * s1 ≠ 0 := by rw [e4]; exact (mul_ne_zero k2 k3w)
  have e5 : s1 ≠ 0 := k2
  have k6 : -b ^ 2 - 4 * b * c * t - 4 * c ^ 2 * t ^ 2 + 4 * c * s1 ^ 2 ≠ 0 := fun h0 => c1 (by
    rw [show b ^ 2 + -1 * (4 * (s1 ^ 2 - (b * t + c * t ^ 2)) * c) = (-b ^ 2 - 4 * b * c * t - 4 * c ^ 2 * t ^ 2 +
        4 * c * s1 ^ 2) * (-1) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = -b ^ 2 - 4 * b * c * t - 4 * c ^ 2 * t ^ 2 + 4 * c * s1 ^ 2 := ⟨_, rfl⟩
  have k6w : w2 ≠ 0 := hw2 ▸ k6
  have e7 : 4 * c * d ^ 2 + -1 * 4 * b * d * e + 4 * (s1 ^ 2 - (b * t + c * t ^ 2)) * e ^ 2 + -1 * ((2 * (s1 ^ 2 -
      (b * t + c * t ^ 2)) * e + -1 * b * d + -1 * (2 * c * d + -1 * b * e) * t) * s1⁻¹) ^ 2 = (w1 ^ 2 * w2) / (s1
      ^ 2) := by
    rational [hw1, hw2]
  have e7n : 4 * c * d ^ 2 + -1 * 4 * b * d * e + 4 * (s1 ^ 2 - (b * t + c * t ^ 2)) * e ^ 2 + -1 * ((2 * (s1 ^ 2 -
      (b * t + c * t ^ 2)) * e + -1 * b * d + -1 * (2 * c * d + -1 * b * e) * t) * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e7]; exact (div_ne_zero (mul_ne_zero (pow_ne_zero 2 k3w) k6w) (pow_ne_zero 2 k2))
  substitution_goals [e4, e7] [← hs1]
  all_goals rational [hw1, hw2]

theorem rule62_fractional_real : rule62.HoldsF .real := rule62_subst Laws.real

theorem rule62_fractional_complex : rule62.HoldsF .complex := rule62_subst Laws.complex

theorem rule40_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals
      rule40.substs := by
  refine L.subst_derived (derivative% (inner rule40)) (derivative% (transformed rule40)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule40] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + b * t + c * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + b * t + c * t ^ 2) 2 = s2 at *
  have k1 : s1 * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s1) * (s2) by rational, h0, zero_mul])
  have ns1 : d + e * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s2) * (s1) by rational, h0, zero_mul])
  have ns2 : a + b * t + c * t ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : e ≠ 0 := fun h0 => c2 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (b * d * e - c * d ^ 2) / (e ^ 2) := (eq_div_iff (pow_ne_zero 2 k4)).2 (by linear_combination c1)
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  obtain rfl : b = (s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^ 4)) / (e * s1 ^ 2) := by
    rw [eq_div_iff (mul_ne_zero k4 (pow_ne_zero 2 k2)), hs2]; rational
  have e5 : s1 * s2 ≠ 0 := (mul_ne_zero k2 k3)
  have e6 : s1 ≠ 0 := k2
  have k7 : c ≠ 0 := fun h0 => c3 (by
    rw [show c = (c) * (1) by rational, h0, zero_mul])
  have e8 : 2 * c * (s1 ^ 2 - (e * t)) + -1 * ((s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^ 4)) / (e * s1
      ^ 2)) * e + e ^ 2 * (s2 * s1⁻¹) ^ 2 = c * s1 ^ 2 := by
    rational
  have e8n : 2 * c * (s1 ^ 2 - (e * t)) + -1 * ((s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^ 4)) / (e *
      s1 ^ 2)) * e + e ^ 2 * (s2 * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (mul_ne_zero k7 (pow_ne_zero 2 k2))
  substitution_goals [e8] [← hs1, ← hs2]
  all_goals rational

theorem rule40_fractional_real : rule40.HoldsF .real := rule40_subst Laws.real

theorem rule40_fractional_complex : rule40.HoldsF .complex := rule40_subst Laws.complex

theorem listRule33_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" listRule33.conditions listRule33.body listRule33.result listRule33.integrals
      listRule33.substs := by
  refine L.subst_derived (derivative% (inner listRule33)) (derivative% (transformed listRule33)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule33] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (d + e * t) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (d + e * t) 2 = s1 at *
  have ds2 : I.rootDefined (a + b * t + c * t ^ 2) 2 := by assumption
  have hs2 := L.root_sq _ ds2
  generalize gs2 : I.root (a + b * t + c * t ^ 2) 2 = s2 at *
  have k1 : s1 * s2 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s1) * (s2) by rational, h0, zero_mul])
  have ns1 : d + e * t ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : s2 ≠ 0 := fun h0 => k1 (by
    rw [show s1 * s2 = (s2) * (s1) by rational, h0, zero_mul])
  have ns2 : a + b * t + c * t ^ 2 ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 k3
  have k4 : e ≠ 0 := fun h0 => c2 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : a = (b * d * e - c * d ^ 2) / (e ^ 2) := (eq_div_iff (pow_ne_zero 2 k4)).2 (by linear_combination c1)
  obtain rfl : d = s1 ^ 2 - (e * t) := by rw [hs1]; rational
  obtain rfl : b = (s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^ 4)) / (e * s1 ^ 2) := by
    rw [eq_div_iff (mul_ne_zero k4 (pow_ne_zero 2 k2)), hs2]; rational
  have e5 : s1 * s2 ≠ 0 := (mul_ne_zero k2 k3)
  have e6 : s1 ≠ 0 := k2
  have k7 : c ≠ 0 := fun h0 => c3 (by
    rw [show c = (c) * (1) by rational, h0, zero_mul])
  have e8 : 2 * c * (s1 ^ 2 - (e * t)) + -1 * ((s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^ 4)) / (e * s1
      ^ 2)) * e + e ^ 2 * (s2 * s1⁻¹) ^ 2 = c * s1 ^ 2 := by
    rational
  have e8n : 2 * c * (s1 ^ 2 - (e * t)) + -1 * ((s2 ^ 2 * (e ^ 2) - (2 * c * e * s1 ^ 2 * t - c * s1 ^ 4)) / (e *
      s1 ^ 2)) * e + e ^ 2 * (s2 * s1⁻¹) ^ 2 ≠ 0 := by
    rw [e8]; exact (mul_ne_zero k7 (pow_ne_zero 2 k2))
  substitution_goals [e8] [← hs1, ← hs2]
  all_goals rational

theorem listRule33_fractional_real : listRule33.HoldsF .real := listRule33_subst Laws.real

theorem listRule33_fractional_complex : listRule33.HoldsF .complex := listRule33_subst Laws.complex

theorem rule16_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals
      rule16.substs := by
  refine L.subst_derived (derivative% (inner rule16)) (derivative% (transformed rule16)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule16] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t + c * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t + c * t ^ 2) 2 = s1 at *
  have k1 : (d + e * t) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (s1) * (d + e * t) by rational, h0, zero_mul])
  have ns1 : a + b * t + c * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : e ≠ 0 := fun h0 => c2 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : b = (-2 * c * d) / ((-1) * e) := (eq_div_iff (mul_ne_zero (by norm_num) k3)).2 (by
      linear_combination c1)
  obtain rfl : a = s1 ^ 2 - ((2 * c * d * t + c * e * t ^ 2) / e) := by rw [hs1]; rational
  have k4 : d + e * t ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (d + e * t) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = d + e * t := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  have e5 : (d + e * t) * s1 = s1 * w1 := by rational [hw1]
  have e5n : (d + e * t) * s1 ≠ 0 := by rw [e5]; exact (mul_ne_zero k2 k4w)
  have k6 : c ≠ 0 := fun h0 => c3 (by
    rw [show c = (c) * (1) by rational [hw1], h0, zero_mul])
  have e7 : ((-2 * c * d) / ((-1) * e)) ^ 2 * e + -1 * 4 * (s1 ^ 2 - ((2 * c * d * t + c * e * t ^ 2) / e)) * c * e
      + 4 * c * e * s1 ^ 2 = (4 * (c ^ 2 * w1 ^ 2)) / (e) := by
    rational [hw1]
  have e7n : ((-2 * c * d) / ((-1) * e)) ^ 2 * e + -1 * 4 * (s1 ^ 2 - ((2 * c * d * t + c * e * t ^ 2) / e)) * c *
      e + 4 * c * e * s1 ^ 2 ≠ 0 := by
    rw [e7]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 k6) (pow_ne_zero 2 k4w))) k3)
  substitution_goals [e5, e7] [← hs1]
  all_goals rational [hw1]

theorem rule16_fractional_real : rule16.HoldsF .real := rule16_subst Laws.real

theorem rule16_fractional_complex : rule16.HoldsF .complex := rule16_subst Laws.complex

theorem listRule61_subst [CharZero 𝕜] (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" listRule61.conditions listRule61.body listRule61.result listRule61.integrals
      listRule61.substs := by
  refine L.subst_derived (derivative% (inner listRule61)) (derivative% (transformed listRule61)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [listRule61] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t + c * t ^ 2) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t + c * t ^ 2) 2 = s1 at *
  have k1 : (d + e * t) * s1 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (s1) * (d + e * t) by rational, h0, zero_mul])
  have ns1 : a + b * t + c * t ^ 2 ≠ 0 := by rw [← hs1]; exact pow_ne_zero 2 k2
  have k3 : e ≠ 0 := fun h0 => c2 (by
    rw [show e = (e) * (1) by rational, h0, zero_mul])
  obtain rfl : b = (-2 * c * d) / ((-1) * e) := (eq_div_iff (mul_ne_zero (by norm_num) k3)).2 (by
      linear_combination c1)
  obtain rfl : a = s1 ^ 2 - ((2 * c * d * t + c * e * t ^ 2) / e) := by rw [hs1]; rational
  have k4 : d + e * t ≠ 0 := fun h0 => k1 (by
    rw [show (d + e * t) * s1 = (d + e * t) * (s1) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = d + e * t := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  have e5 : (d + e * t) * s1 = s1 * w1 := by rational [hw1]
  have e5n : (d + e * t) * s1 ≠ 0 := by rw [e5]; exact (mul_ne_zero k2 k4w)
  have k6 : c ≠ 0 := fun h0 => c3 (by
    rw [show c = (c) * (1) by rational [hw1], h0, zero_mul])
  have e7 : ((-2 * c * d) / ((-1) * e)) ^ 2 * e + -1 * 4 * (s1 ^ 2 - ((2 * c * d * t + c * e * t ^ 2) / e)) * c * e
      + 4 * c * e * s1 ^ 2 = (4 * (c ^ 2 * w1 ^ 2)) / (e) := by
    rational [hw1]
  have e7n : ((-2 * c * d) / ((-1) * e)) ^ 2 * e + -1 * 4 * (s1 ^ 2 - ((2 * c * d * t + c * e * t ^ 2) / e)) * c *
      e + 4 * c * e * s1 ^ 2 ≠ 0 := by
    rw [e7]; exact (div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 k6) (pow_ne_zero 2 k4w))) k3)
  substitution_goals [e5, e7] [← hs1]
  all_goals rational [hw1]

theorem listRule61_fractional_real : listRule61.HoldsF .real := listRule61_subst Laws.real

theorem listRule61_fractional_complex : listRule61.HoldsF .complex := listRule61_subst Laws.complex

end OSR.Rubi.S1_2_1_2
