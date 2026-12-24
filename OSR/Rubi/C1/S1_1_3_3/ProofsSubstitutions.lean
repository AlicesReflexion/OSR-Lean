module

public import OSR.Rubi.C1.S1_1_3_3.Stated
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.LinearCombinationNear

/-! # Section 1.1.3.3: substitutions with square roots -/

@[expose] public section

namespace OSR.Rubi.S1_1_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule36_subst [CharZero 𝕜] (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals
      rule36.substs := by
  refine L.subst_derived (derivative% (inner rule36)) (derivative% (transformed rule36)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule36] at hc hF ⊢
  read_derived at hc hF ⊢
  have ns1 : env "a" + env "b" * t ^ 4 ≠ 0 := O.radicand_constant (f := fun v => env "a" + env "b" * v ^ 4)
    (a := env "a") (b := env "b") 3 (hN.mono fun v hv => by
      simp only [rule36] at hv
      read_derived at hv
      tauto) (fun v => by ring) (by tauto)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ns1 ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  split_hypotheses
  have ds1 : I.rootDefined (a + b * t ^ 4) 2 := by assumption
  have hs1 := L.root_sq _ ds1
  generalize gs1 : I.root (a + b * t ^ 4) 2 = s1 at *
  have k1 : c + d * t ^ 4 ≠ 0 := by assumption
  have k2 : s1 ≠ 0 := fun h0 => ns1 (by rw [← hs1, h0]; ring)
  have k3 : c ≠ 0 := fun h0 => c3 (by
    rw [show c = (c) * (1) by rational, h0, zero_mul])
  obtain rfl : b = (-a * d) / (c) := (eq_div_iff k3).2 (by linear_combination c1)
  have k4 : -c + d * t ^ 4 ≠ 0 := fun h0 => ns1 (by
    rw [show a + ((-a * d) / (c)) * t ^ 4 = (-c + d * t ^ 4) * ((-a) / (c)) by rational, h0, zero_mul])
  obtain ⟨w1, hw1⟩ : ∃ w, w = -c + d * t ^ 4 := ⟨_, rfl⟩
  have k4w : w1 ≠ 0 := hw1 ▸ k4
  obtain rfl : a = (s1 ^ 2 * (c)) / ((-1) * w1) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) k4w), hs1]; rational [hw1]
  have k5 : c + d * t ^ 4 ≠ 0 := fun h0 => k1 (by
    rw [show c + d * t ^ 4 = (c + d * t ^ 4) * (1) by rational [hw1], h0, zero_mul])
  obtain ⟨w2, hw2⟩ : ∃ w, w = c + d * t ^ 4 := ⟨_, rfl⟩
  have k5w : w2 ≠ 0 := hw2 ▸ k5
  have e6 : c + d * t ^ 4 = w2 := by rational [hw1, hw2]
  have e6n : c + d * t ^ 4 ≠ 0 := by rw [e6]; exact k5w
  have e7 : s1 ≠ 0 := k2
  have e8 : c ≠ 0 := k3
  have e9 : 1 + -1 * 4 * ((s1 ^ 2 * (c)) / ((-1) * w1)) * ((-((s1 ^ 2 * (c)) / ((-1) * w1)) * d) / (c)) * (t *
      s1⁻¹) ^ 4 = (w2 ^ 2) / (w1 ^ 2) := by
    rational [hw1, hw2]
  have e9n : 1 + -1 * 4 * ((s1 ^ 2 * (c)) / ((-1) * w1)) * ((-((s1 ^ 2 * (c)) / ((-1) * w1)) * d) / (c)) * (t *
      s1⁻¹) ^ 4 ≠ 0 := by
    rw [e9]; exact (div_ne_zero (pow_ne_zero 2 k5w) (pow_ne_zero 2 k4w))
  substitution_goals [e6, e9] [← hs1]
  all_goals rational [hw1, hw2]

theorem rule36_fractional_real : rule36.HoldsF .real := rule36_subst Laws.real .real

theorem rule36_fractional_complex : rule36.HoldsF .complex := rule36_subst Laws.complex .complex

end OSR.Rubi.S1_1_3_3
