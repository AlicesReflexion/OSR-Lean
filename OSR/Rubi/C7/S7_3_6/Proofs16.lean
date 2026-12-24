module

public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Toolkit.ScaledConjugatePowers
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: a power of a constant taken out of the integral

The function `u` in the integrands can be any function of `x`. -/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule10_exponent_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule10_exponent.conditions rule10_exponent.body rule10_exponent.result rule10_exponent.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule10_exponent] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, t0, hU⟩, hs⟩ := ht
  obtain ⟨⟨k, hk⟩, hp, hc0, a0⟩ := hc
  obtain ⟨d1, d2, d3⟩ := L.split_constant J (V := 1 + env "d" * (env "c" * t)⁻¹) hp hc0 (by field_simp) hU
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have w0 := mul_ne_zero a0 t0
  have n1 := L.pow.ne_zero _ _ (C.left 1)
  have n2 := L.pow.ne_zero _ _ (C.right 1)
  have e1 : 1 + (env "a" * t)⁻¹ ≠ 0 := by
    rw [show 1 + (env "a" * t)⁻¹ = (1 + env "a" * t) * (env "a" * t)⁻¹ by
      generalize env "a" * t = w at w0 ⊢
      field_simp
      ring]
    exact mul_ne_zero n1 (inv_ne_zero w0)
  have e2 : 1 + -(env "a" * t)⁻¹ ≠ 0 := by
    rw [show 1 + -(env "a" * t)⁻¹ = -1 * (1 + -(env "a" * t)) * (env "a" * t)⁻¹ by
      generalize env "a" * t = w at w0 ⊢
      field_simp
      ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) n2) (inv_ne_zero w0)
  have e3 := reciprocal_ratio w0 k
  have dk : P.powDefined (-1) k := L.pow.int_defined _ _ (by norm_num)
  have eB : 1 + -1 * 1 * (env "a" * t)⁻¹ = 1 + -(env "a" * t)⁻¹ := by ring
  have q1 : P.powDefined (1 + (env "a" * t)⁻¹) k := L.pow.int_defined _ _ e1
  have q2 : P.powDefined (1 + -(env "a" * t)⁻¹) k := L.pow.int_defined _ _ e2
  have q3 := L.pow_ne q2
  have q4 := zpow_ne_zero k e2
  simp only [hk, X, eB, one_mul, L.pow.pow_int] at *
  refine ⟨fun _ => 0, fun _ => (-1) ^ k * P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, *]
  · simp [-mul_inv_rev, -inv_pow, *]
  · rw [d3, ← e3]
    ring

theorem rule10_exponent_v2fractional_real : CRule.HoldsFX rule10_exponent.heads rule10_exponent .real :=
  ⟨by simp [Supported, rule10_exponent.heads], fun E _ => rule10_exponent_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule10_exponent_v2fractional_complex : CRule.HoldsFX rule10_exponent.heads rule10_exponent .complex :=
  ⟨by simp [Supported, rule10_exponent.heads], fun E _ => rule10_exponent_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

theorem rule37_holdsF (F : FunLaws I P) (J : PowerIdentities I P)
    (H : ∀ {z p : 𝕜}, P.powDefined (1 + -z ^ 2) p → P.powDefined (1 + z) p ∧ P.powDefined (1 - z) p) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule37] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, x0, hU⟩, hs⟩ := ht
  obtain ⟨hd, hp, hc0⟩ := hc
  have t0 : t ≠ 0 := fun h => x0 (by rw [h]; ring)
  have a0 : env "a" ≠ 0 := fun h => hc0 (by rw [h] at hd; linear_combination hd)
  have eU : env "c" + env "d" * (t ^ 2)⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹ ^ 2) := by
    field_simp
    linear_combination hd
  obtain ⟨d1, d2, d3⟩ := L.split_constant J hp hc0 eU hU
  obtain ⟨f1, f2⟩ := H d2
  obtain ⟨f3, f4⟩ := J.conj 1 _ _ J.one f1 f2
  rw [show (1 + (env "a" * t)⁻¹) * (1 - (env "a" * t)⁻¹) = 1 + -(env "a" * t)⁻¹ ^ 2 by ring] at f4
  have eB : 1 + -1 * 1 * (env "a" * t)⁻¹ = 1 - (env "a" * t)⁻¹ := by ring
  simp only [eB, one_mul]
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, *]
  · simp [-mul_inv_rev, -inv_pow, *]
  · rw [d3, f4]
    ring

theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads], fun E _ => rule37_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E) split_square_real⟩

theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads], fun E _ => rule37_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E) split_square_complex⟩

theorem rule75_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule75.conditions rule75.body rule75.result rule75.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule75] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, k, hk⟩ := hc
  have a0 := left_ne_zero_of_mul w0
  have t0 := right_ne_zero_of_mul w0
  have eU : env "c" + env "d" * t ^ 2 = env "d" * (t ^ 2 * (1 + -1 * 1 * (env "a" ^ 2 * t ^ 2)⁻¹)) := by
    field_simp
    linear_combination hd
  have u0 := L.pow.ne_zero _ _ hU
  rw [eU] at u0
  have d0 := left_ne_zero_of_mul u0
  have v0 := right_ne_zero_of_mul (right_ne_zero_of_mul u0)
  have q1 := L.pow.int_defined _ k d0
  have q2 := L.pow.int_defined _ k v0
  have q3 := L.pow.int_defined _ (2 * k) t0
  have e2 := L.pow.pow_int t (2 * k)
  push_cast at q3 e2
  have q4 : P.powDefined (1 + -(env "a" ^ 2 * t ^ 2)⁻¹) k := by simpa only [mul_one, neg_one_mul] using q2
  simp only [hk, eU, e2, L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => env "d" ^ k, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, *]
  · simp [-mul_inv_rev, -inv_pow, *]
  · rw [mul_zpow, mul_zpow, zpow_mul]
    norm_cast
    ring

theorem rule75_v2fractional_real : CRule.HoldsFX rule75.heads rule75 .real :=
  ⟨by simp [Supported, rule75.heads], fun E _ => rule75_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule75_v2fractional_complex : CRule.HoldsFX rule75.heads rule75 .complex :=
  ⟨by simp [Supported, rule75.heads], fun E _ => rule75_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

theorem rule77_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivRecHoldsF I P "x" rule77.conditions rule77.body rule77.result rule77.integrals := by
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule77] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hp, ⟨j, hj⟩, k, hk⟩ := hc
  have a0 := left_ne_zero_of_mul w0
  have t0 := right_ne_zero_of_mul w0
  have eU : env "c" + env "d" * (t ^ 2)⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹ ^ 2) := by
    field_simp
    linear_combination hd
  have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul (eU ▸ L.pow.ne_zero _ _ hU)
  obtain ⟨d1, d2, d3⟩ := L.split_constant J hp hc0 eU hU
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have hl : env "p" + -1 * env "n" * 2⁻¹ = ((j - k : ℤ) : 𝕜) := by push_cast; rw [← hj, ← hk]; ring
  have e1 := C.both L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "p" + -1 * env "n" * 2⁻¹)
    (by ring) (by ring)
  have eA : 1 + (env "a" * t)⁻¹ = (1 + env "a" * t) * (env "a" * t)⁻¹ := by
    generalize env "a" * t = w at w0 ⊢
    field_simp
    ring
  have eB : 1 + -(env "a" * t)⁻¹ = (-1 + env "a" * t) * (env "a" * t)⁻¹ := by
    generalize env "a" * t = w at w0 ⊢
    field_simp
    ring
  have n1 := left_ne_zero_of_mul (eA ▸ L.pow.ne_zero _ _ (C.left 1))
  have n2 := left_ne_zero_of_mul (eB ▸ L.pow.ne_zero _ _ (C.right 1))
  have q1 := L.pow.int_defined _ j a0
  have q2 := L.pow.int_defined _ j t0
  have q3 := L.pow.int_defined _ k n1
  have q4 := L.pow.int_defined _ (j - k) n2
  have z1 := zpow_ne_zero j a0
  have z2 := zpow_ne_zero j t0
  rw [hk, hl, L.pow.pow_int, L.pow.pow_int, eA, eB, mul_zpow, mul_zpow, ← eA, ← eB] at e1
  have e4 : ((env "a" * t)⁻¹) ^ k * ((env "a" * t)⁻¹) ^ (j - k) = (env "a" ^ j)⁻¹ * (t ^ j)⁻¹ := by
    rw [← zpow_add₀ (inv_ne_zero w0), add_sub_cancel, inv_zpow, mul_zpow, mul_inv]
  have q5 : P.powDefined (-1 + env "a" * t) (j - k) := by exact_mod_cast q4
  simp only [hj, hk, hl, X, d3, L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p") * (env "a" ^ j)⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, *]
  · simp [-mul_inv_rev, -inv_pow, *]
  · linear_combination -P.pow (env "c") (env "p") * I.ext.fn "u" [t] * e1 - P.pow (env "c") (env "p") * I.ext.fn "u" [t] * (1 + env "a" * t) ^ k * (-1 + env "a" * t) ^ (j - k) * e4

theorem rule77_v2fractional_real : CRule.HoldsFX rule77.heads rule77 .real :=
  ⟨by simp [Supported, rule77.heads], fun E _ => rule77_holdsF (FunLaws.realWith E) (PowerIdentities.realWith E)⟩

theorem rule77_v2fractional_complex : CRule.HoldsFX rule77.heads rule77 .complex :=
  ⟨by simp [Supported, rule77.heads], fun E _ => rule77_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)⟩

end OSR.Rubi.S7_3_6
