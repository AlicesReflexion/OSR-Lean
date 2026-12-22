module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C7.S7_5_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.General
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_5_2

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 7.5.2 #15: the argument `(c / (a + b x^n))⁻¹` is `a/c + b x^n / c`. -/
theorem rule17_fractional_real : rule17.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule17.conditions
    rule17.body rule17.result
      rule17.integrals
  intro env hcs t hF
  simp [rule17, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arccosh_eq, Toolkit.real_arccosh_defined_iff] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c * (a + b * x ^ n)⁻¹ ≠ 0 :=
    h3.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hb.self_of_nhds
  have e : ∀ x : ℝ, a * c⁻¹ + b * x ^ n * c⁻¹ = (c * (a + b * x ^ n)⁻¹)⁻¹ := by
    intro x
    rw [mul_inv, inv_inv]
    ring
  simp only [e]
  exact ⟨⟨⟨⟨Or.inl c0, h1, Or.inl c0⟩, h4⟩, h5⟩, fun Φ h => h⟩

/-- 7.5.2 #16: the argument `(c / (a + b x^n))⁻¹` is `a/c + b x^n / c`. -/
theorem rule18_fractional_real : rule18.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule18.conditions
    rule18.body rule18.result
      rule18.integrals
  intro env hcs t hF
  simp [rule18, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arcsinh_eq] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c * (a + b * x ^ n)⁻¹ ≠ 0 :=
    h3.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hb.self_of_nhds
  have e : ∀ x : ℝ, a * c⁻¹ + b * x ^ n * c⁻¹ = (c * (a + b * x ^ n)⁻¹)⁻¹ := by
    intro x
    rw [mul_inv, inv_inv]
    ring
  simp only [e]
  exact ⟨⟨⟨⟨Or.inl c0, h1, Or.inl c0⟩, h4⟩, h5⟩, fun Φ h => h⟩

/-- 7.5.2 #19: `exp (arsinh u) = u + √(1 + u²)`. -/
theorem rule21_fractional_real : rule21.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule21.conditions
    rule21.body rule21.result
      rule21.integrals
  intro env hcs t hF
  simp [rule21, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arcsinh_eq, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨h1, h2⟩, -⟩ := hF
  have a0 : a ≠ 0 := left_ne_zero_of_mul
    (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  have hb : ∀ᶠ x in 𝓝 t, x ^ p ≠ 0 :=
    h2.mono fun x h => right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h)
  have hm : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined x (2 * p) ∧ x ^ (2 * p) = (x ^ p) ^ 2 := by
    filter_upwards [h1] with x h
    have h' := PowerAlg.real.mul_int x p 2 h
    rw [mul_comm 2 p]
    exact ⟨by simpa using h'.1, by simpa [Toolkit.real_pow_eq] using h'.2⟩
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + (a ^ 2 * x ^ (2 * p))⁻¹ := by
    filter_upwards [hm] with x h
    rw [h.2]
    positivity
  have hn : ∀ᶠ x in 𝓝 t, ¬a ^ 2 = 0 ∧ ¬x ^ (2 * p) = 0 ∨ (0 < a ^ 2 * x ^ (2 * p) ∨
      a ^ 2 * x ^ (2 * p) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) := by
    filter_upwards [hm, hb] with x h h'
    refine Or.inl ⟨pow_ne_zero 2 a0, ?_⟩
    rw [h.2]
    exact pow_ne_zero 2 h'
  refine ⟨⟨⟨h1, hb.mono fun x h => Or.inl h⟩, ⟨hm.mono fun x h => h.1, hn⟩,
    hq.mono fun x h => h.le⟩, fun Φ i1 i2 => ⟨Or.inl a0, ?_⟩⟩
  refine ((i1.const_mul a⁻¹).fun_add i2).congr_deriv ?_
  have b0 := hb.self_of_nhds
  have e2 : 1 + (a ^ 2 * t ^ (2 * p))⁻¹ = 1 + (a * t ^ p)⁻¹ ^ 2 := by
    rw [hm.self_of_nhds.2, inv_pow, mul_pow]
  rw [Real.exp_arsinh, e2, mul_inv]

/-- 7.5.2 #24: `exp (arsinh u) = u + √(1 + u²)`. -/
theorem rule26_fractional_real : rule26.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule26.conditions
    rule26.body rule26.result
      rule26.integrals
  intro env hcs t hF
  simp [rule26, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arcsinh_eq, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h0, ⟨h1, h2⟩, -⟩ := hF
  have a0 : a ≠ 0 := left_ne_zero_of_mul
    (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  have hb : ∀ᶠ x in 𝓝 t, x ^ p ≠ 0 :=
    h2.mono fun x h => right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h)
  have hm : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined x (2 * p) ∧ x ^ (2 * p) = (x ^ p) ^ 2 := by
    filter_upwards [h1] with x h
    have h' := PowerAlg.real.mul_int x p 2 h
    rw [mul_comm 2 p]
    exact ⟨by simpa using h'.1, by simpa [Toolkit.real_pow_eq] using h'.2⟩
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + (a ^ 2 * x ^ (2 * p))⁻¹ := by
    filter_upwards [hm] with x h
    rw [h.2]
    positivity
  have hn : ∀ᶠ x in 𝓝 t, ¬a ^ 2 = 0 ∧ ¬x ^ (2 * p) = 0 ∨ (0 < a ^ 2 * x ^ (2 * p) ∨
      a ^ 2 * x ^ (2 * p) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) := by
    filter_upwards [hm, hb] with x h h'
    refine Or.inl ⟨pow_ne_zero 2 a0, ?_⟩
    rw [h.2]
    exact pow_ne_zero 2 h'
  have hs : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined x (m + -p) ∧
      x ^ (m + -p) = x ^ m * (x ^ p)⁻¹ := by
    filter_upwards [h0, h1] with x h h'
    have i := PowerAlg.real.mul_int x p (-1) h'
    have j := PowerAlg.real.add x m (p * ((-1 : ℤ) : ℝ)) h i.1
    have ep : p * ((-1 : ℤ) : ℝ) = -p := by
      push_cast
      ring
    rw [ep] at i j
    refine ⟨j.1, ?_⟩
    have j2 := j.2
    rw [i.2] at j2
    simpa [Toolkit.real_pow_eq] using j2
  refine ⟨⟨hs.mono fun x h => h.1, h0, ⟨hm.mono fun x h => h.1, hn⟩,
    hq.mono fun x h => h.le⟩, fun Φ i1 i2 => ⟨Or.inl a0, ?_⟩⟩
  refine ((i1.const_mul a⁻¹).fun_add i2).congr_deriv ?_
  have b0 := hb.self_of_nhds
  have e2 : 1 + (a ^ 2 * t ^ (2 * p))⁻¹ = 1 + (a * t ^ p)⁻¹ ^ 2 := by
    rw [hm.self_of_nhds.2, inv_pow, mul_pow]
  rw [Real.exp_arsinh, e2, hs.self_of_nhds.2, mul_inv]
  ring

/-- 7.5.2 #20: `exp (arcosh u) = u + √(u² - 1)`, to an integer power. -/
theorem rule22_fractional_real : rule22.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule22.conditions
    rule22.body rule22.result
      rule22.integrals
  intro env hcs t hF
  simp [rule22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arccosh_eq, Toolkit.real_arccosh_defined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  subst hk
  have u0 : u ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id h1
  have u1 : 0 < u := inv_pos.1 (lt_of_lt_of_le one_pos h2)
  have u2 : 0 ≤ 1 + -u := by
    have := (one_le_inv₀ u1).1 h2
    linarith
  have u3 : 0 < 1 + u := by linarith
  have e : u⁻¹ + √((1 + -u) * (1 + u)⁻¹) + u⁻¹ * √((1 + -u) * (1 + u)⁻¹) = Real.exp
    (Real.arcosh u⁻¹) := by
    have e1 : u⁻¹ ^ 2 - 1 = ((1 + u) * u⁻¹) ^ 2 * ((1 + -u) * (1 + u)⁻¹) := by
      field_simp
      ring
    have e2 : √(((1 + u) * u⁻¹) ^ 2 * ((1 + -u) * (1 + u)⁻¹)) =
        (1 + u) * u⁻¹ * √((1 + -u) * (1 + u)⁻¹) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [Real.exp_arcosh h2, e1, e2]
    generalize √((1 + -u) * (1 + u)⁻¹) = R
    field_simp
    ring
  simp only [e, Real.rpow_intCast, Toolkit.real_exp_intCast_mul]
  exact ⟨⟨⟨Or.inl u0, Or.inl u3.ne', by positivity⟩, Or.inl (Real.exp_pos _)⟩, fun Φ h => h⟩

/-- 7.5.2 #21: `exp (arsinh u) = u + √(1 + u²)`, to an integer power. -/
theorem rule23_fractional_real : rule23.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule23.conditions
    rule23.body rule23.result
      rule23.integrals
  intro env hcs t hF
  simp [rule23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arcsinh_eq, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, -⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  subst hk
  have u0 : u ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id h1
  have e : u⁻¹ + √(1 + (u ^ 2)⁻¹) = Real.exp (Real.arsinh u⁻¹) := by
    rw [Real.exp_arsinh, inv_pow]
  simp only [e, Real.rpow_intCast, Toolkit.real_exp_intCast_mul]
  exact ⟨⟨⟨Or.inl u0, Or.inl (pow_ne_zero 2 u0), by positivity⟩, Or.inl (Real.exp_pos _)⟩, fun Φ h
    => h⟩

/-- 7.5.2 #25: `exp (arcosh u) = u + √(u² - 1)`, to an integer power. -/
theorem rule27_fractional_real : rule27.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule27.conditions
    rule27.body rule27.result
      rule27.integrals
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arccosh_eq, Toolkit.real_arccosh_defined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h0, ⟨h1, h2⟩⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  subst hk
  have u0 : u ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id h1
  have u1 : 0 < u := inv_pos.1 (lt_of_lt_of_le one_pos h2)
  have u2 : 0 ≤ 1 + -u := by
    have := (one_le_inv₀ u1).1 h2
    linarith
  have u3 : 0 < 1 + u := by linarith
  have e : u⁻¹ + √((1 + -u) * (1 + u)⁻¹) + u⁻¹ * √((1 + -u) * (1 + u)⁻¹) = Real.exp
    (Real.arcosh u⁻¹) := by
    have e1 : u⁻¹ ^ 2 - 1 = ((1 + u) * u⁻¹) ^ 2 * ((1 + -u) * (1 + u)⁻¹) := by
      field_simp
      ring
    have e2 : √(((1 + u) * u⁻¹) ^ 2 * ((1 + -u) * (1 + u)⁻¹)) =
        (1 + u) * u⁻¹ * √((1 + -u) * (1 + u)⁻¹) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [Real.exp_arcosh h2, e1, e2]
    generalize √((1 + -u) * (1 + u)⁻¹) = R
    field_simp
    ring
  simp only [e, Real.rpow_intCast, Toolkit.real_exp_intCast_mul]
  exact ⟨⟨h0, ⟨⟨Or.inl u0, Or.inl u3.ne', by positivity⟩, Or.inl (Real.exp_pos _)⟩⟩, fun Φ h => h⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.5.2 #5: rewriting as the same integral. -/
theorem rubi752r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions
      rule5.body rule5.result
      rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule5_fractional_real : rule5.HoldsF .real :=
  rubi752r5_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  rubi752r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.5.2 #6: rewriting as the same integral. -/
theorem rubi752r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions
      rule6.body rule6.result
      rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule6_fractional_real : rule6.HoldsF .real :=
  rubi752r6_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule6_fractional_complex : rule6.HoldsF .complex :=
  rubi752r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.5.2 #13: rewriting as the same integral. -/
theorem rubi752r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body rule15.result
      rule15.integrals := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rubi752r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rubi752r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.5.2 #14: rewriting as the same integral. -/
theorem rubi752r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule16.conditions
      rule16.body rule16.result
      rule16.integrals := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule16_fractional_real : rule16.HoldsF .real :=
  rubi752r14_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  rubi752r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule3_fractional_real : CRule.HoldsF rule3 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

theorem rule3_fractional_complex : CRule.HoldsF rule3 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

theorem rule4_fractional_real : CRule.HoldsF rule4 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

theorem rule4_fractional_complex : CRule.HoldsF rule4 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "c" "d" rfl rfl (List.mem_of_getElem? (i := 4) rfl)

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule7_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule7.x rule7.conditions rule7.body rule7.result
      rule7.integrals rule7.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.linear_div K hb (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    rfl hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .linear_self (.int _) (by decide))))) (.var rfl) (by decide))

theorem rule7_fractional_real : CRule.HoldsF rule7 .real :=
  rule7_substF PowerCalc.real PowerAlg.real

theorem rule7_fractional_complex : CRule.HoldsF rule7 .complex :=
  rule7_substF PowerCalc.complex PowerAlg.complex

theorem rule8_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule8.x rule8.conditions rule8.body rule8.result
      rule8.integrals rule8.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.linear_div K hb (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    rfl hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .linear_self (.int _) (by decide))))) (.var rfl) (by decide))

theorem rule8_fractional_real : CRule.HoldsF rule8 .real :=
  rule8_substF PowerCalc.real PowerAlg.real

theorem rule8_fractional_complex : CRule.HoldsF rule8 .complex :=
  rule8_substF PowerCalc.complex PowerAlg.complex

theorem rule13_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule13.x rule13.conditions rule13.body rule13.result
      rule13.integrals rule13.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 6) rfl)))
    fun env hc hb v => .app2 _ (.pow (.linear K hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .linear_self (.int _) (by decide))))) (.var rfl) (by
    decide))

theorem rule13_fractional_real : CRule.HoldsF rule13 .real :=
  rule13_substF PowerCalc.real PowerAlg.real

theorem rule13_fractional_complex : CRule.HoldsF rule13 .complex :=
  rule13_substF PowerCalc.complex PowerAlg.complex

theorem rule14_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule14.x rule14.conditions rule14.body rule14.result
      rule14.integrals rule14.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 6) rfl)))
    fun env hc hb v => .app2 _ (.pow (.linear K hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .linear_self (.int _) (by decide))))) (.var rfl) (by
    decide))

theorem rule14_fractional_real : CRule.HoldsF rule14 .real :=
  rule14_substF PowerCalc.real PowerAlg.real

theorem rule14_fractional_complex : CRule.HoldsF rule14 .complex :=
  rule14_substF PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.reduction (derivative% rule2) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hr1 : (1 + 1 * ((c + d * x) ^ 2)⁻¹ : 𝕜) = 1 + (c + d * x)⁻¹ ^ 2 := by
    simp only [inv_pow]
    ring
  simp only [hr1]
  have hn1 : (c + d * x) ^ 2 + 1 ≠ 0 := inv_sq_add_ne (fun h => H3 (by linear_combination h))
      (ic.arcsinh_root _ H4).2 (by ring)
  have hn2 : c ^ 2 + 2 * c * d * x + d ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c ^ 2 + 2 * c * d * x + d ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : 1 + (c + d * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + (c + d * x)⁻¹ ^ 2 = ((c ^ 2 + 2 * c * d * x + d ^ 2 * x ^ 2 + 1)) / ((c + d
        * x) ^ 2) by (field_simp; ring)]
    exact div_ne_zero (hn3) (pow_ne_zero _ H3)
  have hn5 : (c + d * x) * I.root (1 + (c + d * x)⁻¹ ^ 2) 2 ≠ 0 := by
    rw [show (c + d * x) * I.root (1 + (c + d * x)⁻¹ ^ 2) 2 = I.root (1 + (c + d * x)⁻¹ ^ 2) 2
        * (c + d * x) by ring]
    exact mul_ne_zero ((L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
        (ic.arcsinh_root _ H4).1) hn4)) (H3)
  refine ⟨⟨⟨pow_ne_zero 2 H3, (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
      (ic.arcsinh_root _ H4).1)⟩, hn5⟩, ⟨⟨⟨H3, H4⟩, H2⟩, fun _ => FnDeriv.arcsinh ic H4 rfl⟩, ?_⟩
  have hx1 : I.root (1 + (c + d
      * x)⁻¹ ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H4).1) hn4)
  generalize I.fn .arcsinh (c + d * x)⁻¹ = X1 at *
  generalize I.root (1 + (c + d * x)⁻¹ ^ 2) 2 = X2 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_reduction Laws.real .real

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_reduction Laws.complex .complex

end

end OSR.Rubi.S7_5_2
