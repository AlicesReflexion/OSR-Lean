module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C7.S7_5_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.InverseHyperbolic

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_5_2

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 7.5.2 #26: `exp (arsinh u) = u + √(1 + u²)`, to an integer power. -/
theorem rule28_fractional_real : rule28.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule28.conditions
    rule28.body rule28.result
      rule28.integrals
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arcsinh_eq, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h0, ⟨h1, -⟩⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  subst hk
  have u0 : u ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id h1
  have e : u⁻¹ + √(1 + (u ^ 2)⁻¹) = Real.exp (Real.arsinh u⁻¹) := by
    rw [Real.exp_arsinh, inv_pow]
  simp only [e, Real.rpow_intCast, Toolkit.real_exp_intCast_mul]
  exact ⟨⟨h0, ⟨⟨Or.inl u0, Or.inl (pow_ne_zero 2 u0), by positivity⟩, Or.inl (Real.exp_pos _)⟩⟩,
    fun Φ h => h⟩

/-- 7.5.2 #28: `exp (arsinh u) = u + √(1 + u²)` with `b = a c²`. -/
theorem rule30_fractional_real : rule30.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule30.conditions
    rule30.body rule30.result
      rule30.integrals
  intro env hcs t hF
  simp [rule30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arcsinh_eq, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨h1, -⟩, h3⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hB : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 := h3.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power id h
  have hb : b = a * c ^ 2 := by linarith
  have a0 : a ≠ 0 := by
    rintro rfl
    exact hB.self_of_nhds (by rw [hb]; ring)
  have hq : ∀ x, 0 < 1 + (c ^ 2 * x ^ 2)⁻¹ := fun x => by positivity
  have hcx : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ (0 < c ^ 2 * x ^ 2 ∨
      c ^ 2 * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) :=
    hx.mono fun x h => Or.inl ⟨pow_ne_zero 2 c0, pow_ne_zero 2 h⟩
  refine ⟨⟨⟨⟨hcx, Eventually.of_forall fun x => (hq x).le⟩,
    hx.mono fun x h => Or.inl ⟨pow_ne_zero 2 h, (Real.sqrt_pos.2 (hq x)).ne'⟩⟩, ?_⟩,
    fun Φ i1 i2 => ⟨⟨Or.inl ⟨a0, pow_ne_zero 2 c0⟩, Or.inl c0⟩, ?_⟩⟩
  · filter_upwards [hx, hB] with x h h'
    exact Or.inl ⟨h, h'⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _)).congr_deriv ?_
  have t0 := hx.self_of_nhds
  have B0 := hB.self_of_nhds
  have r0 := (Real.sqrt_pos.2 (hq t)).ne'
  have r2 := Real.sq_sqrt (hq t).le
  have e2 : 1 + (c * t)⁻¹ ^ 2 = 1 + (c ^ 2 * t ^ 2)⁻¹ := by rw [inv_pow, mul_pow]
  rw [Real.exp_arsinh, e2]
  generalize √(1 + (c ^ 2 * t ^ 2)⁻¹) = R at *
  have e3 : a + b * t ^ 2 = a * c ^ 2 * t ^ 2 * R ^ 2 := by
    rw [r2, hb]
    field_simp
    ring
  rw [e3]
  field_simp
  ring

/-- 7.5.2 #30: `exp (arsinh u) = u + √(1 + u²)` with `b = a c²`. -/
theorem rule32_fractional_real : rule32.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule32.conditions
    rule32.body rule32.result
      rule32.integrals
  intro env hcs t hF
  simp [rule32, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arcsinh_eq, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨h0, h1, -⟩, h3⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hB : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 := h3.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power id h
  have hd : ∀ᶠ x in 𝓝 t, d * x ≠ 0 := h0.mono fun x h => K.ne_zero _ _ h
  have d0 := hd.self_of_nhds
  have hb : b = a * c ^ 2 := by linarith
  have a0 : a ≠ 0 := by
    rintro rfl
    exact hB.self_of_nhds (by rw [hb]; ring)
  have hq : ∀ x, 0 < 1 + (c ^ 2 * x ^ 2)⁻¹ := fun x => by positivity
  have hcx : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ (0 < c ^ 2 * x ^ 2 ∨
      c ^ 2 * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) :=
    hx.mono fun x h => Or.inl ⟨pow_ne_zero 2 c0, pow_ne_zero 2 h⟩
  refine ⟨⟨⟨h0.mono fun x h => K.defined_add_neg_two h,
    ⟨hcx, Eventually.of_forall fun x => (hq x).le⟩,
    Eventually.of_forall fun x => Or.inl (Real.sqrt_pos.2 (hq x)).ne'⟩,
    h0.mono fun x h => K.defined_add_neg_one h, h3⟩,
    fun Φ i1 i2 => ⟨⟨Or.inl ⟨a0, pow_ne_zero 2 c0⟩, Or.inl c0⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _)).congr_deriv ?_
  have t0 := hx.self_of_nhds
  have B0 := hB.self_of_nhds
  have p1 := K.pow_add_neg_one m d0
  have p2 := K.pow_add_neg_two m d0
  simp only [Toolkit.real_pow_eq] at p1 p2
  rw [p1, p2]
  have dd : d ≠ 0 := left_ne_zero_of_mul d0
  have r0 := (Real.sqrt_pos.2 (hq t)).ne'
  have r2 := Real.sq_sqrt (hq t).le
  have e2 : 1 + (c * t)⁻¹ ^ 2 = 1 + (c ^ 2 * t ^ 2)⁻¹ := by rw [inv_pow, mul_pow]
  rw [Real.exp_arsinh, e2]
  generalize √(1 + (c ^ 2 * t ^ 2)⁻¹) = R at *
  generalize (d * t) ^ m = W at *
  have e3 : a + b * t ^ 2 = a * c ^ 2 * t ^ 2 * R ^ 2 := by
    rw [r2, hb]
    field_simp
    ring
  rw [e3]
  field_simp
  ring

/-- 7.5.2 #27: `exp (arcosh u) = u + √(u² - 1)` with `b = -a c²`. -/
theorem rule29_fractional_real : rule29.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule29.conditions
    rule29.body rule29.result
      rule29.integrals
  intro env hcs t hF
  simp [rule29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arccosh_eq, Toolkit.real_arccosh_defined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hB : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 := h3.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power id h
  have hb : b = -(a * c ^ 2) := by linarith
  have a0 : a ≠ 0 := by
    rintro rfl
    exact hB.self_of_nhds (by rw [hb]; ring)
  have hc : ∀ᶠ x in 𝓝 t, 0 < c * x ∧ 0 < 1 + -(c * x) := by
    filter_upwards [h2, hB] with x h h'
    have i := inv_pos.1 (lt_of_lt_of_le one_pos h)
    refine ⟨i, ?_⟩
    have j := (one_le_inv₀ i).1 h
    rcases lt_or_eq_of_le j with j | j
    · linarith
    · exact absurd (show a + b * x ^ 2 = 0 by
        rw [hb]
        linear_combination (-(a * (c * x)) - a) * j) h'
  have hp : ∀ᶠ x in 𝓝 t, 0 < 1 + c * x := hc.mono fun x h => by linarith [h.1]
  refine ⟨⟨⟨⟨hp.mono fun x h => Or.inl h.ne', hp.mono fun x h => (inv_pos.2 h).le⟩,
    hc.mono fun x h => h.2.le, ?_⟩, ?_⟩, fun Φ i1 i2 => ⟨⟨Or.inl ⟨a0, c0⟩, Or.inl c0⟩, ?_⟩⟩
  · filter_upwards [hx, hc] with x h h'
    exact Or.inl ⟨h, (Real.sqrt_pos.2 h'.2).ne'⟩
  · filter_upwards [hx, hB] with x h h'
    exact Or.inl ⟨h, h'⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _)).congr_deriv ?_
  have t0 := hx.self_of_nhds
  have B0 := hB.self_of_nhds
  obtain ⟨w0, w1⟩ := hc.self_of_nhds
  have w2 := hp.self_of_nhds
  have e2 : (c * t)⁻¹ ^ 2 - 1 = ((c * t)⁻¹) ^ 2 * ((1 + c * t) * (1 + -(c * t))) := by
    field_simp
    ring
  rw [Real.exp_arcosh h2.self_of_nhds, e2, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_mul w2.le, Real.sqrt_inv]
  have r0 := (Real.sqrt_pos.2 w1).ne'
  have r1 := (Real.sqrt_pos.2 w2).ne'
  have r2 := Real.sq_sqrt w1.le
  have r3 := Real.sq_sqrt w2.le
  generalize √(1 + -(c * t)) = R at *
  generalize √(1 + c * t) = Q at *
  have e3 : a + b * t ^ 2 = a * (R ^ 2 * Q ^ 2) := by
    rw [r2, r3, hb]
    ring
  rw [e3]
  field_simp
  ring

/-- 7.5.2 #29: `exp (arcosh u) = u + √(u² - 1)` with `b = -a c²`. -/
theorem rule31_fractional_real : rule31.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule31.conditions
    rule31.body rule31.result
      rule31.integrals
  intro env hcs t hF
  simp [rule31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arccosh_eq, Toolkit.real_arccosh_defined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨h0, h1, h2⟩, h3⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hB : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 := h3.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power id h
  have hd : ∀ᶠ x in 𝓝 t, d * x ≠ 0 := h0.mono fun x h => K.ne_zero _ _ h
  have d0 := hd.self_of_nhds
  have hb : b = -(a * c ^ 2) := by linarith
  have a0 : a ≠ 0 := by
    rintro rfl
    exact hB.self_of_nhds (by rw [hb]; ring)
  have hc : ∀ᶠ x in 𝓝 t, 0 < c * x ∧ 0 < 1 + -(c * x) := by
    filter_upwards [h2, hB] with x h h'
    have i := inv_pos.1 (lt_of_lt_of_le one_pos h)
    refine ⟨i, ?_⟩
    have j := (one_le_inv₀ i).1 h
    rcases lt_or_eq_of_le j with j | j
    · linarith
    · exact absurd (show a + b * x ^ 2 = 0 by
        rw [hb]
        linear_combination (-(a * (c * x)) - a) * j) h'
  have hp : ∀ᶠ x in 𝓝 t, 0 < 1 + c * x := hc.mono fun x h => by linarith [h.1]
  refine ⟨⟨⟨⟨h0.mono fun x h => K.defined_add_neg_one h, hp.mono fun x h => Or.inl h.ne',
    hp.mono fun x h => (inv_pos.2 h).le⟩, hc.mono fun x h => h.2.le,
    hc.mono fun x h => Or.inl (Real.sqrt_pos.2 h.2).ne'⟩,
    h0.mono fun x h => K.defined_add_neg_one h, h3⟩,
    fun Φ i1 i2 => ⟨⟨Or.inl ⟨a0, c0⟩, Or.inl c0⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _)).congr_deriv ?_
  have t0 := hx.self_of_nhds
  have B0 := hB.self_of_nhds
  have p1 := K.pow_add_neg_one m d0
  simp only [Toolkit.real_pow_eq] at p1
  rw [p1]
  have dd : d ≠ 0 := left_ne_zero_of_mul d0
  obtain ⟨w0, w1⟩ := hc.self_of_nhds
  have w2 := hp.self_of_nhds
  have e2 : (c * t)⁻¹ ^ 2 - 1 = ((c * t)⁻¹) ^ 2 * ((1 + c * t) * (1 + -(c * t))) := by
    field_simp
    ring
  rw [Real.exp_arcosh h2.self_of_nhds, e2, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_mul w2.le, Real.sqrt_inv]
  have r0 := (Real.sqrt_pos.2 w1).ne'
  have r1 := (Real.sqrt_pos.2 w2).ne'
  have r2 := Real.sq_sqrt w1.le
  have r3 := Real.sq_sqrt w2.le
  generalize √(1 + -(c * t)) = R at *
  generalize √(1 + c * t) = Q at *
  generalize (d * t) ^ m = W at *
  have e3 : a + b * t ^ 2 = a * (R ^ 2 * Q ^ 2) := by
    rw [r2, r3, hb]
    ring
  rw [e3]
  field_simp
  ring

end

end OSR.Rubi.S7_5_2
