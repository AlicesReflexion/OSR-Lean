module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section5_5_1
public import OSR.Rubi.Stated.Section5_5_2
public import OSR.Rubi.Stated.Section7_3_2
public import OSR.Rubi.Stated.Section7_3_5
public import OSR.Rubi.Stated.Section7_5_2

@[expose] public section

/-! # RUBI chapters 5 and 7: inverse functions of `1 / u`, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. They use the
values of `exp (arsinh u)`, `exp (arcosh u)` and `artanh u`, or integration by parts. -/

namespace OSR.Rubi.Section5_7StatedInverse

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl
private theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl
private theorem exp_r (u : ℝ) : Interp.real.exp u = Real.exp u := rfl
private theorem at_r (u : ℝ) : Interp.real.fn .arcsinh u = Real.arsinh u := rfl
private theorem atd_r (u : ℝ) : Interp.real.fn .arccosh u = Real.arcosh u := rfl
private theorem lt_r (u : ℝ) : Interp.real.fnDefined .arccosh u ↔ 1 ≤ u := Iff.rfl
private theorem root_r (u : ℝ) : Interp.real.root u 2 = Real.sqrt u := rfl
private theorem rootDef_r (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue?_eq]

/-- A nonzero base of the power `-1`. -/
private theorem ne_of {u : ℝ} {q : Prop} (hq : q → u ≠ 0)
    (h : q ∨ (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) : u ≠ 0 :=
  h.elim hq fun h => h.elim (fun h => h.ne') fun h => h.1

private theorem exp_int_mul (k : ℤ) (u : ℝ) : Real.exp (k * u) = Real.exp u ^ k := by
  rw [mul_comm, Real.exp_mul, Real.rpow_intCast]

/-- 7.5.2 #15: the argument `(c / (a + b x^n))⁻¹` is `a/c + b x^n / c`. -/
theorem rubi752r15_holdsF_real : Rubi.Section7_5_2.rubi752r15.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_5_2.rubi752r15.conditions
    Rubi.Section7_5_2.rubi752r15.body Rubi.Section7_5_2.rubi752r15.result
      Rubi.Section7_5_2.rubi752r15.integrals
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r15, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c * (a + b * x ^ n)⁻¹ ≠ 0 :=
    h3.mono fun x h => ne_of (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hb.self_of_nhds
  have e : ∀ x : ℝ, a * c⁻¹ + b * x ^ n * c⁻¹ = (c * (a + b * x ^ n)⁻¹)⁻¹ := by
    intro x
    rw [mul_inv, inv_inv]
    ring
  simp only [e]
  exact ⟨⟨⟨⟨Or.inl c0, h1, Or.inl c0⟩, h4⟩, h5⟩, fun Φ h => h⟩

/-- 7.5.2 #16: the argument `(c / (a + b x^n))⁻¹` is `a/c + b x^n / c`. -/
theorem rubi752r16_holdsF_real : Rubi.Section7_5_2.rubi752r16.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_5_2.rubi752r16.conditions
    Rubi.Section7_5_2.rubi752r16.body Rubi.Section7_5_2.rubi752r16.result
      Rubi.Section7_5_2.rubi752r16.integrals
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r16, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, at_r] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c * (a + b * x ^ n)⁻¹ ≠ 0 :=
    h3.mono fun x h => ne_of (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hb.self_of_nhds
  have e : ∀ x : ℝ, a * c⁻¹ + b * x ^ n * c⁻¹ = (c * (a + b * x ^ n)⁻¹)⁻¹ := by
    intro x
    rw [mul_inv, inv_inv]
    ring
  simp only [e]
  exact ⟨⟨⟨⟨Or.inl c0, h1, Or.inl c0⟩, h4⟩, h5⟩, fun Φ h => h⟩

/-- 7.5.2 #19: `exp (arsinh u) = u + √(1 + u²)`. -/
theorem rubi752r19_holdsF_real : Rubi.Section7_5_2.rubi752r19.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_5_2.rubi752r19.conditions
    Rubi.Section7_5_2.rubi752r19.body Rubi.Section7_5_2.rubi752r19.result
      Rubi.Section7_5_2.rubi752r19.integrals
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r19, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, h2⟩, -⟩ := hF
  have a0 : a ≠ 0 := left_ne_zero_of_mul
    (ne_of (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  have hb : ∀ᶠ x in 𝓝 t, x ^ p ≠ 0 :=
    h2.mono fun x h => right_ne_zero_of_mul (ne_of (fun h => mul_ne_zero h.1 h.2) h)
  have hm : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined x (2 * p) ∧ x ^ (2 * p) = (x ^ p) ^ 2 := by
    filter_upwards [h1] with x h
    have h' := PowerAlg.real.mul_int x p 2 h
    rw [mul_comm 2 p]
    exact ⟨by simpa using h'.1, by simpa [pow_r] using h'.2⟩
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
theorem rubi752r24_holdsF_real : Rubi.Section7_5_2.rubi752r24.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_5_2.rubi752r24.conditions
    Rubi.Section7_5_2.rubi752r24.body Rubi.Section7_5_2.rubi752r24.result
      Rubi.Section7_5_2.rubi752r24.integrals
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r24, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, root_r, rootDef_r] at *
  obtain ⟨h0, ⟨h1, h2⟩, -⟩ := hF
  have a0 : a ≠ 0 := left_ne_zero_of_mul
    (ne_of (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  have hb : ∀ᶠ x in 𝓝 t, x ^ p ≠ 0 :=
    h2.mono fun x h => right_ne_zero_of_mul (ne_of (fun h => mul_ne_zero h.1 h.2) h)
  have hm : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined x (2 * p) ∧ x ^ (2 * p) = (x ^ p) ^ 2 := by
    filter_upwards [h1] with x h
    have h' := PowerAlg.real.mul_int x p 2 h
    rw [mul_comm 2 p]
    exact ⟨by simpa using h'.1, by simpa [pow_r] using h'.2⟩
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
    simpa [pow_r] using j2
  refine ⟨⟨hs.mono fun x h => h.1, h0, ⟨hm.mono fun x h => h.1, hn⟩,
    hq.mono fun x h => h.le⟩, fun Φ i1 i2 => ⟨Or.inl a0, ?_⟩⟩
  refine ((i1.const_mul a⁻¹).fun_add i2).congr_deriv ?_
  have b0 := hb.self_of_nhds
  have e2 : 1 + (a ^ 2 * t ^ (2 * p))⁻¹ = 1 + (a * t ^ p)⁻¹ ^ 2 := by
    rw [hm.self_of_nhds.2, inv_pow, mul_pow]
  rw [Real.exp_arsinh, e2, hs.self_of_nhds.2, mul_inv]
  ring

/-- 7.5.2 #20: `exp (arcosh u) = u + √(u² - 1)`, to an integer power. -/
theorem rubi752r20_holdsF_real : Rubi.Section7_5_2.rubi752r20.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_5_2.rubi752r20.conditions
    Rubi.Section7_5_2.rubi752r20.body Rubi.Section7_5_2.rubi752r20.result
      Rubi.Section7_5_2.rubi752r20.integrals
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r20, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, exp_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  subst hk
  have u0 : u ≠ 0 := ne_of id h1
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
  simp only [e, Real.rpow_intCast, exp_int_mul]
  exact ⟨⟨⟨Or.inl u0, Or.inl u3.ne', by positivity⟩, Or.inl (Real.exp_pos _)⟩, fun Φ h => h⟩

/-- 7.5.2 #21: `exp (arsinh u) = u + √(1 + u²)`, to an integer power. -/
theorem rubi752r21_holdsF_real : Rubi.Section7_5_2.rubi752r21.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_5_2.rubi752r21.conditions
    Rubi.Section7_5_2.rubi752r21.body Rubi.Section7_5_2.rubi752r21.result
      Rubi.Section7_5_2.rubi752r21.integrals
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r21, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, root_r, rootDef_r] at *
  obtain ⟨h1, -⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  subst hk
  have u0 : u ≠ 0 := ne_of id h1
  have e : u⁻¹ + √(1 + (u ^ 2)⁻¹) = Real.exp (Real.arsinh u⁻¹) := by
    rw [Real.exp_arsinh, inv_pow]
  simp only [e, Real.rpow_intCast, exp_int_mul]
  exact ⟨⟨⟨Or.inl u0, Or.inl (pow_ne_zero 2 u0), by positivity⟩, Or.inl (Real.exp_pos _)⟩, fun Φ h
    => h⟩

/-- 7.5.2 #25: `exp (arcosh u) = u + √(u² - 1)`, to an integer power. -/
theorem rubi752r25_holdsF_real : Rubi.Section7_5_2.rubi752r25.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_5_2.rubi752r25.conditions
    Rubi.Section7_5_2.rubi752r25.body Rubi.Section7_5_2.rubi752r25.result
      Rubi.Section7_5_2.rubi752r25.integrals
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, exp_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h0, ⟨h1, h2⟩⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  subst hk
  have u0 : u ≠ 0 := ne_of id h1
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
  simp only [e, Real.rpow_intCast, exp_int_mul]
  exact ⟨⟨h0, ⟨⟨Or.inl u0, Or.inl u3.ne', by positivity⟩, Or.inl (Real.exp_pos _)⟩⟩, fun Φ h => h⟩

/-- 7.5.2 #26: `exp (arsinh u) = u + √(1 + u²)`, to an integer power. -/
theorem rubi752r26_holdsF_real : Rubi.Section7_5_2.rubi752r26.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_5_2.rubi752r26.conditions
    Rubi.Section7_5_2.rubi752r26.body Rubi.Section7_5_2.rubi752r26.result
      Rubi.Section7_5_2.rubi752r26.integrals
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, root_r, rootDef_r] at *
  obtain ⟨h0, ⟨h1, -⟩⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  subst hk
  have u0 : u ≠ 0 := ne_of id h1
  have e : u⁻¹ + √(1 + (u ^ 2)⁻¹) = Real.exp (Real.arsinh u⁻¹) := by
    rw [Real.exp_arsinh, inv_pow]
  simp only [e, Real.rpow_intCast, exp_int_mul]
  exact ⟨⟨h0, ⟨⟨Or.inl u0, Or.inl (pow_ne_zero 2 u0), by positivity⟩, Or.inl (Real.exp_pos _)⟩⟩,
    fun Φ h => h⟩

/-- 7.5.2 #28: `exp (arsinh u) = u + √(1 + u²)` with `b = a c²`. -/
theorem rubi752r28_holdsF_real : Rubi.Section7_5_2.rubi752r28.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_5_2.rubi752r28.conditions
    Rubi.Section7_5_2.rubi752r28.body Rubi.Section7_5_2.rubi752r28.result
      Rubi.Section7_5_2.rubi752r28.integrals
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, exp_r, at_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, -⟩, h3⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => ne_of (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hB : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 := h3.mono fun x h => ne_of id h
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
theorem rubi752r30_holdsF_real : Rubi.Section7_5_2.rubi752r30.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_5_2.rubi752r30.conditions
    Rubi.Section7_5_2.rubi752r30.body Rubi.Section7_5_2.rubi752r30.result
      Rubi.Section7_5_2.rubi752r30.integrals
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, root_r, rootDef_r] at *
  obtain ⟨⟨h0, h1, -⟩, h3⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => ne_of (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hB : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 := h3.mono fun x h => ne_of id h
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
  simp only [pow_r] at p1 p2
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
theorem rubi752r27_holdsF_real : Rubi.Section7_5_2.rubi752r27.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_5_2.rubi752r27.conditions
    Rubi.Section7_5_2.rubi752r27.body Rubi.Section7_5_2.rubi752r27.result
      Rubi.Section7_5_2.rubi752r27.integrals
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, exp_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => ne_of (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hB : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 := h3.mono fun x h => ne_of id h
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
theorem rubi752r29_holdsF_real : Rubi.Section7_5_2.rubi752r29.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_5_2.rubi752r29.conditions
    Rubi.Section7_5_2.rubi752r29.body Rubi.Section7_5_2.rubi752r29.result
      Rubi.Section7_5_2.rubi752r29.integrals
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨h0, h1, h2⟩, h3⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => ne_of (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hB : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 := h3.mono fun x h => ne_of id h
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
  simp only [pow_r] at p1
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

private theorem acos_r (u : ℝ) : Interp.real.fn .arccos u = Real.arccos u := rfl
private theorem asin_r (u : ℝ) : Interp.real.fn .arcsin u = Real.arcsin u := rfl
private theorem acosD_r (u : ℝ) : Interp.real.fnDefined .arccos u ↔ -1 ≤ u ∧ u ≤ 1 := Iff.rfl
private theorem asinD_r (u : ℝ) : Interp.real.fnDefined .arcsin u ↔ -1 ≤ u ∧ u ≤ 1 := Iff.rfl
private theorem atanh_r (u : ℝ) : Interp.real.fn .arctanh u = Real.artanh u := rfl
private theorem atanhD_r (u : ℝ) : Interp.real.fnDefined .arctanh u ↔ -1 < u ∧ u < 1 := Iff.rfl
private theorem ln_r (u : ℝ) : Interp.real.ln u = Real.log u := rfl
private theorem lnD_r (u : ℝ) : Interp.real.lnDefined u ↔ 0 < u := Iff.rfl

private theorem artanh_log {u : ℝ} (h : -1 < u ∧ u < 1) :
    Real.artanh u = 2⁻¹ * Real.log (1 + u) + -(2⁻¹ * Real.log (1 + -u)) := by
  have h1 : 0 < 1 + u := by linarith [h.1]
  have h2 : 0 < 1 + -u := by linarith [h.2]
  rw [Real.artanh, Real.log_sqrt (by rw [sub_eq_add_neg]; positivity), sub_eq_add_neg,
    Real.log_div h1.ne' h2.ne']
  ring

/-- If `(c x)⁻¹` stays in `[-1, 1]` near `t`, then it is inside `(-1, 1)` there. -/
private theorem inv_strict {c t : ℝ} (hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, -1 ≤ (c * x)⁻¹ ∧ (c * x)⁻¹ ≤ 1) :
    ∀ᶠ x in 𝓝 t, 1 < (c * x) ^ 2 := by
  have h1 : ∀ᶠ x in 𝓝 t, 1 ≤ (c * x) ^ 2 := by
    filter_upwards [hw, h] with x h0 h
    have h2 : (c * x)⁻¹ ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
    have h3 : 0 < (c * x) ^ 2 := by positivity
    have h4 : (c * x)⁻¹ ^ 2 * (c * x) ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
    nlinarith
  have hc : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  filter_upwards [h1.eventually_nhds, hw] with y hy h0
  refine lt_of_le_of_ne hy.self_of_nhds fun he => ?_
  have hm : IsLocalMin (fun x => (c * x) ^ 2) y := by
    filter_upwards [hy] with x hx
    rw [← he]
    exact hx
  have hd : HasDerivAt (fun x => (c * x) ^ 2) (2 * (c * y) * c) y := by
    simpa using ((hasDerivAt_id' y).const_mul c).fun_pow 2
  exact mul_ne_zero (mul_ne_zero two_ne_zero h0) hc (hm.hasDerivAt_eq_zero hd)

private theorem arc_inv_d {c t : ℝ} (h0 : c * t ≠ 0) (h : 1 < (c * t) ^ 2) :
    HasDerivAt (fun v => Real.arcsin (c * v)⁻¹)
      (-((c * t ^ 2)⁻¹ * (√(1 + -(c ^ 2 * t ^ 2)⁻¹))⁻¹)) t ∧
    HasDerivAt (fun v => Real.arccos (c * v)⁻¹)
      ((c * t ^ 2)⁻¹ * (√(1 + -(c ^ 2 * t ^ 2)⁻¹))⁻¹) t := by
  have hi : HasDerivAt (fun v => (c * v)⁻¹) (-c / (c * t) ^ 2) t := by
    simpa using ((hasDerivAt_id' t).const_mul c).fun_inv h0
  have h3 : (c * t)⁻¹ ^ 2 < 1 := by
    rw [inv_pow]
    exact inv_lt_one_of_one_lt₀ h
  have n1 : (c * t)⁻¹ ≠ -1 := fun e => by norm_num [e] at h3
  have n2 : (c * t)⁻¹ ≠ 1 := fun e => by norm_num [e] at h3
  have e : 1 - (c * t)⁻¹ ^ 2 = 1 + -(c ^ 2 * t ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
    ring
  have c0 : c ≠ 0 := left_ne_zero_of_mul h0
  have t0 : t ≠ 0 := right_ne_zero_of_mul h0
  have a1 := (Real.hasDerivAt_arcsin n1 n2).comp t hi
  have a2 := (Real.hasDerivAt_arccos n1 n2).comp t hi
  rw [e] at a1 a2
  constructor
  · refine a1.congr_deriv ?_
    generalize √(1 + -(c ^ 2 * t ^ 2)⁻¹) = R
    field_simp
  · refine a2.congr_deriv ?_
    generalize √(1 + -(c ^ 2 * t ^ 2)⁻¹) = R
    field_simp

/-- 5.5.2 #15: the argument `(c / (a + b x^n))⁻¹` is `a/c + b x^n / c`. -/
theorem rubi552r15_holdsF_real : Rubi.Section5_5_2.rubi552r15.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_5_2.rubi552r15.conditions
    Rubi.Section5_5_2.rubi552r15.body Rubi.Section5_5_2.rubi552r15.result
      Rubi.Section5_5_2.rubi552r15.integrals
  intro env hcs t hF
  simp [Rubi.Section5_5_2.rubi552r15, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, acos_r, acosD_r] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c * (a + b * x ^ n)⁻¹ ≠ 0 :=
    h3.mono fun x h => ne_of (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hb.self_of_nhds
  have e : ∀ x : ℝ, a * c⁻¹ + b * x ^ n * c⁻¹ = (c * (a + b * x ^ n)⁻¹)⁻¹ := by
    intro x
    rw [mul_inv, inv_inv]
    ring
  simp only [e]
  exact ⟨⟨⟨⟨Or.inl c0, h1, Or.inl c0⟩, h4⟩, h5⟩, fun Φ h => h⟩

/-- 5.5.2 #16: the argument `(c / (a + b x^n))⁻¹` is `a/c + b x^n / c`. -/
theorem rubi552r16_holdsF_real : Rubi.Section5_5_2.rubi552r16.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_5_2.rubi552r16.conditions
    Rubi.Section5_5_2.rubi552r16.body Rubi.Section5_5_2.rubi552r16.result
      Rubi.Section5_5_2.rubi552r16.integrals
  intro env hcs t hF
  simp [Rubi.Section5_5_2.rubi552r16, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, asin_r, asinD_r] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c * (a + b * x ^ n)⁻¹ ≠ 0 :=
    h3.mono fun x h => ne_of (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hb.self_of_nhds
  have e : ∀ x : ℝ, a * c⁻¹ + b * x ^ n * c⁻¹ = (c * (a + b * x ^ n)⁻¹)⁻¹ := by
    intro x
    rw [mul_inv, inv_inv]
    ring
  simp only [e]
  exact ⟨⟨⟨⟨Or.inl c0, h1, Or.inl c0⟩, h4⟩, h5⟩, fun Φ h => h⟩

/-- 5.5.1 #1: integration by parts for `arccos (1/(c x))`. -/
theorem rubi551r1_holdsF_real : Rubi.Section5_5_1.rubi551r1.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_5_1.rubi551r1.conditions
    Rubi.Section5_5_1.rubi551r1.body Rubi.Section5_5_1.rubi551r1.result
      Rubi.Section5_5_1.rubi551r1.integrals
  intro env hcs t hF
  simp [Rubi.Section5_5_1.rubi551r1, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, root_r, rootDef_r, acos_r, acosD_r] at *
  obtain ⟨h1, h2⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => ne_of (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hs := inv_strict hw h2
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + -(c ^ 2 * x ^ 2)⁻¹ := by
    filter_upwards [hs] with x h
    rw [← mul_pow]
    linarith [inv_lt_one_of_one_lt₀ h]
  have hcx : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ (0 < c ^ 2 * x ^ 2 ∨
      c ^ 2 * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) :=
    hx.mono fun x h => Or.inl ⟨pow_ne_zero 2 c0, pow_ne_zero 2 h⟩
  have t0 := hx.self_of_nhds
  have r0 := (Real.sqrt_pos.2 hq.self_of_nhds).ne'
  have dA := arc_inv_d hw.self_of_nhds hs.self_of_nhds
  refine ⟨⟨⟨hcx, hq.mono fun x h => h.le⟩, ?_⟩, fun Φ i => ⟨⟨⟨h1, h2⟩, Or.inl c0⟩, ?_⟩⟩
  · filter_upwards [hx, hq] with x h h'
    exact Or.inl ⟨h, (Real.sqrt_pos.2 h').ne'⟩
  refine (((hasDerivAt_id' t).fun_mul dA.2).fun_add ((i.const_mul c⁻¹).fun_neg)).congr_deriv ?_
  generalize √(1 + -(c ^ 2 * t ^ 2)⁻¹) = R at *
  field_simp
  ring

/-- 5.5.1 #2: integration by parts for `arcsin (1/(c x))`. -/
theorem rubi551r2_holdsF_real : Rubi.Section5_5_1.rubi551r2.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_5_1.rubi551r2.conditions
    Rubi.Section5_5_1.rubi551r2.body Rubi.Section5_5_1.rubi551r2.result
      Rubi.Section5_5_1.rubi551r2.integrals
  intro env hcs t hF
  simp [Rubi.Section5_5_1.rubi551r2, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, root_r, rootDef_r, asin_r, asinD_r] at *
  obtain ⟨h1, h2⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => ne_of (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hs := inv_strict hw h2
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + -(c ^ 2 * x ^ 2)⁻¹ := by
    filter_upwards [hs] with x h
    rw [← mul_pow]
    linarith [inv_lt_one_of_one_lt₀ h]
  have hcx : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ (0 < c ^ 2 * x ^ 2 ∨
      c ^ 2 * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) :=
    hx.mono fun x h => Or.inl ⟨pow_ne_zero 2 c0, pow_ne_zero 2 h⟩
  have t0 := hx.self_of_nhds
  have r0 := (Real.sqrt_pos.2 hq.self_of_nhds).ne'
  have dA := arc_inv_d hw.self_of_nhds hs.self_of_nhds
  refine ⟨⟨⟨hcx, hq.mono fun x h => h.le⟩, ?_⟩, fun Φ i => ⟨⟨⟨h1, h2⟩, Or.inl c0⟩, ?_⟩⟩
  · filter_upwards [hx, hq] with x h h'
    exact Or.inl ⟨h, (Real.sqrt_pos.2 h').ne'⟩
  refine (((hasDerivAt_id' t).fun_mul dA.1).fun_add ((i.const_mul c⁻¹))).congr_deriv ?_
  generalize √(1 + -(c ^ 2 * t ^ 2)⁻¹) = R at *
  field_simp
  ring

/-- 5.5.1 #7: integration by parts for `(d x)^m (a + b arccos (1/(c x)))`. -/
theorem rubi551r7_holdsF_real : Rubi.Section5_5_1.rubi551r7.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_5_1.rubi551r7.conditions
    Rubi.Section5_5_1.rubi551r7.body Rubi.Section5_5_1.rubi551r7.result
      Rubi.Section5_5_1.rubi551r7.integrals
  intro env hcs t hF
  simp [Rubi.Section5_5_1.rubi551r7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, root_r, rootDef_r, acos_r, acosD_r] at *
  obtain ⟨h0, h1, h2⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => ne_of (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hs := inv_strict hw h2
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + -(c ^ 2 * x ^ 2)⁻¹ := by
    filter_upwards [hs] with x h
    rw [← mul_pow]
    linarith [inv_lt_one_of_one_lt₀ h]
  have hcx : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ (0 < c ^ 2 * x ^ 2 ∨
      c ^ 2 * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) :=
    hx.mono fun x h => Or.inl ⟨pow_ne_zero 2 c0, pow_ne_zero 2 h⟩
  have t0 := hx.self_of_nhds
  have r0 := (Real.sqrt_pos.2 hq.self_of_nhds).ne'
  have dA := arc_inv_d hw.self_of_nhds hs.self_of_nhds
  have hd : ∀ᶠ x in 𝓝 t, d * x ≠ 0 := h0.mono fun x h => K.ne_zero _ _ h
  have dt := hd.self_of_nhds
  have d0 : d ≠ 0 := left_ne_zero_of_mul dt
  have m1 : m + 1 ≠ 0 := fun h => hcs (by linarith)
  have h0' : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (d * x) (m + 1) :=
    h0.mono fun x h => K.defined_add_one h
  refine ⟨⟨h0.mono fun x h => K.defined_add_neg_one h, ⟨hcx, hq.mono fun x h => h.le⟩,
    hq.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
    fun Φ i => ⟨⟨⟨⟨h0', h1, h2⟩, Or.inl ⟨d0, m1⟩⟩, Or.inl ⟨c0, m1⟩⟩, ?_⟩⟩
  have e1 := K.hasDerivAt_comp' (f := fun v => d * v) h0'.self_of_nhds
    ((hasDerivAt_id' t).const_mul d)
  have e2 := K.pow_add_one m dt
  have e3 := K.pow_add_neg_one m dt
  simp only [pow_r] at e1 e2 e3
  refine (((e1.fun_mul ((dA.2.const_mul b).const_add a)).mul_const _).fun_add
    ((i.const_mul _).fun_neg)).congr_deriv ?_
  rw [e2, e3]
  generalize (d * t) ^ m = W
  generalize √(1 + -(c ^ 2 * t ^ 2)⁻¹) = R at *
  generalize Real.arccos (c * t)⁻¹ = X
  field_simp
  ring

/-- 5.5.1 #8: integration by parts for `(d x)^m (a + b arcsin (1/(c x)))`. -/
theorem rubi551r8_holdsF_real : Rubi.Section5_5_1.rubi551r8.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_5_1.rubi551r8.conditions
    Rubi.Section5_5_1.rubi551r8.body Rubi.Section5_5_1.rubi551r8.result
      Rubi.Section5_5_1.rubi551r8.integrals
  intro env hcs t hF
  simp [Rubi.Section5_5_1.rubi551r8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, root_r, rootDef_r, asin_r, asinD_r] at *
  obtain ⟨h0, h1, h2⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => ne_of (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hs := inv_strict hw h2
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + -(c ^ 2 * x ^ 2)⁻¹ := by
    filter_upwards [hs] with x h
    rw [← mul_pow]
    linarith [inv_lt_one_of_one_lt₀ h]
  have hcx : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ (0 < c ^ 2 * x ^ 2 ∨
      c ^ 2 * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) :=
    hx.mono fun x h => Or.inl ⟨pow_ne_zero 2 c0, pow_ne_zero 2 h⟩
  have t0 := hx.self_of_nhds
  have r0 := (Real.sqrt_pos.2 hq.self_of_nhds).ne'
  have dA := arc_inv_d hw.self_of_nhds hs.self_of_nhds
  have hd : ∀ᶠ x in 𝓝 t, d * x ≠ 0 := h0.mono fun x h => K.ne_zero _ _ h
  have dt := hd.self_of_nhds
  have d0 : d ≠ 0 := left_ne_zero_of_mul dt
  have m1 : m + 1 ≠ 0 := fun h => hcs (by linarith)
  have h0' : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (d * x) (m + 1) :=
    h0.mono fun x h => K.defined_add_one h
  refine ⟨⟨h0.mono fun x h => K.defined_add_neg_one h, ⟨hcx, hq.mono fun x h => h.le⟩,
    hq.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
    fun Φ i => ⟨⟨⟨⟨h0', h1, h2⟩, Or.inl ⟨d0, m1⟩⟩, Or.inl ⟨c0, m1⟩⟩, ?_⟩⟩
  have e1 := K.hasDerivAt_comp' (f := fun v => d * v) h0'.self_of_nhds
    ((hasDerivAt_id' t).const_mul d)
  have e2 := K.pow_add_one m dt
  have e3 := K.pow_add_neg_one m dt
  simp only [pow_r] at e1 e2 e3
  refine (((e1.fun_mul ((dA.1.const_mul b).const_add a)).mul_const _).fun_add
    ((i.const_mul _))).congr_deriv ?_
  rw [e2, e3]
  generalize (d * t) ^ m = W
  generalize √(1 + -(c ^ 2 * t ^ 2)⁻¹) = R at *
  generalize Real.arcsin (c * t)⁻¹ = X
  field_simp
  ring

/-- 7.3.5 #13: `artanh u` is half the difference of the logarithms of `1 + u` and `1 - u`. -/
theorem rubi732r13U_holdsF_real : Rubi.Section7_3_5.rubi732r13U.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_5.rubi732r13U.conditions
    Rubi.Section7_3_5.rubi732r13U.body Rubi.Section7_3_5.rubi732r13U.result
      Rubi.Section7_3_5.rubi732r13U.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_5.rubi732r13U, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, atanh_r, atanhD_r, ln_r, lnD_r] at *
  obtain ⟨h1, h2, h3⟩ := hF
  refine ⟨⟨⟨h1.mono fun x h => by linarith [h.1], h2, h3⟩, h1.mono fun x h => by linarith [h.2],
    h2, h3⟩, fun Φ i1 i2 => ?_⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  have e1 : 1 + c + d * t = 1 + (c + d * t) := by ring
  have e2 : 1 + -c + -(d * t) = 1 + -(c + d * t) := by ring
  rw [artanh_log h1.self_of_nhds, e1, e2]
  ring

/-- 7.3.5 #14: `artanh u` is half the difference of the logarithms of `1 + u` and `1 - u`. -/
theorem rubi732r14_holdsF_real : Rubi.Section7_3_5.rubi732r14.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_5.rubi732r14.conditions
    Rubi.Section7_3_5.rubi732r14.body Rubi.Section7_3_5.rubi732r14.result
      Rubi.Section7_3_5.rubi732r14.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_5.rubi732r14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, atanh_r, atanhD_r, ln_r, lnD_r] at *
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c + d * x ≠ 0 := h0.mono fun x h => ne_of id h
  have e1 : ∀ x, c + d * x ≠ 0 → (1 + c + d * x) * (c + d * x)⁻¹ = 1 + (c + d * x)⁻¹ := by
    intro x h
    rw [add_assoc, add_mul, mul_inv_cancel₀ h]
    ring
  have e2 : ∀ x, c + d * x ≠ 0 → (-1 + c + d * x) * (c + d * x)⁻¹ = 1 + -(c + d * x)⁻¹ := by
    intro x h
    rw [add_assoc, add_mul, mul_inv_cancel₀ h]
    ring
  refine ⟨⟨⟨⟨h0, ?_⟩, h2, h3⟩, ⟨h0, ?_⟩, h2, h3⟩, fun Φ i1 i2 => ?_⟩
  · filter_upwards [hb, h1] with x h h'
    rw [e1 x h]
    linarith [h'.1]
  · filter_upwards [hb, h1] with x h h'
    rw [e2 x h]
    linarith [h'.2]
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  rw [artanh_log h1.self_of_nhds, e1 t hb.self_of_nhds, e2 t hb.self_of_nhds]
  ring

/-- 7.3.2 #11: `artanh u` is half the difference of the logarithms of `1 + u` and `1 - u`. -/
theorem rubi732r11_holdsF_real : Rubi.Section7_3_2.rubi732r11.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_2.rubi732r11.conditions
    Rubi.Section7_3_2.rubi732r11.body Rubi.Section7_3_2.rubi732r11.result
      Rubi.Section7_3_2.rubi732r11.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_2.rubi732r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, atanh_r, atanhD_r, ln_r, lnD_r] at *
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hF
  have e : ∀ x, (-1 < c * x ^ n ∧ c * x ^ n < 1) →
      a + b * Real.log (1 + c * x ^ n) * 2⁻¹ + -(b * Real.log (1 + -(c * x ^ n)) * 2⁻¹) =
      a + b * Real.artanh (c * x ^ n) := by
    intro x h
    rw [artanh_log h]
    ring
  refine ⟨⟨h1, ⟨⟨h2, h3.mono fun x h => by linarith [h.1]⟩, h2,
    h3.mono fun x h => by linarith [h.2]⟩, ?_⟩, fun Φ i => ?_⟩
  · filter_upwards [h3, h4] with x h h'
    rwa [e x h]
  · rwa [e t h3.self_of_nhds] at i

/-- 7.3.2 #12: `artanh u` is half the difference of the logarithms of `1 + u` and `1 - u`. -/
theorem rubi732r12_holdsF_real : Rubi.Section7_3_2.rubi732r12.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_2.rubi732r12.conditions
    Rubi.Section7_3_2.rubi732r12.body Rubi.Section7_3_2.rubi732r12.result
      Rubi.Section7_3_2.rubi732r12.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_2.rubi732r12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, atanh_r, atanhD_r, ln_r, lnD_r] at *
  obtain ⟨h1, ⟨⟨h2, h0⟩, h3⟩, h4⟩ := hF
  have c0 : c ≠ 0 := left_ne_zero_of_mul
    (ne_of (fun h => mul_ne_zero h.1 h.2) h0.self_of_nhds)
  have hn : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined x (-n) ∧
      x ^ (-n) * c⁻¹ = (c * x ^ n)⁻¹ := by
    filter_upwards [h2] with x h
    have i := PowerAlg.real.mul_int x n (-1) h
    have en : n * ((-1 : ℤ) : ℝ) = -n := by
      push_cast
      ring
    rw [en] at i
    refine ⟨i.1, ?_⟩
    have j : x ^ (-n) = (x ^ n)⁻¹ := by simpa [pow_r] using i.2
    rw [j, mul_inv, mul_comm]
  have e : ∀ x, (-1 < (c * x ^ n)⁻¹ ∧ (c * x ^ n)⁻¹ < 1) →
      a + b * Real.log (1 + (c * x ^ n)⁻¹) * 2⁻¹ +
        -(b * Real.log (1 + -(c * x ^ n)⁻¹) * 2⁻¹) = a + b * Real.artanh (c * x ^ n)⁻¹ := by
    intro x h
    rw [artanh_log h]
    ring
  refine ⟨⟨h1, ⟨⟨⟨hn.mono fun x h => h.1, Or.inl c0⟩, ?_⟩, ⟨hn.mono fun x h => h.1, Or.inl c0⟩,
    ?_⟩, ?_⟩, fun Φ i => ?_⟩
  · filter_upwards [hn, h3] with x h h'
    rw [h.2]
    linarith [h'.1]
  · filter_upwards [hn, h3] with x h h'
    rw [h.2]
    linarith [h'.2]
  · filter_upwards [hn, h3, h4] with x h h' h''
    rwa [h.2, e x h']
  · rwa [hn.self_of_nhds.2, e t h3.self_of_nhds] at i

end OSR.Rubi.Section5_7StatedInverse
