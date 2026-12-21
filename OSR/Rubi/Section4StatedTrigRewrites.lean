module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section4_1_7
public import OSR.Rubi.Stated.Section4_1_1_3
public import OSR.Rubi.Stated.Section4_1_0_2
public import OSR.Rubi.Stated.Section4_5_1_4

@[expose] public section

/-! # RUBI chapter 4: trigonometric rules that rewrite the integrand, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/` whose result is
  one
integral of an equal integrand, by `sin² + cos² = 1` with integer (or even) exponents. -/

namespace OSR.Rubi.Section4StatedTrigRewrites

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl
private theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl
private theorem sin_r (u : ℝ) : Interp.real.sin u = Real.sin u := rfl
private theorem cos_r (u : ℝ) : Interp.real.cos u = Real.cos u := rfl
private theorem tan_r (u : ℝ) : Interp.real.tan u = Real.tan u := rfl
private theorem tanDef_r (u : ℝ) : Interp.real.tanDefined u ↔ Real.cos u ≠ 0 := Iff.rfl
private theorem cot_r (u : ℝ) : Interp.real.fn .cot u = Real.cot u := rfl
private theorem csc_r (u : ℝ) : Interp.real.fn .csc u = 1 / Real.sin u := rfl
private theorem cotDef_r (u : ℝ) : Interp.real.fnDefined .cot u ↔ Real.sin u ≠ 0 := Iff.rfl
private theorem cscDef_r (u : ℝ) : Interp.real.fnDefined .csc u ↔ Real.sin u ≠ 0 := Iff.rfl

private theorem ne_of_def {u p : ℝ} (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) : u ≠ 0 := by
  rcases h with h | h; exacts [h.ne', h.1]

private theorem one_sub_sin (u : ℝ) : 1 + -Real.sin u ^ 2 = Real.cos u ^ 2 := by
  rw [Real.sin_sq]; ring

/-- `u^(2k) = (u^2)^k` for real `u` and an integer `k`. -/
private theorem pow_two_mul (u : ℝ) (k : ℤ) : u ^ (2 * (k : ℝ)) = (u ^ 2) ^ (k : ℝ) := by
  rw [show 2 * (k : ℝ) = ((2 * k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
    Real.rpow_intCast, zpow_mul]
  norm_num

/-- 4.1.7 #24: `cos^m = (1 - sin²)^(m/2)` for `m/2` a positive integer. -/
theorem rubi417r24_holdsF_real : Rubi.Section4_1_7.rubi417r24.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section4_1_7.rubi417r24.conditions
    Rubi.Section4_1_7.rubi417r24.body Rubi.Section4_1_7.rubi417r24.result
      Rubi.Section4_1_7.rubi417r24.integrals
  intro env hcs t hF
  simp [Rubi.Section4_1_7.rubi417r24, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m,
    env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two, pow_r, def_r, sin_r, cos_r] at *
  obtain ⟨⟨k, hk⟩, -, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk
  obtain rfl : m = 2 * (k : ℝ) := by linarith
  obtain ⟨hC, hS, hA⟩ := hF
  refine ⟨⟨hC.mono fun x h => Or.inl (by
    rw [one_sub_sin]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (ne_of_def h)))), hS, hA⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  rw [one_sub_sin, pow_two_mul, show 2 * (k : ℝ) * 2⁻¹ = k by ring]

/-- 4.5.1.4 #17: `cot^m = (csc² - 1)^(m/2)` for `m/2` a positive integer. -/
theorem rubi4514r17_holdsF_real : Rubi.Section4_5_1_4.rubi4514r17.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section4_5_1_4.rubi4514r17.conditions
    Rubi.Section4_5_1_4.rubi4514r17.body Rubi.Section4_5_1_4.rubi4514r17.result
      Rubi.Section4_5_1_4.rubi4514r17.integrals
  intro env hcs t hF
  simp [Rubi.Section4_5_1_4.rubi4514r17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two, pow_r, def_r, cot_r,
    csc_r, cotDef_r, cscDef_r] at *
  obtain ⟨-, ⟨k, hk⟩, -, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk
  obtain rfl : m = 2 * (k : ℝ) := by linarith
  obtain ⟨⟨hT, hCt⟩, hS, hA⟩ := hF
  have e : ∀ x, Real.sin x ≠ 0 → -1 + (1 / Real.sin x) ^ 2 = Real.cot x ^ 2 := fun x hx => by
    rw [Real.cot_eq_cos_div_sin, div_pow, div_pow, Real.cos_sq' x]
    field_simp
    ring
  have hG : ∀ᶠ x in 𝓝 t, -1 + (1 / Real.sin (c + d * x)) ^ 2 ≠ 0 := (hS.and hCt).mono fun x h => by
    rw [e _ h.1]
    exact pow_ne_zero 2 (ne_of_def h.2)
  refine ⟨⟨⟨hS, hA⟩, hS, hG.mono fun x h => Or.inr ⟨h, k, by ring⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  rw [e _ hS.self_of_nhds, pow_two_mul (Real.cot _), show 2 * (k : ℝ) * 2⁻¹ = k by ring]
  exact mul_comm _ _

/-- 4.1.1.3 #26: `tan^p = sin^p / (1 - sin²)^(p/2)` for `p/2` an integer. -/
theorem rubi4113r26_holdsF_real : Rubi.Section4_1_1_3.rubi4113r26.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section4_1_1_3.rubi4113r26.conditions
    Rubi.Section4_1_1_3.rubi4113r26.body Rubi.Section4_1_1_3.rubi4113r26.result
      Rubi.Section4_1_1_3.rubi4113r26.integrals
  intro env hcs t hF
  simp [Rubi.Section4_1_1_3.rubi4113r26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two, pow_r, def_r, sin_r, tan_r, tanDef_r] at *
  obtain ⟨-, ⟨j, hj⟩, ⟨k, hk⟩⟩ := hcs
  rw [Interp.real.toInt?_eq] at hj hk
  subst hj
  obtain rfl : p = 2 * (k : ℝ) := by linarith
  obtain ⟨⟨hC, hT⟩, hA⟩ := hF
  have hs : ∀ x, Real.cos x ≠ 0 → Real.tan x ≠ 0 → Real.sin x ≠ 0 := fun x hc ht hs => by
    rw [Real.tan_eq_sin_div_cos, hs, zero_div] at ht; exact ht rfl
  have hc2 : ∀ x, Real.cos x ≠ 0 → 0 < 1 + -Real.sin x ^ 2 := fun x hc => by
    rw [one_sub_sin]; exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))
  have hs' : ∀ᶠ x in 𝓝 t, Real.sin (e + f * x) ≠ 0 :=
    (hC.and hT).mono fun x h => hs _ h.1 (ne_of_def h.2)
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + -Real.sin (e + f * x) ^ 2 := hC.mono fun x h => hc2 _ h
  refine ⟨⟨⟨hs'.mono fun x h => Or.inr ⟨h, 2 * k, by push_cast; ring⟩, hA⟩,
    hq.mono fun x h => Or.inl h, hq.mono fun x h => Or.inl (Real.rpow_pos_of_pos h _).ne'⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  have hc := hC.self_of_nhds
  have hsn := hs'.self_of_nhds
  rw [one_sub_sin, show 2 * (k : ℝ) * 2⁻¹ = k by ring, pow_two_mul (Real.sin _),
    pow_two_mul (Real.tan _), Real.tan_eq_sin_div_cos, div_pow]
  simp only [Real.rpow_intCast]
  rw [div_zpow]
  have := zpow_ne_zero k (pow_ne_zero 2 hc)
  field_simp

/-- 4.1.0.2 #10: `(a sin)^m tan^n = (a sin)^(m+n) / (a^n cos^n)` for an integer `n`, where `m` is
not an integer. -/
theorem rubi4102r10_holdsF_real : Rubi.Section4_1_0_2.rubi4102r10.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section4_1_0_2.rubi4102r10.conditions
    Rubi.Section4_1_0_2.rubi4102r10.body Rubi.Section4_1_0_2.rubi4102r10.result
      Rubi.Section4_1_0_2.rubi4102r10.integrals
  intro env hcs t hF
  simp [Rubi.Section4_1_0_2.rubi4102r10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one, pow_r, def_r, sin_r, cos_r, tan_r, tanDef_r] at *
  obtain ⟨⟨j, hj⟩, hni⟩ := hcs
  rw [Interp.real.toInt?_eq] at hj
  subst hj
  obtain ⟨hS, hC, hT⟩ := hF
  have hS : ∀ᶠ x in 𝓝 t, 0 < a * Real.sin (e + f * x) :=
    hS.mono fun x h => h.resolve_right fun ⟨_, k, hk⟩ => hni k ((Interp.real.toInt?_eq _ _).2 hk)
  have ha : a ≠ 0 := fun h => by have := hS.self_of_nhds; rw [h, zero_mul] at this; exact this.false
  refine ⟨⟨hS.mono fun x h => Or.inl h, hC.mono fun x h => Or.inr ⟨h, j, rfl⟩,
    hC.mono fun x h => Or.inl (by rw [Real.rpow_intCast]; exact zpow_ne_zero _ h)⟩,
    fun Φ i1 => ⟨⟨Or.inr ⟨ha, j, rfl⟩, Or.inl (by rw [Real.rpow_intCast]; exact zpow_ne_zero _ ha)⟩,
      (i1.const_mul _).congr_deriv ?_⟩⟩
  have hs := hS.self_of_nhds
  have hc := hC.self_of_nhds
  have hsn : Real.sin (e + f * t) ≠ 0 := right_ne_zero_of_mul hs.ne'
  rw [Real.rpow_add hs, Real.tan_eq_sin_div_cos]
  simp only [Real.rpow_intCast]
  rw [mul_zpow, div_zpow]
  generalize (a * Real.sin (e + f * t)) ^ m = U
  have := zpow_ne_zero j ha
  have := zpow_ne_zero j hc
  have := zpow_ne_zero j hsn
  field_simp

end OSR.Rubi.Section4StatedTrigRewrites
