module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section1_1_3_2
public import OSR.Rubi.Stated.Section1_2_2_2

@[expose] public section

/-! # RUBI 1.1.3.2 and 1.2.2.2: factoring, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`: a quartic
with negative discriminant is a product of two quadratics, and a power of `x` is taken out of an
integer power. -/

namespace OSR.Rubi.Section1StatedFactoring

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem pow4 (u : ℝ) : PowerExt.real.pow u 4 = u ^ 4 := by
  change u ^ (4 : ℝ) = u ^ 4
  exact_mod_cast Real.rpow_natCast u 4
private theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl
private theorem lt_r (u v : ℝ) : Interp.real.lt u v ↔ u < v := Iff.rfl
private theorem root_r (u : ℝ) : Interp.real.root u 2 = Real.sqrt u := rfl
private theorem rootDef_r (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue?_eq]

/-- A nonzero base of the power `-1`. -/
private theorem ne_of {u : ℝ} {q : Prop} (hq : q → u ≠ 0)
    (h : q ∨ (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) : u ≠ 0 :=
  h.elim hq fun h => h.elim (fun h => h.ne') fun h => h.1

private theorem ne_def {u p : ℝ} (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) : u ≠ 0 :=
  h.elim (fun h => h.ne') fun h => h.1

private theorem pow_ne {u p : ℝ} (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) :
    PowerExt.real.pow u p ≠ 0 := by
  change u ^ p ≠ 0
  rcases h with h | ⟨h, k, rfl⟩
  · exact (Real.rpow_pos_of_pos h p).ne'
  · rw [Real.rpow_intCast]
    exact zpow_ne_zero k h

private theorem add_r {u p r : ℝ} (hp : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k)
    (hr : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, r = k) :
    (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p + r = k) ∧
    PowerExt.real.pow u (p + r) = PowerExt.real.pow u p * PowerExt.real.pow u r := by
  change _ ∧ u ^ (p + r) = u ^ p * u ^ r
  rcases hp with h | ⟨h, k, rfl⟩
  · exact ⟨Or.inl h, Real.rpow_add h p r⟩
  · rcases hr with h | ⟨h, j, rfl⟩
    · exact ⟨Or.inl h, Real.rpow_add h _ r⟩
    · refine ⟨Or.inr ⟨h, k + j, by push_cast; ring⟩, ?_⟩
      rw [← Int.cast_add, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, zpow_add₀ h]

private theorem mul_r {u p : ℝ} (k : ℤ) (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) :
    (0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, p * k = j) ∧
    PowerExt.real.pow u (p * k) = PowerExt.real.pow u p ^ k := by
  change _ ∧ u ^ (p * k) = (u ^ p) ^ k
  rcases h with h | ⟨h, j, rfl⟩
  · exact ⟨Or.inl h, by rw [Real.rpow_mul h.le, Real.rpow_intCast]⟩
  · refine ⟨Or.inr ⟨h, j * k, by push_cast; ring⟩, ?_⟩
    rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, zpow_mul]

private theorem shift_r {u p : ℝ} (k : ℤ) (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) :
    0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, p + k = j :=
  h.imp_right fun ⟨h0, j, hj⟩ => ⟨h0, j + k, by rw [hj]; push_cast; ring⟩

private theorem zpow_r (u : ℝ) (k : ℤ) : PowerExt.real.pow u k = u ^ k := Real.rpow_intCast u k

/-- A quartic `a + b x² + c x⁴` with negative discriminant is a product of two quadratics. -/
private theorem quartic {a b c : ℝ} (hd : b ^ 2 + -(4 * a * c) < 0) :
    c ≠ 0 ∧ 0 ≤ a * c⁻¹ ∧ 0 < 2 * √(a * c⁻¹) + -(b * c⁻¹) ∧ ∀ x : ℝ,
      a + b * x ^ 2 + c * x ^ 4 =
      c * ((√(a * c⁻¹) + -(√(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x) + x ^ 2) *
        (√(a * c⁻¹) + √(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x + x ^ 2)) := by
  have hac : 0 < a * c := by nlinarith [sq_nonneg b]
  have c0 : c ≠ 0 := right_ne_zero_of_mul hac.ne'
  have hq : 0 ≤ a * c⁻¹ := by
    have e : a * c⁻¹ = a * c * (c⁻¹) ^ 2 := by field_simp
    rw [e]
    positivity
  have q2 := Real.sq_sqrt hq
  have qn := Real.sqrt_nonneg (a * c⁻¹)
  have hb : (b * c⁻¹) ^ 2 < 4 * (a * c⁻¹) := by
    have hc : 0 < (c⁻¹) ^ 2 := by positivity
    have e : (b * c⁻¹) ^ 2 - 4 * (a * c⁻¹) = (b ^ 2 + -(4 * a * c)) * (c⁻¹) ^ 2 := by
      field_simp
      ring
    nlinarith [mul_neg_of_neg_of_pos hd hc]
  have hr : 0 < 2 * √(a * c⁻¹) + -(b * c⁻¹) := by
    by_contra h
    nlinarith
  refine ⟨c0, hq, hr, fun x => ?_⟩
  have r2 := Real.sq_sqrt hr.le
  have i0 := mul_inv_cancel₀ c0
  generalize √(2 * √(a * c⁻¹) + -(b * c⁻¹)) = r at *
  generalize √(a * c⁻¹) = q at *
  linear_combination (c * x ^ 2) * r2 - c * q2 - (a + b * x ^ 2) * i0

/-- 1.2.2.2 #25: factoring the quartic over `ℝ`. -/
theorem rubi1222r25_holdsF_real : Rubi.Section1_2_2_2.rubi1222r25.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_2.rubi1222r25.conditions
    Rubi.Section1_2_2_2.rubi1222r25.body Rubi.Section1_2_2_2.rubi1222r25.result
      Rubi.Section1_2_2_2.rubi1222r25.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.rubi1222r25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, -, -, hd⟩ := hcs
  obtain ⟨c0, hq, hr, hf⟩ := quartic hd
  have hs : ∀ᶠ x in 𝓝 t, 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, m + -1 = k := h1.mono fun x h => by
    simpa using shift_r (-1) h
  have hA : ∀ᶠ x in 𝓝 t, √(a * c⁻¹) + -(√(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x) + x ^ 2 ≠ 0 ∧
      √(a * c⁻¹) + √(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x + x ^ 2 ≠ 0 := by
    filter_upwards [h2] with x h
    have h := ne_of id h
    rw [hf] at h
    exact mul_ne_zero_iff.1 (right_ne_zero_of_mul h)
  have r0 := (Real.sqrt_pos.2 hr).ne'
  refine ⟨⟨⟨hs, ⟨⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, hA.mono fun x h => Or.inl
    h.1⟩,
    hs, ⟨⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, hA.mono fun x h => Or.inl h.2⟩,
      fun Φ i1 i2 => ⟨⟨⟨⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, Or.inl ⟨c0, r0⟩⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _).fun_neg).congr_deriv ?_
  obtain ⟨n1, n2⟩ := hA.self_of_nhds
  have t0 := ne_def h1.self_of_nhds
  have hp : PowerExt.real.pow t m = PowerExt.real.pow t (m + -1) * t ^ 1 :=
    PowerCalc.real.pow_eq (p := m + -1) 1 t0 (by push_cast; ring)
  rw [hp, hf]
  generalize √(2 * √(a * c⁻¹) + -(b * c⁻¹)) = r at *
  generalize √(a * c⁻¹) = q at *
  generalize PowerExt.real.pow t (m + -1) = W
  clear i1 i2 hf hA
  generalize hX : q + -(r * t) + t ^ 2 = X at *
  generalize hY : q + r * t + t ^ 2 = Y at *
  field_simp
  rw [← hX, ← hY]
  ring

/-- 1.2.2.2 #r1222c31: factoring the quartic over `ℝ`. -/
theorem r1222c31_holdsF_real : Rubi.Section1_2_2_2.r1222c31.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_2.r1222c31.conditions
    Rubi.Section1_2_2_2.r1222c31.body Rubi.Section1_2_2_2.r1222c31.result
      Rubi.Section1_2_2_2.r1222c31.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.r1222c31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, -, -, hd⟩ := hcs
  obtain ⟨c0, hq, hr, hf⟩ := quartic hd
  have hs : ∀ᶠ x in 𝓝 t, 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, m + -1 = k := h1.mono fun x h => by
    simpa using shift_r (-1) h
  have hA : ∀ᶠ x in 𝓝 t, √(a * c⁻¹) + -(√(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x) + x ^ 2 ≠ 0 ∧
      √(a * c⁻¹) + √(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x + x ^ 2 ≠ 0 := by
    filter_upwards [h2] with x h
    have h := ne_of id h
    rw [hf] at h
    exact mul_ne_zero_iff.1 (right_ne_zero_of_mul h)
  have r0 := (Real.sqrt_pos.2 hr).ne'
  refine ⟨⟨⟨hs, ⟨⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, hA.mono fun x h => Or.inl
    h.1⟩,
    hs, ⟨⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, hA.mono fun x h => Or.inl h.2⟩,
      fun Φ i1 i2 => ⟨⟨⟨⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, Or.inl ⟨c0, r0⟩⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _).fun_neg).congr_deriv ?_
  obtain ⟨n1, n2⟩ := hA.self_of_nhds
  have t0 := ne_def h1.self_of_nhds
  have hp : PowerExt.real.pow t m = PowerExt.real.pow t (m + -1) * t ^ 1 :=
    PowerCalc.real.pow_eq (p := m + -1) 1 t0 (by push_cast; ring)
  rw [hp, hf]
  generalize √(2 * √(a * c⁻¹) + -(b * c⁻¹)) = r at *
  generalize √(a * c⁻¹) = q at *
  generalize PowerExt.real.pow t (m + -1) = W
  clear i1 i2 hf hA
  generalize hX : q + -(r * t) + t ^ 2 = X at *
  generalize hY : q + r * t + t ^ 2 = Y at *
  field_simp
  rw [← hX, ← hY]
  ring

/-- 1.2.2.2 #24: factoring the quartic over `ℝ`. -/
theorem rubi1222r24_holdsF_real : Rubi.Section1_2_2_2.rubi1222r24.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_2.rubi1222r24.conditions
    Rubi.Section1_2_2_2.rubi1222r24.body Rubi.Section1_2_2_2.rubi1222r24.result
      Rubi.Section1_2_2_2.rubi1222r24.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.rubi1222r24, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, -, -, hd⟩ := hcs
  obtain ⟨c0, hq, hr, hf⟩ := quartic hd
  have hs : ∀ᶠ x in 𝓝 t, 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, m + -3 = k := h1.mono fun x h => by
    simpa using shift_r (-3) h
  have hA : ∀ᶠ x in 𝓝 t, √(a * c⁻¹) + -(√(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x) + x ^ 2 ≠ 0 ∧
      √(a * c⁻¹) + √(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x + x ^ 2 ≠ 0 := by
    filter_upwards [h2] with x h
    have h := ne_of id h
    rw [hf] at h
    exact mul_ne_zero_iff.1 (right_ne_zero_of_mul h)
  have r0 := (Real.sqrt_pos.2 hr).ne'
  refine ⟨⟨⟨⟨hs, ⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩,
    ⟨⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, hA.mono fun x h => Or.inl h.2⟩,
    ⟨hs, ⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩,
      ⟨⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, hA.mono fun x h => Or.inl h.1⟩, fun Φ
      i1 i2 => ⟨⟨⟨⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, Or.inl ⟨c0, r0⟩⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _).fun_neg).congr_deriv ?_
  obtain ⟨n1, n2⟩ := hA.self_of_nhds
  have t0 := ne_def h1.self_of_nhds
  have hp : PowerExt.real.pow t m = PowerExt.real.pow t (m + -3) * t ^ 3 :=
    PowerCalc.real.pow_eq (p := m + -3) 3 t0 (by push_cast; ring)
  rw [hp, hf]
  generalize √(2 * √(a * c⁻¹) + -(b * c⁻¹)) = r at *
  generalize √(a * c⁻¹) = q at *
  generalize PowerExt.real.pow t (m + -3) = W
  clear i1 i2 hf hA
  generalize hX : q + -(r * t) + t ^ 2 = X at *
  generalize hY : q + r * t + t ^ 2 = Y at *
  field_simp
  rw [← hX, ← hY]
  ring

/-- 1.2.2.2 #r1222c30: factoring the quartic over `ℝ`. -/
theorem r1222c30_holdsF_real : Rubi.Section1_2_2_2.r1222c30.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_2.r1222c30.conditions
    Rubi.Section1_2_2_2.r1222c30.body Rubi.Section1_2_2_2.r1222c30.result
      Rubi.Section1_2_2_2.r1222c30.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.r1222c30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, -, -, hd⟩ := hcs
  obtain ⟨c0, hq, hr, hf⟩ := quartic hd
  have hs : ∀ᶠ x in 𝓝 t, 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, m + -3 = k := h1.mono fun x h => by
    simpa using shift_r (-3) h
  have hA : ∀ᶠ x in 𝓝 t, √(a * c⁻¹) + -(√(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x) + x ^ 2 ≠ 0 ∧
      √(a * c⁻¹) + √(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x + x ^ 2 ≠ 0 := by
    filter_upwards [h2] with x h
    have h := ne_of id h
    rw [hf] at h
    exact mul_ne_zero_iff.1 (right_ne_zero_of_mul h)
  have r0 := (Real.sqrt_pos.2 hr).ne'
  refine ⟨⟨⟨⟨hs, ⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩,
    ⟨⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, hA.mono fun x h => Or.inl h.2⟩,
    ⟨hs, ⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩,
      ⟨⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, hA.mono fun x h => Or.inl h.1⟩, fun Φ
      i1 i2 => ⟨⟨⟨⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, Or.inl ⟨c0, r0⟩⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _).fun_neg).congr_deriv ?_
  obtain ⟨n1, n2⟩ := hA.self_of_nhds
  have t0 := ne_def h1.self_of_nhds
  have hp : PowerExt.real.pow t m = PowerExt.real.pow t (m + -3) * t ^ 3 :=
    PowerCalc.real.pow_eq (p := m + -3) 3 t0 (by push_cast; ring)
  rw [hp, hf]
  generalize √(2 * √(a * c⁻¹) + -(b * c⁻¹)) = r at *
  generalize √(a * c⁻¹) = q at *
  generalize PowerExt.real.pow t (m + -3) = W
  clear i1 i2 hf hA
  generalize hX : q + -(r * t) + t ^ 2 = X at *
  generalize hY : q + r * t + t ^ 2 = Y at *
  field_simp
  rw [← hX, ← hY]
  ring

/-- 1.2.2.2 #r1222c1: taking `x^2` out of the binomial. -/
theorem r1222c1_holdsF_real : Rubi.Section1_2_2_2.r1222c1.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_2.r1222c1.conditions
    Rubi.Section1_2_2_2.r1222c1.body Rubi.Section1_2_2_2.r1222c1.result
      Rubi.Section1_2_2_2.r1222c1.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.r1222c1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (Interp.real.toInt?_eq _ _).1 hk
  have hf : ∀ x : ℝ, b * x ^ 2 + c * x ^ 4 = x ^ 2 * (b + c * x ^ 2) := fun x => by ring
  have hdx := h1.mono fun x h => mul_ne_zero_iff.1 (ne_def h)
  have d0 := hdx.self_of_nhds.1
  have hn : ∀ᶠ x in 𝓝 t, b + c * x ^ 2 ≠ 0 := h2.mono fun x h =>
    right_ne_zero_of_mul (by rw [← hf]; exact ne_def h)
  refine ⟨⟨h1.mono fun x h => ?_, hn.mono fun x h => Or.inr ⟨h, k, rfl⟩⟩, fun Φ i =>
    ⟨⟨Or.inr ⟨d0, 2 * k, by push_cast; ring⟩, Or.inl ?_⟩, (i.const_mul _).congr_deriv ?_⟩⟩
  · simpa using shift_r (2 * k) h
  · exact pow_ne (Or.inr ⟨d0, 2 * k, by push_cast; ring⟩)
  have e2 : PowerExt.real.pow (d * t) (m + 2 * k) = PowerExt.real.pow (d * t) m * (d * t) ^ (2 * k)
    :=
    PowerCalc.real.pow_eq (2 * k) (ne_def h1.self_of_nhds) (by push_cast; ring)
  have e3 : PowerExt.real.pow d (2 * k) = d ^ (2 * k) := by
    have := zpow_r d (2 * k)
    push_cast at this
    exact this
  have t0 := hdx.self_of_nhds.2
  rw [e2, e3, zpow_r, zpow_r, hf, mul_zpow, mul_zpow, ← zpow_natCast t 2, ← zpow_mul]
  have := zpow_ne_zero (2 * k) d0
  field_simp
  push_cast
  ring

/-- 1.1.3.2 #5: taking `x^n` out of an integer power of the binomial. -/
theorem rubi1132r5_holdsF_real : Rubi.Section1_1_3_2.rubi1132r5.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_1_3_2.rubi1132r5.conditions
    Rubi.Section1_1_3_2.rubi1132r5.body Rubi.Section1_1_3_2.rubi1132r5.result
      Rubi.Section1_1_3_2.rubi1132r5.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_3_2.rubi1132r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [def_r, lt_r] at *
  obtain ⟨h1, h2, h3⟩ := hF
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (Interp.real.toInt?_eq _ _).1 hk
  have hi : ∀ᶠ x in 𝓝 t, (0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, -n = j) ∧
      PowerExt.real.pow x (-n) = (PowerExt.real.pow x n)⁻¹ := h2.mono fun x h => by
    simpa using mul_r (-1) h
  have he : ∀ᶠ x in 𝓝 t, a + b * PowerExt.real.pow x n =
      PowerExt.real.pow x n * (b + a * PowerExt.real.pow x (-n)) := by
    filter_upwards [h2, hi] with x h h'
    rw [h'.2]
    have := pow_ne h
    field_simp
    ring
  have ha := h1.and (h2.mono fun x h => mul_r k h)
  refine ⟨⟨ha.mono fun x h => (add_r h.1 h.2.1).1, hi.mono fun x h => h.1, ?_⟩,
    fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [h3, he] with x h h'
    rw [h'] at h
    exact Or.inr ⟨right_ne_zero_of_mul (ne_def h), k, rfl⟩
  rw [(add_r ha.self_of_nhds.1 ha.self_of_nhds.2.1).2, ha.self_of_nhds.2.2, zpow_r, zpow_r,
    he.self_of_nhds, mul_zpow]
  ring

end OSR.Rubi.Section1StatedFactoring
