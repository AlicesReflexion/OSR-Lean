module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section1_2_2_3

@[expose] public section

/-! # RUBI 1.2.2.3: `(d + e x²)^q (a + b x² + c x⁴)^p`, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in
`OSR/Rubi/Stated/Section1_2_2_3.lean`: factoring, partial fractions and linear combinations of the
new integrands. -/

namespace OSR.Rubi.Section1_2_2_3StatedQuartic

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

private theorem pos_of_root {u : ℝ} (h : √u ≠ 0) : 0 < u :=
  Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg u) h.symm)

/-- Two factors with a positive product and a positive sum are positive. -/
private theorem both_pos {p n : ℝ} (h : 0 < p * n) (hs : 0 < p + n) : 0 < p ∧ 0 < n := by
  rcases mul_pos_iff.1 h with h | h
  · exact h
  · linarith [h.1, h.2]

private theorem split_b {a b c x : ℝ} (hc : c < 0) (hd : 0 < b ^ 2 + -(4 * a * c))
    (h : 0 < a + b * x ^ 2 + c * x ^ 4) :
    0 < b + √(b ^ 2 + -(4 * a * c)) + 2 * c * x ^ 2 ∧
    0 < -b + √(b ^ 2 + -(4 * a * c)) + -(2 * c * x ^ 2) ∧
    √(b + √(b ^ 2 + -(4 * a * c)) + 2 * c * x ^ 2) *
      √(-b + √(b ^ 2 + -(4 * a * c)) + -(2 * c * x ^ 2)) =
      2 * √(-c) * √(a + b * x ^ 2 + c * x ^ 4) := by
  have hq := Real.sqrt_pos.2 hd
  have hq2 := Real.sq_sqrt hd.le
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  have e : (b + q + 2 * c * x ^ 2) * (-b + q + -(2 * c * x ^ 2)) =
      2 ^ 2 * (-c) * (a + b * x ^ 2 + c * x ^ 4) := by
    linear_combination hq2
  have hc' : 0 < -c := by linarith
  obtain ⟨h1, h2⟩ := both_pos (by rw [e]; positivity) (by linarith :
    0 < (b + q + 2 * c * x ^ 2) + (-b + q + -(2 * c * x ^ 2)))
  refine ⟨h1, h2, ?_⟩
  rw [← Real.sqrt_mul h1.le, e, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

private theorem split_r {a c x : ℝ} (hc : c < 0) (ha : 0 < a) (h : 0 < a + c * x ^ 4) :
    0 < √(-(a * c)) + c * x ^ 2 ∧ 0 < √(-(a * c)) + -(c * x ^ 2) ∧
    √(√(-(a * c)) + c * x ^ 2) * √(√(-(a * c)) + -(c * x ^ 2)) =
      √(-c) * √(a + c * x ^ 4) := by
  have hc' : 0 < -c := by linarith
  have hd : 0 < -(a * c) := by nlinarith
  have hq := Real.sqrt_pos.2 hd
  have hq2 := Real.sq_sqrt hd.le
  generalize √(-(a * c)) = q at *
  have e : (q + c * x ^ 2) * (q + -(c * x ^ 2)) = (-c) * (a + c * x ^ 4) := by
    linear_combination hq2
  obtain ⟨h1, h2⟩ := both_pos (by rw [e]; positivity) (by linarith :
    0 < (q + c * x ^ 2) + (q + -(c * x ^ 2)))
  refine ⟨h1, h2, ?_⟩
  rw [← Real.sqrt_mul h1.le, e, Real.sqrt_mul hc'.le]

/-- 1.2.2.3 #71: the square root of the quartic is a product of two square roots. -/
theorem rubi1223r71_holdsF_real : Rubi.Section1_2_2_3.rubi1223r71.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r71.conditions
    Rubi.Section1_2_2_3.rubi1223r71.body Rubi.Section1_2_2_3.rubi1223r71.result
      Rubi.Section1_2_2_3.rubi1223r71.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r71, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 + c * x ^ 4 :=
    h2.mono fun x h => pos_of_root (ne_of id h)
  have hs := hp.mono fun x h => split_b hc hd h
  have hr : (0 : ℝ) ≤ b ^ 2 + -(4 * a * c) := hd.le
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs] with x h
    exact Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  rw [he]
  field_simp

/-- 1.2.2.3 #72: the square root of the quartic is a product of two square roots. -/
theorem rubi1223r72_holdsF_real : Rubi.Section1_2_2_3.rubi1223r72.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r72.conditions
    Rubi.Section1_2_2_3.rubi1223r72.body Rubi.Section1_2_2_3.rubi1223r72.result
      Rubi.Section1_2_2_3.rubi1223r72.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r72, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨ha, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 4 :=
    h2.mono fun x h => pos_of_root (ne_of id h)
  have hs := hp.mono fun x h => split_r hc ha h
  have hr : (0 : ℝ) ≤ -(a * c) := by nlinarith
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs] with x h
    exact Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  rw [he]
  field_simp

/-- 1.2.2.3 #92: the square root of the quartic is a product of two square roots. -/
theorem rubi1223r92_holdsF_real : Rubi.Section1_2_2_3.rubi1223r92.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r92.conditions
    Rubi.Section1_2_2_3.rubi1223r92.body Rubi.Section1_2_2_3.rubi1223r92.result
      Rubi.Section1_2_2_3.rubi1223r92.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r92, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 + c * x ^ 4 :=
    h2.mono fun x h => pos_of_root (right_ne_zero_of_mul (ne_of (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => split_b hc hd h
  have hr : (0 : ℝ) ≤ b ^ 2 + -(4 * a * c) := hd.le
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (ne_of (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (ne_of (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

/-- 1.2.2.3 #93: the square root of the quartic is a product of two square roots. -/
theorem rubi1223r93_holdsF_real : Rubi.Section1_2_2_3.rubi1223r93.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r93.conditions
    Rubi.Section1_2_2_3.rubi1223r93.body Rubi.Section1_2_2_3.rubi1223r93.result
      Rubi.Section1_2_2_3.rubi1223r93.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r93, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨ha, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 4 :=
    h2.mono fun x h => pos_of_root (right_ne_zero_of_mul (ne_of (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => split_r hc ha h
  have hr : (0 : ℝ) ≤ -(a * c) := by nlinarith
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (ne_of (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (ne_of (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

/-- 1.2.2.3 #r1223c79: the square root of the quartic is a product of two square roots. -/
theorem r1223c79_holdsF_real : Rubi.Section1_2_2_3.r1223c79.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.r1223c79.conditions
    Rubi.Section1_2_2_3.r1223c79.body Rubi.Section1_2_2_3.r1223c79.result
      Rubi.Section1_2_2_3.r1223c79.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.r1223c79, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, -, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 + c * x ^ 4 :=
    h2.mono fun x h => pos_of_root (right_ne_zero_of_mul (ne_of (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => split_b hc hd h
  have hr : (0 : ℝ) ≤ b ^ 2 + -(4 * a * c) := hd.le
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (ne_of (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (ne_of (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

/-- 1.2.2.3 #r1223c80: the square root of the quartic is a product of two square roots. -/
theorem r1223c80_holdsF_real : Rubi.Section1_2_2_3.r1223c80.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.r1223c80.conditions
    Rubi.Section1_2_2_3.r1223c80.body Rubi.Section1_2_2_3.r1223c80.result
      Rubi.Section1_2_2_3.r1223c80.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.r1223c80, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ha, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 4 :=
    h2.mono fun x h => pos_of_root (right_ne_zero_of_mul (ne_of (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => split_r hc ha h
  have hr : (0 : ℝ) ≤ -(a * c) := by nlinarith
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (ne_of (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (ne_of (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

/-- 1.2.2.3 #74: the integrand is a combination of the two integrands. -/
theorem rubi1223r74_holdsF_real : Rubi.Section1_2_2_3.rubi1223r74.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r74.conditions
    Rubi.Section1_2_2_3.rubi1223r74.body Rubi.Section1_2_2_3.rubi1223r74.result
      Rubi.Section1_2_2_3.rubi1223r74.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r74, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ⟨ha, hl⟩, -⟩ := hcs
  have a0 : a ≠ 0 := ne_of id ha
  have q0 : √(c * a⁻¹) ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  refine ⟨⟨⟨h1, h2⟩, ⟨Or.inl a0, hl.le⟩, h1, h2⟩, fun Φ i1 i2 =>
    ⟨⟨⟨Or.inl a0, hl.le⟩, Or.inl q0⟩, ?_⟩⟩
  have s0 : √(a + b * t ^ 2 + c * t ^ 4) ≠ 0 := ne_of id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  generalize √(c * a⁻¹) = q at *
  field_simp
  ring

/-- 1.2.2.3 #87: the integrand is a combination of the two integrands. -/
theorem rubi1223r87_holdsF_real : Rubi.Section1_2_2_3.rubi1223r87.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r87.conditions
    Rubi.Section1_2_2_3.rubi1223r87.body Rubi.Section1_2_2_3.rubi1223r87.result
      Rubi.Section1_2_2_3.rubi1223r87.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r87, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ⟨ha, hl⟩, -⟩ := hcs
  have a0 : a ≠ 0 := ne_of id ha
  have q0 : √(c * a⁻¹) ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  refine ⟨⟨⟨h1, h2⟩, ⟨Or.inl a0, hl.le⟩, h1, h2⟩, fun Φ i1 i2 =>
    ⟨⟨⟨Or.inl a0, hl.le⟩, Or.inl q0⟩, ?_⟩⟩
  have s0 : √(a + b * t ^ 2 + c * t ^ 4) ≠ 0 := ne_of id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  generalize √(c * a⁻¹) = q at *
  field_simp
  ring

/-- 1.2.2.3 #88: the integrand is a combination of the two integrands. -/
theorem rubi1223r88_holdsF_real : Rubi.Section1_2_2_3.rubi1223r88.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r88.conditions
    Rubi.Section1_2_2_3.rubi1223r88.body Rubi.Section1_2_2_3.rubi1223r88.result
      Rubi.Section1_2_2_3.rubi1223r88.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r88, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨⟨ha, hl⟩, -⟩ := hcs
  have a0 : a ≠ 0 := ne_of id ha
  have q0 : √(c * a⁻¹) ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  refine ⟨⟨⟨h1, h2⟩, ⟨Or.inl a0, hl.le⟩, h1, h2⟩, fun Φ i1 i2 =>
    ⟨⟨⟨Or.inl a0, hl.le⟩, Or.inl q0⟩, ?_⟩⟩
  have s0 : √(a + c * t ^ 4) ≠ 0 := ne_of id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  generalize √(a + c * t ^ 4) = S at *
  generalize √(c * a⁻¹) = q at *
  field_simp
  ring

/-- 1.2.2.3 #89: the integrand is a combination of the two integrands. -/
theorem rubi1223r89_holdsF_real : Rubi.Section1_2_2_3.rubi1223r89.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r89.conditions
    Rubi.Section1_2_2_3.rubi1223r89.body Rubi.Section1_2_2_3.rubi1223r89.result
      Rubi.Section1_2_2_3.rubi1223r89.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r89, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨⟨ha, hl⟩, -⟩ := hcs
  have a0 : a ≠ 0 := ne_of id ha
  have q0 : √(-(c * a⁻¹)) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  refine ⟨⟨⟨h1, h2⟩, ⟨Or.inl a0, by linarith⟩, h1, h2⟩, fun Φ i1 i2 =>
    ⟨⟨⟨Or.inl a0, by linarith⟩, Or.inl q0⟩, ?_⟩⟩
  have s0 : √(a + c * t ^ 4) ≠ 0 := ne_of id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  generalize √(a + c * t ^ 4) = S at *
  generalize √(-(c * a⁻¹)) = q at *
  field_simp
  ring

/-- 1.2.2.3 #78: the integrand is a combination of the two integrands. -/
theorem rubi1223r78_holdsF_real : Rubi.Section1_2_2_3.rubi1223r78.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r78.conditions
    Rubi.Section1_2_2_3.rubi1223r78.body Rubi.Section1_2_2_3.rubi1223r78.result
      Rubi.Section1_2_2_3.rubi1223r78.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r78, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, -, hc, -⟩ := hcs
  have c0 := hc.ne'
  refine ⟨⟨⟨h1, h2⟩, hd.le, h1, h2⟩, fun Φ i1 i2 => ⟨⟨hd.le, Or.inl c0⟩, ?_⟩⟩
  have s0 : √(a + b * t ^ 2 + c * t ^ 4) ≠ 0 := ne_of id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  field_simp
  ring

/-- 1.2.2.3 #79: the integrand is a combination of the two integrands. -/
theorem rubi1223r79_holdsF_real : Rubi.Section1_2_2_3.rubi1223r79.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r79.conditions
    Rubi.Section1_2_2_3.rubi1223r79.body Rubi.Section1_2_2_3.rubi1223r79.result
      Rubi.Section1_2_2_3.rubi1223r79.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r79, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, hc, hd, -⟩ := hcs
  have c0 := hc.ne'
  refine ⟨⟨⟨h1, h2⟩, hd, h1, h2⟩, fun Φ i1 i2 => ⟨⟨hd, Or.inl c0⟩, ?_⟩⟩
  have s0 : √(a + c * t ^ 4) ≠ 0 := ne_of id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  generalize √(a + c * t ^ 4) = S at *
  generalize √(-(a * c)) = q at *
  field_simp
  ring

/-- 1.2.2.3 #80: linearity of the integral. -/
theorem rubi1223r80_holdsF_real : Rubi.Section1_2_2_3.rubi1223r80.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r80.conditions
    Rubi.Section1_2_2_3.rubi1223r80.body Rubi.Section1_2_2_3.rubi1223r80.result
      Rubi.Section1_2_2_3.rubi1223r80.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r80, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  refine ⟨⟨h1, h2⟩, fun Φ i1 i2 => ?_⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  ring

/-- 1.2.2.3 #96: partial fractions in `x²`. -/
theorem rubi1223r96_holdsF_real : Rubi.Section1_2_2_3.rubi1223r96.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r96.conditions
    Rubi.Section1_2_2_3.rubi1223r96.body Rubi.Section1_2_2_3.rubi1223r96.result
      Rubi.Section1_2_2_3.rubi1223r96.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r96, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, -, hD, ha, hl⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, d + e * x ^ 2 ≠ 0 ∧ √(a + b * x ^ 2 + c * x ^ 4) ≠ 0 :=
    h2.mono fun x h => mul_ne_zero_iff.1 (ne_of (fun h => mul_ne_zero h.1 h.2) h)
  have a0 : a ≠ 0 := ne_of id ha
  have q2 := Real.sq_sqrt hl.le
  have hc : c = a * √(c * a⁻¹) ^ 2 := by
    rw [q2]
    field_simp
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.2⟩, ⟨Or.inl a0, hl.le⟩, h1, h2⟩,
    fun Φ i1 i2 => ⟨⟨⟨Or.inl a0, hl.le⟩, Or.inl hD⟩, ?_⟩⟩
  obtain ⟨d0, s0⟩ := hp.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  clear q2
  generalize √(c * a⁻¹) = q at *
  field_simp
  linear_combination (d * e * t ^ 2) * hc

/-- 1.2.2.3 #97: partial fractions in `x²`. -/
theorem rubi1223r97_holdsF_real : Rubi.Section1_2_2_3.rubi1223r97.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r97.conditions
    Rubi.Section1_2_2_3.rubi1223r97.body Rubi.Section1_2_2_3.rubi1223r97.result
      Rubi.Section1_2_2_3.rubi1223r97.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r97, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, hD, ha, hl⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, d + e * x ^ 2 ≠ 0 ∧ √(a + c * x ^ 4) ≠ 0 :=
    h2.mono fun x h => mul_ne_zero_iff.1 (ne_of (fun h => mul_ne_zero h.1 h.2) h)
  have a0 : a ≠ 0 := ne_of id ha
  have q2 := Real.sq_sqrt hl.le
  have hc : c = a * √(c * a⁻¹) ^ 2 := by
    rw [q2]
    field_simp
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.2⟩, ⟨Or.inl a0, hl.le⟩, h1, h2⟩,
    fun Φ i1 i2 => ⟨⟨⟨Or.inl a0, hl.le⟩, Or.inl hD⟩, ?_⟩⟩
  obtain ⟨d0, s0⟩ := hp.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  generalize √(a + c * t ^ 4) = S at *
  clear q2
  generalize √(c * a⁻¹) = q at *
  field_simp
  linear_combination (d * e * t ^ 2) * hc

/-- 1.2.2.3 #r1223c82: partial fractions in `x²`. -/
theorem r1223c82_holdsF_real : Rubi.Section1_2_2_3.r1223c82.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.r1223c82.conditions
    Rubi.Section1_2_2_3.r1223c82.body Rubi.Section1_2_2_3.r1223c82.result
      Rubi.Section1_2_2_3.r1223c82.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.r1223c82, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hE, hl, -⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, d + e * x ^ 2 ≠ 0 ∧ √(a + c * x ^ 4) ≠ 0 :=
    h2.mono fun x h => mul_ne_zero_iff.1 (ne_of (fun h => mul_ne_zero h.1 h.2) h)
  have q2 := Real.sq_sqrt hl.le
  have c0 : c ≠ 0 := by
    rintro rfl
    simp at hl
  have hD : c * d + e * √(-(a * c)) ≠ 0 := by
    intro h
    apply hE
    refine (mul_eq_zero.1 (?_ : c * (c * d ^ 2 + a * e ^ 2) = 0)).resolve_left c0
    linear_combination (c * d - e * √(-(a * c))) * h + e ^ 2 * q2
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.2⟩, hl.le, h1, h2⟩,
    fun Φ i1 i2 => ⟨⟨hl.le, Or.inl hD⟩, ?_⟩⟩
  obtain ⟨d0, s0⟩ := hp.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  generalize √(a + c * t ^ 4) = S at *
  clear q2
  generalize √(-(a * c)) = q at *
  field_simp
  ring

/-- 1.2.2.3 #61: factoring `a + c x⁴` over `ℝ`. -/
theorem rubi1223r61_holdsF_real : Rubi.Section1_2_2_3.rubi1223r61.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r61.conditions
    Rubi.Section1_2_2_3.rubi1223r61.body Rubi.Section1_2_2_3.rubi1223r61.result
      Rubi.Section1_2_2_3.rubi1223r61.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r61, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  have h1 := hF
  obtain ⟨hE, hl⟩ := hcs
  have hQ : ∀ᶠ x in 𝓝 t, a + c * x ^ 4 ≠ 0 := h1.mono fun x h => ne_of id h
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at hl
  have hr : 0 < 2 * d * e⁻¹ := by
    have h := mul_pos_iff.1 (hl)
    have : 2 * d * e⁻¹ = 2 * (d * e) * (e⁻¹) ^ 2 := by
      field_simp
    rw [this]
    have : 0 < (e⁻¹) ^ 2 := by positivity
    have : 0 < d * e := by linarith
    positivity
  have q0 := (Real.sqrt_pos.2 hr).ne'
  have q2 := Real.sq_sqrt hr.le
  have hr' := hr.le
  generalize √(2 * d * e⁻¹) = q at *
  have hf : ∀ x : ℝ, a + c * x ^ 4 = c * ((d * e⁻¹ + q * x + x ^ 2) * (d * e⁻¹ + -(q * x) + x ^ 2)) := by
    intro x
    have ha : a = c * (d * e⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [ha]
    linear_combination (c * x ^ 2) * q2
  simp only [hf] at hQ
  have c0 : c ≠ 0 := left_ne_zero_of_mul hQ.self_of_nhds
  have hA := hQ.mono fun x h => left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have hB := hQ.mono fun x h => right_ne_zero_of_mul (right_ne_zero_of_mul h)
  refine ⟨⟨⟨⟨Or.inl e0, hr'⟩, hA.mono fun x h => Or.inl h⟩, ⟨Or.inl e0, hr'⟩,
    hB.mono fun x h => Or.inl h⟩, fun Φ i1 i2 => ⟨Or.inl c0, ?_⟩⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  have A0 := hA.self_of_nhds
  have B0 := hB.self_of_nhds
  rw [hf]
  have hde : d + e * t ^ 2 = e * (d * e⁻¹ + t ^ 2) := by field_simp
  have hk : d * e⁻¹ + t ^ 2 = ((d * e⁻¹ + q * t + t ^ 2) + (d * e⁻¹ + -(q * t) + t ^ 2)) / 2 := by
    ring
  rw [hde, hk]
  generalize d * e⁻¹ + q * t + t ^ 2 = A at *
  generalize d * e⁻¹ + -(q * t) + t ^ 2 = B at *
  field_simp
  ring

/-- 1.2.2.3 #64: factoring `a + c x⁴` over `ℝ`. -/
theorem rubi1223r64_holdsF_real : Rubi.Section1_2_2_3.rubi1223r64.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r64.conditions
    Rubi.Section1_2_2_3.rubi1223r64.body Rubi.Section1_2_2_3.rubi1223r64.result
      Rubi.Section1_2_2_3.rubi1223r64.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r64, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  have h1 := hF
  obtain ⟨hE, hl⟩ := hcs
  have hQ : ∀ᶠ x in 𝓝 t, a + c * x ^ 4 ≠ 0 := h1.mono fun x h => ne_of id h
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at hl
  have hr : 0 < -(2 * d * e⁻¹) := by
    have h := mul_pos_iff.1 ((by linarith : 0 < -d * e))
    have : -(2 * d * e⁻¹) = 2 * (-d * e) * (e⁻¹) ^ 2 := by
      field_simp
    rw [this]
    have : 0 < (e⁻¹) ^ 2 := by positivity
    have : 0 < -d * e := by linarith
    positivity
  have q0 := (Real.sqrt_pos.2 hr).ne'
  have q2 := Real.sq_sqrt hr.le
  have hr' := hr.le
  generalize √(-(2 * d * e⁻¹)) = q at *
  have hf : ∀ x : ℝ, a + c * x ^ 4 = c * ((d * e⁻¹ + q * x + -x ^ 2) *
    (d * e⁻¹ + -(q * x) + -x ^ 2)) := by
    intro x
    have ha : a = c * (d * e⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [ha]
    linear_combination (c * x ^ 2) * q2
  simp only [hf] at hQ
  have c0 : c ≠ 0 := left_ne_zero_of_mul hQ.self_of_nhds
  have hA := hQ.mono fun x h => left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have hB := hQ.mono fun x h => right_ne_zero_of_mul (right_ne_zero_of_mul h)
  refine ⟨⟨⟨⟨Or.inl e0, hr'⟩, hA.mono fun x h => Or.inl h⟩, ⟨Or.inl e0, hr'⟩,
    hB.mono fun x h => Or.inl h⟩, fun Φ i1 i2 => ⟨⟨⟨Or.inl e0, hr'⟩, Or.inl ⟨c0, q0⟩⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  have A0 := hA.self_of_nhds
  have B0 := hB.self_of_nhds
  rw [hf]
  have hde : d + e * t ^ 2 = e * (d * e⁻¹ + t ^ 2) := by field_simp
  have hk : d * e⁻¹ + t ^ 2 = ((q + -(2 * t)) * (d * e⁻¹ + -(q * t) + -t ^ 2) + (q + 2 * t) *
    (d * e⁻¹ + q * t + -t ^ 2)) / (2 * q) := by
    field_simp
    ring
  rw [hde, hk]
  generalize d * e⁻¹ + q * t + -t ^ 2 = A at *
  generalize d * e⁻¹ + -(q * t) + -t ^ 2 = B at *
  field_simp

/-- 1.2.2.3 #66: partial fractions in `x²`. -/
theorem rubi1223r66_holdsF_real : Rubi.Section1_2_2_3.rubi1223r66.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r66.conditions
    Rubi.Section1_2_2_3.rubi1223r66.body Rubi.Section1_2_2_3.rubi1223r66.result
      Rubi.Section1_2_2_3.rubi1223r66.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r66, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  have h1 := hF
  obtain ⟨-, hl⟩ := hcs
  have hQ : ∀ᶠ x in 𝓝 t, a + c * x ^ 4 ≠ 0 := h1.mono fun x h => ne_of id h
  have q0 := (Real.sqrt_pos.2 hl).ne'
  have q2 := Real.sq_sqrt hl.le
  have hl' := hl.le
  have c0 : c ≠ 0 := by
    rintro rfl
    simp at hl
  generalize √(-(a * c)) = q at *
  have hf : ∀ x : ℝ, c * (a + c * x ^ 4) = (-q + c * x ^ 2) * (q + c * x ^ 2) := by
    intro x
    linear_combination q2
  have hA : ∀ᶠ x in 𝓝 t, -q + c * x ^ 2 ≠ 0 ∧ q + c * x ^ 2 ≠ 0 := by
    filter_upwards [hQ] with x h
    exact mul_ne_zero_iff.1 (by rw [← hf]; exact mul_ne_zero c0 h)
  refine ⟨⟨⟨hl', hA.mono fun x h => Or.inl h.1⟩, hl', hA.mono fun x h => Or.inl h.2⟩,
    fun Φ i1 i2 => ⟨⟨hl', Or.inl q0⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  obtain ⟨A0, B0⟩ := hA.self_of_nhds
  have Q0 := hQ.self_of_nhds
  have e1 : (a + c * t ^ 4)⁻¹ = c * ((-q + c * t ^ 2) * (q + c * t ^ 2))⁻¹ := by
    rw [← hf]
    field_simp
  rw [e1]
  field_simp
  ring

/-- 1.2.2.3 #67: the integrand is a combination of the two integrands. -/
theorem rubi1223r67_holdsF_real : Rubi.Section1_2_2_3.rubi1223r67.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r67.conditions
    Rubi.Section1_2_2_3.rubi1223r67.body Rubi.Section1_2_2_3.rubi1223r67.result
      Rubi.Section1_2_2_3.rubi1223r67.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r67, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  have h1 := hF
  obtain ⟨-, -, hl⟩ := hcs
  have hQ : ∀ᶠ x in 𝓝 t, a + c * x ^ 4 ≠ 0 := h1.mono fun x h => ne_of id h
  have hr : 0 < a * c := by linarith
  have q2 := Real.sq_sqrt hr.le
  have hr' := hr.le
  have a0 := left_ne_zero_of_mul hr.ne'
  have c0 := right_ne_zero_of_mul hr.ne'
  refine ⟨⟨hr', h1⟩, fun Φ i1 i2 => ⟨⟨hr', Or.inl ⟨a0, c0⟩⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  have Q0 := hQ.self_of_nhds
  generalize √(a * c) = q at *
  generalize a + c * t ^ 4 = Q at *
  field_simp
  linear_combination (2 * d) * q2

end OSR.Rubi.Section1_2_2_3StatedQuartic
