module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section1_2_2_2
public import OSR.Rubi.Stated.Section1_2_2_3
public import OSR.Rubi.Stated.Section1_2_2_4

@[expose] public section

/-! # RUBI 1.2.2.2 to 1.2.2.4: rules with one quartic, mechanically stated

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`: factoring,
partial fractions and linear combinations of the new integrands. -/

namespace OSR.Rubi.Section1_2_2StatedQuartic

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

/-- 1.2.2.2 #28: the square root of the quartic is a product of two square roots. -/
theorem rubi1222r28_holdsF_real : Rubi.Section1_2_2_2.rubi1222r28.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_2.rubi1222r28.conditions
    Rubi.Section1_2_2_2.rubi1222r28.body Rubi.Section1_2_2_2.rubi1222r28.result
      Rubi.Section1_2_2_2.rubi1222r28.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.rubi1222r28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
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

/-- 1.2.2.2 #30: the integrand is a combination of the two integrands. -/
theorem rubi1222r30_holdsF_real : Rubi.Section1_2_2_2.rubi1222r30.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_2.rubi1222r30.conditions
    Rubi.Section1_2_2_2.rubi1222r30.body Rubi.Section1_2_2_2.rubi1222r30.result
      Rubi.Section1_2_2_2.rubi1222r30.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.rubi1222r30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, -, hc⟩ := hcs
  have c0 := hc.ne'
  refine ⟨⟨⟨h1, h2⟩, hd.le, h1, h2⟩, fun Φ i1 i2 => ⟨⟨hd.le, Or.inl c0⟩, ?_⟩⟩
  have s0 : √(a + b * t ^ 2 + c * t ^ 4) ≠ 0 := ne_of id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  field_simp
  ring

/-- 1.2.2.2 #29: the integrand is a combination of the two integrands. -/
theorem rubi1222r29_holdsF_real : Rubi.Section1_2_2_2.rubi1222r29.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_2.rubi1222r29.conditions
    Rubi.Section1_2_2_2.rubi1222r29.body Rubi.Section1_2_2_2.rubi1222r29.result
      Rubi.Section1_2_2_2.rubi1222r29.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.rubi1222r29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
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

/-- 1.2.2.2 #35: the integrand is a combination of the two integrands. -/
theorem rubi1222r35_holdsF_real : Rubi.Section1_2_2_2.rubi1222r35.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_2.rubi1222r35.conditions
    Rubi.Section1_2_2_2.rubi1222r35.body Rubi.Section1_2_2_2.rubi1222r35.result
      Rubi.Section1_2_2_2.rubi1222r35.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.rubi1222r35, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ha, hl⟩ := hcs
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

/-- 1.2.2.2 #23: the integrand is half the difference of the two integrands. -/
theorem rubi1222r23_holdsF_real : Rubi.Section1_2_2_2.rubi1222r23.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_2.rubi1222r23.conditions
    Rubi.Section1_2_2_2.rubi1222r23.body Rubi.Section1_2_2_2.rubi1222r23.result
      Rubi.Section1_2_2_2.rubi1222r23.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.rubi1222r23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  have h1 := hF
  obtain ⟨-, hl⟩ := hcs
  have c0 := right_ne_zero_of_mul hl.ne'
  have hr : 0 ≤ a * c⁻¹ := by
    have e : a * c⁻¹ = a * c * (c⁻¹) ^ 2 := by field_simp
    rw [e]
    positivity
  refine ⟨⟨⟨Or.inl c0, hr⟩, h1⟩, fun Φ i1 i2 => ?_⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  ring

/-- 1.2.2.4 #r1224c88: partial fractions in `x²`. -/
theorem r1224c88_holdsF_real : Rubi.Section1_2_2_4.r1224c88.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_4.r1224c88.conditions
    Rubi.Section1_2_2_4.r1224c88.body Rubi.Section1_2_2_4.r1224c88.result
      Rubi.Section1_2_2_4.r1224c88.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.r1224c88, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨⟨ha, hl⟩, hD⟩ := hcs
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
  refine ((i1.const_mul _).fun_neg.fun_add (i2.const_mul _)).congr_deriv ?_
  generalize √(a + c * t ^ 4) = S at *
  clear q2
  generalize √(c * a⁻¹) = q at *
  generalize hX : c * d ^ 2 + -(a * e ^ 2) = X at *
  field_simp
  linear_combination t ^ 2 * hX - d ^ 2 * t ^ 2 * hc

/-- 1.2.2.4 #r1224c87: partial fractions in `x²`. -/
theorem r1224c87_holdsF_real : Rubi.Section1_2_2_4.r1224c87.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_4.r1224c87.conditions
    Rubi.Section1_2_2_4.r1224c87.body Rubi.Section1_2_2_4.r1224c87.result
      Rubi.Section1_2_2_4.r1224c87.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.r1224c87, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ⟨ha, hl⟩, hD⟩ := hcs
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
  refine ((i1.const_mul _).fun_neg.fun_add (i2.const_mul _)).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  clear q2
  generalize √(c * a⁻¹) = q at *
  generalize hX : c * d ^ 2 + -(a * e ^ 2) = X at *
  field_simp
  linear_combination t ^ 2 * hX - d ^ 2 * t ^ 2 * hc

/-- 1.2.2.4 #90: partial fractions in `x²`. -/
theorem rubi1224r90_holdsF_real : Rubi.Section1_2_2_4.rubi1224r90.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_4.rubi1224r90.conditions
    Rubi.Section1_2_2_4.rubi1224r90.body Rubi.Section1_2_2_4.rubi1224r90.result
      Rubi.Section1_2_2_4.rubi1224r90.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r90, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, -, ⟨ha, hl⟩, hD⟩ := hcs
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
  refine ((i1.const_mul _).fun_neg.fun_add (i2.const_mul _)).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  clear q2
  generalize √(c * a⁻¹) = q at *
  generalize hX : c * d ^ 2 + -(a * e ^ 2) = X at *
  field_simp
  linear_combination t ^ 2 * hX - d ^ 2 * t ^ 2 * hc

/-- 1.2.2.4 #91: partial fractions in `x²`. -/
theorem rubi1224r91_holdsF_real : Rubi.Section1_2_2_4.rubi1224r91.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_4.rubi1224r91.conditions
    Rubi.Section1_2_2_4.rubi1224r91.body Rubi.Section1_2_2_4.rubi1224r91.result
      Rubi.Section1_2_2_4.rubi1224r91.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r91, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ⟨ha, hl⟩, hD⟩ := hcs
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
  refine ((i1.const_mul _).fun_neg.fun_add (i2.const_mul _)).congr_deriv ?_
  generalize √(a + c * t ^ 4) = S at *
  clear q2
  generalize √(c * a⁻¹) = q at *
  generalize hX : c * d ^ 2 + -(a * e ^ 2) = X at *
  field_simp
  linear_combination t ^ 2 * hX - d ^ 2 * t ^ 2 * hc

/-- 1.2.2.4 #93: partial fractions in `x²`, with `e = 2 d √(c / a)`. -/
theorem rubi1224r93_holdsF_real : Rubi.Section1_2_2_4.rubi1224r93.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_4.rubi1224r93.conditions
    Rubi.Section1_2_2_4.rubi1224r93.body Rubi.Section1_2_2_4.rubi1224r93.result
      Rubi.Section1_2_2_4.rubi1224r93.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r93, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨⟨ha, hl⟩, hD, -, hE⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, d + e * x ^ 2 ≠ 0 ∧ √(a + c * x ^ 4) ≠ 0 :=
    h2.mono fun x h => mul_ne_zero_iff.1 (ne_of (fun h => mul_ne_zero h.1 h.2) h)
  have a0 : a ≠ 0 := ne_of id ha
  have q2 := Real.sq_sqrt hl.le
  have hc : c = a * √(c * a⁻¹) ^ 2 := by
    rw [q2]
    field_simp
  have q0 : √(c * a⁻¹) ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have he : e = 2 * d * √(c * a⁻¹) := by
    have h : a * √(c * a⁻¹) * (e - 2 * d * √(c * a⁻¹)) = 0 := by
      linear_combination -hE + 2 * d * hc
    linarith [(mul_eq_zero.1 h).resolve_left (mul_ne_zero a0 q0)]
  have d0' : d ≠ 0 := by
    rintro rfl
    exact hD (by rw [he]; ring)
  have e0 : e ≠ 0 := by
    rw [he]
    positivity
  have e1 : e + -(d * √(c * a⁻¹)) ≠ 0 := by
    have h : e + -(d * √(c * a⁻¹)) = d * √(c * a⁻¹) := by
      linear_combination he
    rw [h]
    exact mul_ne_zero d0' q0
  refine ⟨⟨⟨⟨Or.inl a0, hl.le⟩, h1, hp.mono fun x h => Or.inl h.2⟩, ⟨Or.inl a0, hl.le⟩, h1, h2⟩,
    fun Φ i1 i2 => ⟨⟨⟨⟨Or.inl a0, hl.le⟩, Or.inl ⟨e0, q0⟩⟩, ⟨Or.inl a0, hl.le⟩,
      Or.inl ⟨e0, e1⟩⟩, ?_⟩⟩
  obtain ⟨d0, s0⟩ := hp.self_of_nhds
  refine ((i1.const_mul _).fun_neg.fun_add (i2.const_mul _)).congr_deriv ?_
  generalize √(a + c * t ^ 4) = S at *
  clear q2 hc
  generalize √(c * a⁻¹) = q at *
  have e2 : e + -(d * q) = d * q := by linear_combination he
  rw [e2]
  have e3 : d + e * t ^ 2 = d * (1 + 2 * q * t ^ 2) := by
    rw [he]
    ring
  rw [e3] at d0 ⊢
  have d1 := right_ne_zero_of_mul d0
  rw [he]
  generalize hY : 1 + 2 * q * t ^ 2 = Y at *
  field_simp
  rw [← hY]
  ring

/-- 1.2.2.4 #92: partial fractions in `x²`, with `e = 2 d √(c / a)`. -/
theorem rubi1224r92_holdsF_real : Rubi.Section1_2_2_4.rubi1224r92.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_4.rubi1224r92.conditions
    Rubi.Section1_2_2_4.rubi1224r92.body Rubi.Section1_2_2_4.rubi1224r92.result
      Rubi.Section1_2_2_4.rubi1224r92.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r92, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ⟨ha, hl⟩, hD, -, hE⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, d + e * x ^ 2 ≠ 0 ∧ √(a + b * x ^ 2 + c * x ^ 4) ≠ 0 :=
    h2.mono fun x h => mul_ne_zero_iff.1 (ne_of (fun h => mul_ne_zero h.1 h.2) h)
  have a0 : a ≠ 0 := ne_of id ha
  have q2 := Real.sq_sqrt hl.le
  have hc : c = a * √(c * a⁻¹) ^ 2 := by
    rw [q2]
    field_simp
  have q0 : √(c * a⁻¹) ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have he : e = 2 * d * √(c * a⁻¹) := by
    have h : a * √(c * a⁻¹) * (e - 2 * d * √(c * a⁻¹)) = 0 := by
      linear_combination -hE + 2 * d * hc
    linarith [(mul_eq_zero.1 h).resolve_left (mul_ne_zero a0 q0)]
  have d0' : d ≠ 0 := by
    rintro rfl
    exact hD (by rw [he]; ring)
  have e0 : e ≠ 0 := by
    rw [he]
    positivity
  have e1 : e + -(d * √(c * a⁻¹)) ≠ 0 := by
    have h : e + -(d * √(c * a⁻¹)) = d * √(c * a⁻¹) := by
      linear_combination he
    rw [h]
    exact mul_ne_zero d0' q0
  refine ⟨⟨⟨⟨Or.inl a0, hl.le⟩, h1, hp.mono fun x h => Or.inl h.2⟩, ⟨Or.inl a0, hl.le⟩, h1, h2⟩,
    fun Φ i1 i2 => ⟨⟨⟨⟨Or.inl a0, hl.le⟩, Or.inl ⟨e0, q0⟩⟩, ⟨Or.inl a0, hl.le⟩,
      Or.inl ⟨e0, e1⟩⟩, ?_⟩⟩
  obtain ⟨d0, s0⟩ := hp.self_of_nhds
  refine ((i1.const_mul _).fun_neg.fun_add (i2.const_mul _)).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  clear q2 hc
  generalize √(c * a⁻¹) = q at *
  have e2 : e + -(d * q) = d * q := by linear_combination he
  rw [e2]
  have e3 : d + e * t ^ 2 = d * (1 + 2 * q * t ^ 2) := by
    rw [he]
    ring
  rw [e3] at d0 ⊢
  have d1 := right_ne_zero_of_mul d0
  rw [he]
  generalize hY : 1 + 2 * q * t ^ 2 = Y at *
  field_simp
  rw [← hY]
  ring

/-- 1.2.2.4 #85: factoring the quartic over `ℝ`. -/
theorem rubi1224r85_holdsF_real : Rubi.Section1_2_2_4.rubi1224r85.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_4.rubi1224r85.conditions
    Rubi.Section1_2_2_4.rubi1224r85.body Rubi.Section1_2_2_4.rubi1224r85.result
      Rubi.Section1_2_2_4.rubi1224r85.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r85, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h0, h1⟩ := hF
  obtain ⟨hE, he, hl⟩ := hcs
  have hQ : ∀ᶠ x in 𝓝 t, a + c * x ^ 4 ≠ 0 := h1.mono fun x h => ne_of id h
  have e0 : e ≠ 0 := ne_of id he
  have c0 : c ≠ 0 := by
    rintro rfl
    have h : a = 0 := by
      have : a * e ^ 2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 e0)
    exact hQ.self_of_nhds (by rw [h]; ring)
  have hr : 0 ≤ 2 * c ^ 2 * d * e⁻¹ := by
    have h := mul_nonneg (mul_nonneg two_pos.le (sq_nonneg c)) hl.le
    linarith
  have q2 := Real.sq_sqrt hr
  generalize √(2 * c ^ 2 * d * e⁻¹) = q at *
  have hf : ∀ x : ℝ, c * (a + c * x ^ 4) = (c * d * e⁻¹ + -(q * x) + c * x ^ 2) *
    (c * d * e⁻¹ + q * x + c * x ^ 2) := by
    intro x
    have ha : a = c * (d * e⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [ha]
    linear_combination (x ^ 2) * q2
  have hAB : ∀ᶠ x in 𝓝 t, c * d * e⁻¹ + -(q * x) + c * x ^ 2 ≠ 0 ∧ c * d * e⁻¹ + q * x + c * x ^ 2
    ≠ 0 := by
    filter_upwards [hQ] with x h
    exact mul_ne_zero_iff.1 (by rw [← hf]; exact mul_ne_zero c0 h)
  refine ⟨⟨⟨h0, ⟨Or.inl e0, hr⟩, hAB.mono fun x h => Or.inl h.1⟩, h0, ⟨Or.inl e0, hr⟩,
    hAB.mono fun x h => Or.inl h.2⟩, fun Φ i1 i2 => ?_⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  obtain ⟨A0, B0⟩ := hAB.self_of_nhds
  have hi : (a + c * t ^ 4)⁻¹ = c * ((c * d * e⁻¹ + -(q * t) + c * t ^ 2) *
    (c * d * e⁻¹ + q * t + c * t ^ 2))⁻¹ := by
    rw [← hf]
    have := hQ.self_of_nhds
    field_simp
  rw [hi]
  have hk : d + e * t ^ 2 = e * ((c * d * e⁻¹ + -(q * t) + c * t ^ 2) +
    (c * d * e⁻¹ + q * t + c * t ^ 2)) / (2 * c) := by
    field_simp
    ring
  rw [hk]
  generalize c * d * e⁻¹ + -(q * t) + c * t ^ 2 = A at *
  generalize c * d * e⁻¹ + q * t + c * t ^ 2 = B at *
  generalize PowerExt.real.pow (f * t) m = W at *
  field_simp
  ring

/-- 1.2.2.4 #84: factoring the quartic over `ℝ`. -/
theorem rubi1224r84_holdsF_real : Rubi.Section1_2_2_4.rubi1224r84.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_4.rubi1224r84.conditions
    Rubi.Section1_2_2_4.rubi1224r84.body Rubi.Section1_2_2_4.rubi1224r84.result
      Rubi.Section1_2_2_4.rubi1224r84.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r84, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h0, h1⟩ := hF
  obtain ⟨-, hE, ⟨he, -⟩, -, hl⟩ := hcs
  have hQ : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 + c * x ^ 4 ≠ 0 := h1.mono fun x h => ne_of id h
  have e0 : e ≠ 0 := ne_of id he
  have c0 : c ≠ 0 := by
    rintro rfl
    simp at hl
  have hr := hl.le
  have q2 := Real.sq_sqrt hr
  generalize √(c * e⁻¹ * (2 * c * d + -(b * e))) = q at *
  have hf : ∀ x : ℝ, c * (a + b * x ^ 2 + c * x ^ 4) = (c * d * e⁻¹ + -(q * x) + c * x ^ 2) *
    (c * d * e⁻¹ + q * x + c * x ^ 2) := by
    intro x
    have ha : a = c * (d * e⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [ha]
    linear_combination (x ^ 2) * q2 - (c * b * x ^ 2) * mul_inv_cancel₀ e0
  have hAB : ∀ᶠ x in 𝓝 t, c * d * e⁻¹ + -(q * x) + c * x ^ 2 ≠ 0 ∧ c * d * e⁻¹ + q * x + c * x ^ 2
    ≠ 0 := by
    filter_upwards [hQ] with x h
    exact mul_ne_zero_iff.1 (by rw [← hf]; exact mul_ne_zero c0 h)
  refine ⟨⟨⟨h0, ⟨Or.inl e0, hr⟩, hAB.mono fun x h => Or.inl h.1⟩, h0, ⟨Or.inl e0, hr⟩,
    hAB.mono fun x h => Or.inl h.2⟩, fun Φ i1 i2 => ?_⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  obtain ⟨A0, B0⟩ := hAB.self_of_nhds
  have hi : (a + b * t ^ 2 + c * t ^ 4)⁻¹ = c * ((c * d * e⁻¹ + -(q * t) + c * t ^ 2) *
    (c * d * e⁻¹ + q * t + c * t ^ 2))⁻¹ := by
    rw [← hf]
    have := hQ.self_of_nhds
    field_simp
  rw [hi]
  have hk : d + e * t ^ 2 = e * ((c * d * e⁻¹ + -(q * t) + c * t ^ 2) +
    (c * d * e⁻¹ + q * t + c * t ^ 2)) / (2 * c) := by
    field_simp
    ring
  rw [hk]
  generalize c * d * e⁻¹ + -(q * t) + c * t ^ 2 = A at *
  generalize c * d * e⁻¹ + q * t + c * t ^ 2 = B at *
  generalize PowerExt.real.pow (f * t) m = W at *
  field_simp
  ring

/-- 1.2.2.3 #60: factoring the quartic over `ℝ`. -/
theorem rubi1223r60_holdsF_real : Rubi.Section1_2_2_3.rubi1223r60.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r60.conditions
    Rubi.Section1_2_2_3.rubi1223r60.body Rubi.Section1_2_2_3.rubi1223r60.result
      Rubi.Section1_2_2_3.rubi1223r60.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r60, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  have h1 := hF
  obtain ⟨-, hE, hl, -⟩ := hcs
  obtain ⟨he, hc, hr⟩ : (¬e = 0 ∨ (0 < e ∨ e ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) ∧
      (¬c = 0 ∨ (0 < c ∨ c ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) ∧ 0 ≤ 2 * d * e⁻¹ + -(b * c⁻¹) := by
    rcases hl with ⟨⟨h, h'⟩, h3⟩ | ⟨⟨h, h'⟩, h3 | h3⟩
    · exact ⟨h, h', h3.le⟩
    · exact ⟨h, h', h3.le⟩
    · exact ⟨h, h', h3.ge⟩
  have hQ : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 + c * x ^ 4 ≠ 0 := h1.mono fun x h => ne_of id h
  have e0 : e ≠ 0 := ne_of id he
  have c0 : c ≠ 0 := ne_of id hc
  have q2 := Real.sq_sqrt hr
  generalize √(2 * d * e⁻¹ + -(b * c⁻¹)) = q at *
  have hf : ∀ x : ℝ, a + b * x ^ 2 + c * x ^ 4 = c * ((d * e⁻¹ + q * x + x ^ 2) *
    (d * e⁻¹ + -(q * x) + x ^ 2)) := by
    intro x
    have ha : a = c * (d * e⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [ha]
    linear_combination (c * x ^ 2) * q2 - (b * x ^ 2) * mul_inv_cancel₀ c0
  have hAB : ∀ᶠ x in 𝓝 t, d * e⁻¹ + q * x + x ^ 2 ≠ 0 ∧ d * e⁻¹ + -(q * x) + x ^ 2 ≠ 0 := by
    filter_upwards [hQ] with x h
    rw [hf] at h
    exact mul_ne_zero_iff.1 (right_ne_zero_of_mul h)
  refine ⟨⟨⟨⟨Or.inl e0, ⟨Or.inl e0, Or.inl c0⟩, hr⟩, hAB.mono fun x h => Or.inl h.1⟩,
    ⟨Or.inl e0, ⟨Or.inl e0, Or.inl c0⟩, hr⟩, hAB.mono fun x h => Or.inl h.2⟩,
    fun Φ i1 i2 => ⟨Or.inl c0, ?_⟩⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  obtain ⟨A0, B0⟩ := hAB.self_of_nhds
  rw [hf]
  have hk : d + e * t ^ 2 = e * ((d * e⁻¹ + q * t + t ^ 2) + (d * e⁻¹ + -(q * t) + t ^ 2)) / (2) :=
    by
    field_simp
    ring
  rw [hk]
  generalize d * e⁻¹ + q * t + t ^ 2 = A at *
  generalize d * e⁻¹ + -(q * t) + t ^ 2 = B at *
  field_simp
  ring

end OSR.Rubi.Section1_2_2StatedQuartic
