module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section1_1_3_2
public import OSR.Rubi.Stated.Section4_7_4
public import OSR.Rubi.Stated.Section4_7_6
public import OSR.Rubi.Stated.Section7_3_7

@[expose] public section

/-! # RUBI 1.1.3.2, 4.7 and 7.3.7: assorted mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`: `artanh` as a
difference of logarithms, products of powers of sines and cosines, and quartic radicands. -/

namespace OSR.Rubi.Section1_4_7StatedProducts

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

private theorem artanh_log {w : ℝ} (h : Interp.real.fnDefined .arctanh w) :
    0 < 1 + w ∧ 0 < 1 + -w ∧
    Interp.real.fn .arctanh w = 2⁻¹ * Real.log (1 + w) + -(2⁻¹ * Real.log (1 + -w)) := by
  obtain ⟨h1, h2⟩ : -1 < w ∧ w < 1 := h
  have p1 : 0 < 1 + w := by linarith
  have p2 : 0 < 1 + -w := by linarith
  refine ⟨p1, p2, ?_⟩
  change Real.artanh w = _
  rw [Real.artanh_eq_half_log ⟨h1.le, h2.le⟩, sub_eq_add_neg, Real.log_div p1.ne' p2.ne']
  ring

/-- 7.3.7 #8: `artanh` is half the difference of two logarithms. -/
theorem rubi734r8_holdsF_real : Rubi.Section7_3_7.rubi734r8.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_7.rubi734r8.conditions
    Rubi.Section7_3_7.rubi734r8.body Rubi.Section7_3_7.rubi734r8.result
      Rubi.Section7_3_7.rubi734r8.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_7.rubi734r8, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
  simp only [K.pow_neg_one] at *
  simp only [def_r] at *
  obtain ⟨h1, h2⟩ := hF
  have hp := h2.mono fun x h => artanh_log h
  refine ⟨⟨⟨h1, hp.mono fun x h => h.1⟩, h1, hp.mono fun x h => h.2.1⟩, fun Φ i1 i2 => ?_⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _).fun_neg).congr_deriv ?_
  rw [hp.self_of_nhds.2.2]
  change _ * Real.log _ + -(_ * Real.log _) = _
  ring

/-- 7.3.7 #10: `artanh` is half the difference of two logarithms. -/
theorem rubi734r10_holdsF_real : Rubi.Section7_3_7.rubi734r10.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_7.rubi734r10.conditions
    Rubi.Section7_3_7.rubi734r10.body Rubi.Section7_3_7.rubi734r10.result
      Rubi.Section7_3_7.rubi734r10.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_7.rubi734r10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  simp only [def_r, lt_r] at *
  obtain ⟨h0, h1, h2⟩ := hF
  have hp := h2.mono fun x h => artanh_log h
  refine ⟨⟨⟨h0, h1, hp.mono fun x h => h.1⟩, h0, h1, hp.mono fun x h => h.2.1⟩, fun Φ i1 i2 => ?_⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _).fun_neg).congr_deriv ?_
  rw [hp.self_of_nhds.2.2]
  change _ * (_ * Real.log _) + -(_ * (_ * Real.log _)) = _
  ring

/-- 4.7.6 #14: `csc θ sec θ = 2 csc (2 θ)`. -/
theorem rubi476r14_holdsF_real : Rubi.Section4_7_6.rubi476r14.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section4_7_6.rubi476r14.conditions
    Rubi.Section4_7_6.rubi476r14.body Rubi.Section4_7_6.rubi476r14.result
      Rubi.Section4_7_6.rubi476r14.integrals
  intro env hcs t hF
  simp [Rubi.Section4_7_6.rubi476r14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [def_r] at *
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hF
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (Interp.real.toInt?_eq _ _).1 hk
  have hz : ∀ u : ℝ, PowerExt.real.pow u (k : ℝ) = u ^ k := fun u => Real.rpow_intCast u k
  have hs : ∀ x : ℝ, Real.sin (2 * a + 2 * b * x) =
      2 * Real.sin (a + b * x) * Real.cos (a + b * x) := by
    intro x
    rw [← Real.sin_two_mul]
    ring_nf
  have hn : ∀ᶠ x in 𝓝 t, Real.sin (2 * a + 2 * b * x) ≠ 0 := by
    filter_upwards [h2, h4] with x h h'
    rw [hs]
    exact mul_ne_zero (mul_ne_zero two_ne_zero h) h'
  refine ⟨⟨h1, hn, hn.mono fun x h => Or.inr ⟨one_div_ne_zero h, k, rfl⟩⟩,
    fun Φ i => ⟨Or.inl two_pos, (i.const_mul _).congr_deriv ?_⟩⟩
  have s0 : Real.sin (a + b * t) ≠ 0 := h2.self_of_nhds
  have c0 : Real.cos (a + b * t) ≠ 0 := h4.self_of_nhds
  change _ * (_ * PowerExt.real.pow (1 / Real.sin (2 * a + 2 * b * t)) (k : ℝ)) =
    _ * PowerExt.real.pow (1 / Real.sin (a + b * t)) (k : ℝ) *
      PowerExt.real.pow (1 / Real.cos (a + b * t)) (k : ℝ)
  have he : (1 / Real.sin (a + b * t)) ^ k * (1 / Real.cos (a + b * t)) ^ k =
      2 ^ k * (1 / Real.sin (2 * a + 2 * b * t)) ^ k := by
    rw [← mul_zpow, ← mul_zpow, hs]
    congr 1
    field_simp
  rw [hz, hz, hz, hz]
  linear_combination (-PowerExt.real.pow (c + d * t) m) * he

/-- 4.7.4 #10: the derivative of the stated result. -/
theorem rubi474r10_holdsF_real : Rubi.Section4_7_4.rubi474r10.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" Rubi.Section4_7_4.rubi474r10.conditions
    Rubi.Section4_7_4.rubi474r10.body Rubi.Section4_7_4.rubi474r10.result
  intro env hcs t hF
  simp [Rubi.Section4_7_4.rubi474r10, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [def_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hc, ⟨hb, hd⟩, hp, hm⟩ := hcs
  have b0 := ne_of id hb
  obtain rfl : d = 2 * b := by
    field_simp at hd
    linarith
  obtain rfl : c = 2 * a := by
    have h : b * (c - 2 * a) = 0 := by linear_combination hc
    linarith [(mul_eq_zero.1 h).resolve_left b0]
  have hV : ∀ᶠ x in 𝓝 t, 0 < g * Real.sin (2 * a + 2 * b * x) := by
    filter_upwards [h2] with x h
    rcases h with h | ⟨-, k, hk⟩
    · exact h
    · exact absurd ((Interp.real.toInt?_eq _ _).2 hk) (hp k)
  have v0 := hV.self_of_nhds
  have g0 : g ≠ 0 := left_ne_zero_of_mul v0.ne'
  have m0 : m ≠ 0 := by
    rintro rfl
    exact hp (-1) ((Interp.real.toInt?_eq _ _).2 (by push_cast; linarith))
  have hu := h1.self_of_nhds
  have u0 : e * Real.cos (a + b * t) ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have f0 := right_ne_zero_of_mul u0
  have e0 := left_ne_zero_of_mul u0
  have l1 : HasDerivAt (fun v => a + b * v) b t :=
    (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (mul_one b)
  have l2 : HasDerivAt (fun v => 2 * a + 2 * b * v) (2 * b) t :=
    (((hasDerivAt_id t).const_mul (2 * b)).const_add (2 * a)).congr_deriv (mul_one _)
  have d1 := PowerCalc.real.hasDerivAt_comp' (f := fun v => e * Real.cos (a + b * v)) hu
    (l1.cos.const_mul e)
  have d2 := PowerCalc.real.hasDerivAt_comp'
    (f := fun v => g * Real.sin (2 * a + 2 * b * v)) (p := p + 1) (Or.inl v0) (l2.sin.const_mul g)
  refine ⟨⟨⟨h1, hV.mono fun x h => Or.inl h⟩, Or.inl ⟨⟨b0, g0⟩, m0⟩⟩, ?_⟩
  refine ((d1.fun_mul d2).mul_const _).fun_neg.congr_deriv ?_
  rw [PowerCalc.real.pow_add_one p v0.ne']
  have hp' : p + 1 = -m / 2 := by linarith
  have hs : Real.sin (2 * a + 2 * b * t) = 2 * Real.sin (a + b * t) * Real.cos (a + b * t) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have hk : Real.cos (2 * a + 2 * b * t) = Real.cos (a + b * t) ^ 2 - Real.sin (a + b * t) ^ 2 := by
    rw [← Real.cos_two_mul']
    ring_nf
  have h1 := Real.sin_sq_add_cos_sq (a + b * t)
  rw [hp']
  change -((_ * PowerExt.real.pow (e * Real.cos (a + b * t)) m * _ / _ * _ + _) * _) =
    PowerExt.real.pow (e * Real.cos (a + b * t)) m *
      PowerExt.real.pow (g * Real.sin (2 * a + 2 * b * t)) p
  have hw := right_ne_zero_of_mul v0.ne'
  generalize PowerExt.real.pow (e * Real.cos (a + b * t)) m = A
  generalize PowerExt.real.pow (g * Real.sin (2 * a + 2 * b * t)) p = B
  rw [hs] at hw
  rw [hs, hk]
  have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have c0 := right_ne_zero_of_mul hw
  generalize Real.sin (a + b * t) = s at *
  generalize Real.cos (a + b * t) = k at *
  field_simp
  linear_combination A * B * h1

/-- 4.7.4 #11: the derivative of the stated result. -/
theorem rubi474r11_holdsF_real : Rubi.Section4_7_4.rubi474r11.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" Rubi.Section4_7_4.rubi474r11.conditions
    Rubi.Section4_7_4.rubi474r11.body Rubi.Section4_7_4.rubi474r11.result
  intro env hcs t hF
  simp [Rubi.Section4_7_4.rubi474r11, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [def_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hc, ⟨hb, hd⟩, hp, hm⟩ := hcs
  have b0 := ne_of id hb
  obtain rfl : d = 2 * b := by
    field_simp at hd
    linarith
  obtain rfl : c = 2 * a := by
    have h : b * (c - 2 * a) = 0 := by linear_combination hc
    linarith [(mul_eq_zero.1 h).resolve_left b0]
  have hV : ∀ᶠ x in 𝓝 t, 0 < g * Real.sin (2 * a + 2 * b * x) := by
    filter_upwards [h2] with x h
    rcases h with h | ⟨-, k, hk⟩
    · exact h
    · exact absurd ((Interp.real.toInt?_eq _ _).2 hk) (hp k)
  have v0 := hV.self_of_nhds
  have g0 : g ≠ 0 := left_ne_zero_of_mul v0.ne'
  have m0 : m ≠ 0 := by
    rintro rfl
    exact hp (-1) ((Interp.real.toInt?_eq _ _).2 (by push_cast; linarith))
  have hu := h1.self_of_nhds
  have u0 : e * Real.sin (a + b * t) ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have f0 := right_ne_zero_of_mul u0
  have e0 := left_ne_zero_of_mul u0
  have l1 : HasDerivAt (fun v => a + b * v) b t :=
    (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (mul_one b)
  have l2 : HasDerivAt (fun v => 2 * a + 2 * b * v) (2 * b) t :=
    (((hasDerivAt_id t).const_mul (2 * b)).const_add (2 * a)).congr_deriv (mul_one _)
  have d1 := PowerCalc.real.hasDerivAt_comp' (f := fun v => e * Real.sin (a + b * v)) hu
    (l1.sin.const_mul e)
  have d2 := PowerCalc.real.hasDerivAt_comp'
    (f := fun v => g * Real.sin (2 * a + 2 * b * v)) (p := p + 1) (Or.inl v0) (l2.sin.const_mul g)
  refine ⟨⟨⟨h1, hV.mono fun x h => Or.inl h⟩, Or.inl ⟨⟨b0, g0⟩, m0⟩⟩, ?_⟩
  refine ((d1.fun_mul d2).mul_const _).congr_deriv ?_
  rw [PowerCalc.real.pow_add_one p v0.ne']
  have hp' : p + 1 = -m / 2 := by linarith
  have hs : Real.sin (2 * a + 2 * b * t) = 2 * Real.sin (a + b * t) * Real.cos (a + b * t) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have hk : Real.cos (2 * a + 2 * b * t) = Real.cos (a + b * t) ^ 2 - Real.sin (a + b * t) ^ 2 := by
    rw [← Real.cos_two_mul']
    ring_nf
  have h1 := Real.sin_sq_add_cos_sq (a + b * t)
  rw [hp']
  change (_ * PowerExt.real.pow (e * Real.sin (a + b * t)) m * _ / _ * _ + _) * _ =
    PowerExt.real.pow (e * Real.sin (a + b * t)) m *
      PowerExt.real.pow (g * Real.sin (2 * a + 2 * b * t)) p
  have hw := right_ne_zero_of_mul v0.ne'
  generalize PowerExt.real.pow (e * Real.sin (a + b * t)) m = A
  generalize PowerExt.real.pow (g * Real.sin (2 * a + 2 * b * t)) p = B
  rw [hs] at hw
  rw [hs, hk]
  have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have c0 := right_ne_zero_of_mul hw
  generalize Real.sin (a + b * t) = s at *
  generalize Real.cos (a + b * t) = k at *
  field_simp
  linear_combination A * B * h1

/-- 1.1.3.2 #96: the integrand is a linear combination of the two integrands. -/
theorem rubi1132r96_holdsF_real : Rubi.Section1_1_3_2.rubi1132r96.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_1_3_2.rubi1132r96.conditions
    Rubi.Section1_1_3_2.rubi1132r96.body Rubi.Section1_1_3_2.rubi1132r96.result
      Rubi.Section1_1_3_2.rubi1132r96.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_3_2.rubi1132r96, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨ha, hl⟩ := hcs
  have q0 := (Real.sqrt_pos.2 hl).ne'
  have s0 := ne_of id h2.self_of_nhds
  refine ⟨⟨⟨h1, h2⟩, ⟨ha, hl.le⟩, h1, h2⟩, fun Φ i1 i2 => ⟨⟨⟨ha, hl.le⟩, Or.inl q0⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _).fun_neg).congr_deriv ?_
  generalize √(b * a⁻¹) = q at *
  generalize √(a + b * t ^ 4) = S at *
  field_simp
  ring

/-- 1.1.3.2 #97: the integrand is a linear combination of the two integrands. -/
theorem rubi1132r97_holdsF_real : Rubi.Section1_1_3_2.rubi1132r97.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_1_3_2.rubi1132r97.conditions
    Rubi.Section1_1_3_2.rubi1132r97.body Rubi.Section1_1_3_2.rubi1132r97.result
      Rubi.Section1_1_3_2.rubi1132r97.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_3_2.rubi1132r97, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hm, hb⟩ := hcs
  have ha : ¬a = 0 ∨ (0 < a ∨ a ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) := Or.inl hm.ne
  have hl : 0 < -(b * a⁻¹) := neg_pos.2 (mul_neg_of_pos_of_neg hb (inv_lt_zero.2 hm))
  have q0 := (Real.sqrt_pos.2 hl).ne'
  have s0 := ne_of id h2.self_of_nhds
  refine ⟨⟨⟨h1, h2⟩, ⟨ha, hl.le⟩, h1, h2⟩, fun Φ i1 i2 => ⟨⟨⟨ha, hl.le⟩, Or.inl q0⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _).fun_neg).congr_deriv ?_
  generalize √(-(b * a⁻¹)) = q at *
  generalize √(a + b * t ^ 4) = S at *
  field_simp
  ring

/-- 1.1.3.2 #98: the integrand is a linear combination of the two integrands. -/
theorem rubi1132r98_holdsF_real : Rubi.Section1_1_3_2.rubi1132r98.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_1_3_2.rubi1132r98.conditions
    Rubi.Section1_1_3_2.rubi1132r98.body Rubi.Section1_1_3_2.rubi1132r98.result
      Rubi.Section1_1_3_2.rubi1132r98.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_3_2.rubi1132r98, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨ha, hl'⟩ := hcs
  have hl : 0 < -(b * a⁻¹) := neg_pos.2 hl'
  have q0 := (Real.sqrt_pos.2 hl).ne'
  have s0 := ne_of id h2.self_of_nhds
  refine ⟨⟨⟨h1, h2⟩, ⟨ha, hl.le⟩, h1, h2⟩, fun Φ i1 i2 => ⟨⟨⟨ha, hl.le⟩, Or.inl q0⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_neg.fun_add (i2.const_mul _)).congr_deriv ?_
  generalize √(-(b * a⁻¹)) = q at *
  generalize √(a + b * t ^ 4) = S at *
  field_simp
  ring

end OSR.Rubi.Section1_4_7StatedProducts
