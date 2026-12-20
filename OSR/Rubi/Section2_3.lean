module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp49ExpSplit
public import OSR.IntegrationNum1.Exponential
public import OSR.IntegrationRec117
public import OSR.IntegrationRec14
public import OSR.IntegrationRec29
public import OSR.IntegrationRec3
public import OSR.IntegrationRec5
public import OSR.IntegrationRec6

@[expose] public section

/-! # RUBI §2.3: miscellaneous exponentials

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. Rubi
  4.16.1 numbers. -/

namespace OSR.Rubi.Section2_3

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] IntegrationRec14.rubi23r32 IntegrationRec14.rubi23r33
  IntegrationRec3.rubi23r11
  IntegrationRec6.rubi23r23 IntegrationRec5.rubi23r24 IntegrationRec6.rubi23r26
  IntegrationRec6.rubi23r35 IntegrationRec29.rubi23r37 IntegrationRec14.rubi23r54
  Lp49ExpSplit.rule

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-! ### Powers `F^q` as a function of the exponent -/

private theorem real_expo (F : ℝ) (h : Interp.real.lt 0 F) : Interp.real.lnDefined F ∧
    ∀ p, PowerExt.real.powDefined F p ∧ HasDerivAt (fun q => PowerExt.real.pow F q)
      (PowerExt.real.pow F p * Interp.real.ln F) p :=
  have h' : 0 < F := h
  ⟨h', fun p => ⟨Or.inl h', (Real.hasStrictDerivAt_const_rpow h' p).hasDerivAt⟩⟩

private theorem complex_expo (F : ℂ) (h : Interp.complex.lt 0 F) :
    Interp.complex.lnDefined F ∧
    ∀ p, PowerExt.complex.powDefined F p ∧ HasDerivAt (fun q => PowerExt.complex.pow F q)
      (PowerExt.complex.pow F p * Interp.complex.ln F) p := by
  obtain ⟨-, -, h⟩ := h
  have hs : F ∈ Complex.slitPlane := Or.inl (by simpa using h)
  have h0 := Complex.slitPlane_ne_zero hs
  exact ⟨h0, fun p => ⟨Or.inl hs, (Complex.hasStrictDerivAt_const_cpow (Or.inl h0)).hasDerivAt⟩⟩

/-- If `F^(q v)` is defined near `t`, either `F^p` is defined for every `p`, or `q` takes
integer values near `t` and is constant there. -/
private theorem real_rigid (F : ℝ) (q : ℝ → ℝ) (t : ℝ) (hq : ContinuousAt q t)
    (h : ∀ᶠ v in 𝓝 t, PowerExt.real.powDefined F (q v)) :
    (Interp.real.lnDefined F ∧ ∀ p, PowerExt.real.powDefined F p) ∨ ∀ᶠ v in 𝓝 t, q v = q t := by
  by_cases hF : 0 < F
  · exact Or.inl ⟨hF, fun p => Or.inl hF⟩
  have hi : ∀ᶠ v in 𝓝 t, ∃ k : ℤ, q v = k := h.mono fun v hv => (hv.resolve_left hF).2
  obtain ⟨k₀, h0⟩ := hi.self_of_nhds
  refine Or.inr ?_
  filter_upwards [hi, hq.eventually (Metric.ball_mem_nhds (q t) one_pos)] with v ⟨k, hk⟩ hb
  change dist (q v) (q t) < 1 at hb
  rw [hk, h0, Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at hb
  have hb' : |k - k₀| < 1 := by exact_mod_cast hb
  rw [hk, h0, sub_eq_zero.1 (Int.abs_lt_one_iff.1 hb')]

private theorem complex_rigid (F : ℂ) (q : ℂ → ℂ) (t : ℂ) (hq : ContinuousAt q t)
    (h : ∀ᶠ v in 𝓝 t, PowerExt.complex.powDefined F (q v)) :
    (Interp.complex.lnDefined F ∧ ∀ p, PowerExt.complex.powDefined F p) ∨
      ∀ᶠ v in 𝓝 t, q v = q t := by
  by_cases hF : F ∈ Complex.slitPlane
  · exact Or.inl ⟨Complex.slitPlane_ne_zero hF, fun p => Or.inl hF⟩
  have hi : ∀ᶠ v in 𝓝 t, ∃ k : ℤ, q v = k := h.mono fun v hv => (hv.resolve_left hF).2
  obtain ⟨k₀, h0⟩ := hi.self_of_nhds
  refine Or.inr ?_
  filter_upwards [hi, hq.eventually (Metric.ball_mem_nhds (q t) one_pos)] with v ⟨k, hk⟩ hb
  change dist (q v) (q t) < 1 at hb
  rw [hk, h0, Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast,
    ← Int.cast_abs] at hb
  have hb' : |k - k₀| < 1 := by exact_mod_cast hb
  rw [hk, h0, sub_eq_zero.1 (Int.abs_lt_one_iff.1 hb')]

private theorem real_laws (F : ℝ) : (Interp.real.lnDefined F →
    F ≠ 0 ∧ (∀ p, PowerExt.real.pow F p ≠ 0) ∧
    (∀ (s : ℝ) (k : ℤ), PowerExt.real.pow F (s * k) = PowerExt.real.pow F s ^ k) ∧
    ∀ G, Interp.real.lnDefined G → ∀ p q r, q * Interp.real.ln G = r * Interp.real.ln F →
      PowerExt.real.pow G (p + q) = PowerExt.real.pow G p * PowerExt.real.pow F r) ∧
    ∀ p, PowerExt.real.powDefined F p → PowerExt.real.powDefined F (-p) := by
  refine ⟨fun h => ?_, fun p h => h.imp id fun ⟨h0, k, hk⟩ => ⟨h0, -k, by rw [hk]; push_cast; rfl⟩⟩
  have h' : 0 < F := h
  refine ⟨h'.ne', fun p => (Real.rpow_pos_of_pos h' p).ne', fun s k => ?_, fun G hG p q r e => ?_⟩
  · change F ^ (s * k) = (F ^ s) ^ k
    rw [Real.rpow_mul h'.le, Real.rpow_intCast]
  · have hG' : 0 < G := hG
    have e' : q * Real.log G = r * Real.log F := e
    change G ^ (p + q) = G ^ p * F ^ r
    rw [Real.rpow_def_of_pos hG', Real.rpow_def_of_pos hG', Real.rpow_def_of_pos h',
      ← Real.exp_add]
    congr 1
    linear_combination e'

private theorem complex_laws (F : ℂ) : (Interp.complex.lnDefined F →
    F ≠ 0 ∧ (∀ p, PowerExt.complex.pow F p ≠ 0) ∧
    (∀ (s : ℂ) (k : ℤ), PowerExt.complex.pow F (s * k) = PowerExt.complex.pow F s ^ k) ∧
    ∀ G, Interp.complex.lnDefined G → ∀ p q r,
      q * Interp.complex.ln G = r * Interp.complex.ln F →
        PowerExt.complex.pow G (p + q) = PowerExt.complex.pow G p * PowerExt.complex.pow F r) ∧
    ∀ p, PowerExt.complex.powDefined F p → PowerExt.complex.powDefined F (-p) := by
  refine ⟨fun h => ?_, fun p h => h.imp id fun ⟨h0, k, hk⟩ => ⟨h0, -k, by rw [hk]; push_cast; rfl⟩⟩
  have h' : F ≠ 0 := h
  refine ⟨h', fun p => ?_, fun s k => ?_, fun G hG p q r e => ?_⟩
  · change F ^ p ≠ 0
    rw [Complex.cpow_def_of_ne_zero h']
    exact Complex.exp_ne_zero _
  · change F ^ (s * k) = (F ^ s) ^ k
    rw [Complex.cpow_def_of_ne_zero h', Complex.cpow_def_of_ne_zero h', ← Complex.exp_int_mul]
    congr 1
    ring
  · have hG' : G ≠ 0 := hG
    have e' : q * Complex.log G = r * Complex.log F := e
    change G ^ (p + q) = G ^ p * F ^ r
    rw [Complex.cpow_def_of_ne_zero hG', Complex.cpow_def_of_ne_zero hG',
      Complex.cpow_def_of_ne_zero h', ← Complex.exp_add]
    congr 1
    linear_combination e'

/-- The derivative of `F^(g v)`. -/
private theorem hasDerivAt_expo {I : Interp 𝕜} {P : PowerExt I} {F L g' t : 𝕜} {g : 𝕜 → 𝕜}
    (h : ∀ p, P.powDefined F p ∧ HasDerivAt (fun q => P.pow F q) (P.pow F p * L) p)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun v => P.pow F (g v)) (P.pow F (g t) * L * g') t :=
  (h (g t)).2.comp t hg

/-- A linear function. -/
private theorem hasDerivAt_linear (a b t : 𝕜) : HasDerivAt (fun v => a + b * v) b t :=
  (((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b)

private theorem hasDerivAt_square (c d t : 𝕜) :
    HasDerivAt (fun v => (c + d * v) ^ 2) (2 * (c + d * t) * d) t :=
  ((hasDerivAt_linear c d t).pow 2).congr_deriv (by norm_num)

variable [CharZero 𝕜]

/-- `a + b v + c v^2` is not constant near a point unless `c = 0`. -/
private theorem quadratic_rigid {a b c t s : 𝕜}
    (h : ∀ᶠ v in 𝓝 t, a + b * v + c * v ^ 2 = s) : c = 0 := by
  have h1 : ∀ᶠ v in 𝓝 t, b + 2 * c * v = 0 := h.eventually_nhds.mono fun v hv =>
    ((((hasDerivAt_linear a b v).add ((hasDerivAt_pow 2 v).const_mul c)).congr_deriv
      (by norm_num; ring)).unique ((hasDerivAt_const v s).congr_of_eventuallyEq hv))
  have h2 := (hasDerivAt_linear b (2 * c) t).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq
    h1)
  simpa using h2

omit [CharZero 𝕜] in
/-- #32: `(a + b x) / (c + d x)` is constant when `b c = a d`. -/
private theorem rubi23r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi23r32Nondeg.conditions
      IntegrationNum1.rubi23r32Nondeg.body
      IntegrationNum1.rubi23r32Nondeg.result IntegrationNum1.rubi23r32Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi23r32Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hr, hd⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_of_closed_neg_one h
  have e1 (x : 𝕜) (h : c + d * x ≠ 0) :
      e + f * (a + b * x) * (c + d * x)⁻¹ = e + f * b * d⁻¹ := by
    have h2 : (a + b * x) * (c + d * x)⁻¹ = b * d⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h hd]
      linear_combination -hr
    rw [mul_assoc, h2, mul_assoc]
  have hC0 := ne t hC.self_of_nhds
  have hU0 := hU.self_of_nhds
  rw [e1 t hC0] at hU0 ⊢
  refine ⟨hX, fun Φ h1 => ⟨⟨Or.inl hd, hU0⟩, ?_⟩⟩
  exact (h1.const_mul _).congr_deriv (mul_comm _ _)

theorem rubi23r32Nondeg_holdsF_real : IntegrationNum1.rubi23r32Nondeg.HoldsF .real :=
  rubi23r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi23r32Nondeg_holdsF_complex : IntegrationNum1.rubi23r32Nondeg.HoldsF .complex :=
  rubi23r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #33: `(a + b x) / (c + d x) = b / d - (b c - a d) / (d (c + d x))`. -/
private theorem rubi23r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi23r33Nondeg.conditions
      IntegrationNum1.rubi23r33Nondeg.body
      IntegrationNum1.rubi23r33Nondeg.result IntegrationNum1.rubi23r33Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi23r33Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, hd⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_of_closed_neg_one h
  have e1 (x : 𝕜) (h : c + d * x ≠ 0) : e + f * (a + b * x) * (c + d * x)⁻¹ =
      (d * e + b * f) * d⁻¹ + -(f * (b * c + -(a * d)) * (d * (c + d * x))⁻¹) := by
    generalize hz : c + d * x = z at *
    field_simp
    subst hz
    ring
  refine ⟨⟨hX, ⟨Or.inl hd, hC.mono fun x h => Or.inl ⟨hd, ne x h⟩⟩,
    (hC.and hU).mono fun x h => e1 x (ne x h.1) ▸ h.2⟩, fun Φ h1 => ?_⟩
  rw [e1 t (ne t hC.self_of_nhds)]
  exact h1

theorem rubi23r33Nondeg_holdsF_real : IntegrationNum1.rubi23r33Nondeg.HoldsF .real :=
  rubi23r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi23r33Nondeg_holdsF_complex : IntegrationNum1.rubi23r33Nondeg.HoldsF .complex :=
  rubi23r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #11: integration by parts for `F^(a + b (c + d x)^n)`. -/
private theorem rubi23r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    AntiderivRecHoldsF I P "x" IntegrationRec117.rubi23r11Nondeg.conditions
      IntegrationRec117.rubi23r11Nondeg.body
      IntegrationRec117.rubi23r11Nondeg.result IntegrationRec117.rubi23r11Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec117.rubi23r11Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, hd, hF0⟩ := hcs
  obtain ⟨hC, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  refine ⟨⟨hC, hU⟩, fun Φ h1 => ⟨⟨⟨⟨hC, hU⟩, Or.inl hd⟩, hL⟩, ?_⟩⟩
  refine ((((hasDerivAt_linear c d t).mul (hasDerivAt_expo hD
    (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  generalize P.pow F _ = U
  generalize P.pow (c + d * t) n = V
  generalize c + d * t = z at hC0 ⊢
  field_simp
  ring

theorem rubi23r11Nondeg_holdsF_real : IntegrationRec117.rubi23r11Nondeg.HoldsF .real :=
  rubi23r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_expo

theorem rubi23r11Nondeg_holdsF_complex : IntegrationRec117.rubi23r11Nondeg.HoldsF .complex :=
  rubi23r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_expo

omit [CharZero 𝕜] in
/-- #23: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^2)`. -/
private theorem rubi23r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    AntiderivRecHoldsF I P "x" IntegrationRec117.rubi23r23Nondeg.conditions
      IntegrationRec117.rubi23r23Nondeg.body
      IntegrationRec117.rubi23r23Nondeg.result IntegrationRec117.rubi23r23Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec117.rubi23r23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, ⟨hm, hf⟩, -, hF0⟩ := hcs
  obtain ⟨hX, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hf0 : f ≠ 0 := fun h => hf (by rw [h]; ring)
  refine ⟨⟨⟨hXi, hU⟩, hX.mono fun x h => K.defined_add_two h, hU⟩, fun Φ h1 h2 =>
    ⟨⟨⟨⟨hXi, hU⟩, Or.inl ⟨hm, hf⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine hXi.self_of_nhds).const_mul f).mul (hasDerivAt_expo hD
    (((hasDerivAt_square c d t).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _)).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_two m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize hz : e + f * t = z at hX0 ⊢
  field_simp
  subst hz
  push_cast
  ring

theorem rubi23r23Nondeg_holdsF_real : IntegrationRec117.rubi23r23Nondeg.HoldsF .real :=
  rubi23r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_expo

theorem rubi23r23Nondeg_holdsF_complex : IntegrationRec117.rubi23r23Nondeg.HoldsF .complex :=
  rubi23r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_expo

omit [CharZero 𝕜] in
/-- #24: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^n)`. -/
private theorem rubi23r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    AntiderivRecHoldsF I P "x" IntegrationRec117.rubi23r24Nondeg.conditions
      IntegrationRec117.rubi23r24Nondeg.body
      IntegrationRec117.rubi23r24Nondeg.result IntegrationRec117.rubi23r24Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec117.rubi23r24Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, -, ⟨hf, hm⟩, hF0⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hC.mono fun x h => K.defined_add_neg_one h⟩, hC, hU⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl ⟨hf, hm⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine hXi.self_of_nhds).mul (hasDerivAt_expo hD
    (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_neg_one n hC0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize P.pow (c + d * t) n = W
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

theorem rubi23r24Nondeg_holdsF_real : IntegrationRec117.rubi23r24Nondeg.HoldsF .real :=
  rubi23r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_expo

theorem rubi23r24Nondeg_holdsF_complex : IntegrationRec117.rubi23r24Nondeg.HoldsF .complex :=
  rubi23r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_expo

omit [CharZero 𝕜] in
/-- #26: raising the exponent of `e + f x` beside `F^(a + b / (c + d x))`. -/
private theorem rubi23r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    AntiderivRecHoldsF I P "x" IntegrationRec117.rubi23r26Nondeg.conditions
      IntegrationRec117.rubi23r26Nondeg.body
      IntegrationRec117.rubi23r26Nondeg.result IntegrationRec117.rubi23r26Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec117.rubi23r26Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨hf, hm⟩, hF0⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_of_closed_neg_one h
  have hC0 := ne t hC.self_of_nhds
  refine ⟨⟨⟨hXi, hC, hU⟩, hC.mono fun x h => Or.inl (pow_ne_zero 2 (ne x h))⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl ⟨hf, hm⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine hXi.self_of_nhds).mul (hasDerivAt_expo hD
    ((((hasDerivAt_linear c d t).inv hC0).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

theorem rubi23r26Nondeg_holdsF_real : IntegrationRec117.rubi23r26Nondeg.HoldsF .real :=
  rubi23r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_expo

theorem rubi23r26Nondeg_holdsF_complex : IntegrationRec117.rubi23r26Nondeg.HoldsF .complex :=
  rubi23r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_expo

omit [CharZero 𝕜] in
/-- #35: raising the exponent of `g + h x` beside `F^(e + f (a + b x) / (c + d x))`. -/
private theorem rubi23r35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    AntiderivRecHoldsF I P "x" IntegrationRec117.rubi23r35Nondeg.conditions
      IntegrationRec117.rubi23r35Nondeg.body
      IntegrationRec117.rubi23r35Nondeg.result IntegrationRec117.rubi23r35Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec117.rubi23r35Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, ⟨hf, hm⟩, hF0⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_of_closed_neg_one h
  have hC0 := ne t hC.self_of_nhds
  refine ⟨⟨⟨hXi, hC, hU⟩, hC.mono fun x h => Or.inl (pow_ne_zero 2 (ne x h))⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl ⟨hf, hm⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine hXi.self_of_nhds).mul (hasDerivAt_expo hD
    ((((hasDerivAt_linear a b t).const_mul f).mul
      ((hasDerivAt_linear c d t).inv hC0)).const_add e))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [K.pow_add_one m hX0]
  generalize P.pow F _ = U
  generalize P.pow (g + h * t) m = V
  generalize g + h * t = z at hX0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hw
  ring

theorem rubi23r35Nondeg_holdsF_real : IntegrationRec117.rubi23r35Nondeg.HoldsF .real :=
  rubi23r35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_expo

theorem rubi23r35Nondeg_holdsF_complex : IntegrationRec117.rubi23r35Nondeg.HoldsF .complex :=
  rubi23r35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_expo

/-- #37: completing the square in `F^(a + b x + c x^2)`. -/
private theorem rubi23r37Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (rigid : ∀ (F : 𝕜) (q : 𝕜 → 𝕜) (t : 𝕜), ContinuousAt q t →
      (∀ᶠ v in 𝓝 t, P.powDefined F (q v)) →
        (I.lnDefined F ∧ ∀ p, P.powDefined F p) ∨ ∀ᶠ v in 𝓝 t, q v = q t)
    (laws : ∀ F : 𝕜, (I.lnDefined F → F ≠ 0 ∧ (∀ p, P.pow F p ≠ 0) ∧
      (∀ (s : 𝕜) (k : ℤ), P.pow F (s * k) = P.pow F s ^ k) ∧
      ∀ G, I.lnDefined G → ∀ p q r, q * I.ln G = r * I.ln F →
        P.pow G (p + q) = P.pow G p * P.pow F r) ∧
      ∀ p, P.powDefined F p → P.powDefined F (-p)) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi23r37Nondeg.conditions
      IntegrationNum1.rubi23r37Nondeg.body
      IntegrationNum1.rubi23r37Nondeg.result IntegrationNum1.rubi23r37Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi23r37Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hL, hp⟩ := (rigid F (fun v => a + b * v + c * v ^ 2) t (by fun_prop) hF).resolve_right
    fun h => hcs (quadratic_rigid h)
  refine ⟨⟨Or.inl hcs, Eventually.of_forall fun x => hp _⟩, fun Φ h1 =>
    ⟨⟨Or.inl hcs, hp _⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [← ((laws F).1 hL).2.2.2 F hL _ _ _ rfl]
  congr 1
  field_simp
  ring

theorem rubi23r37Nondeg_holdsF_real : IntegrationNum1.rubi23r37Nondeg.HoldsF .real :=
  rubi23r37Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_rigid real_laws

theorem rubi23r37Nondeg_holdsF_complex : IntegrationNum1.rubi23r37Nondeg.HoldsF .complex :=
  rubi23r37Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_rigid
    complex_laws

omit [CharZero 𝕜] in
/-- #54: `G^(h (f + g x))` is absorbed when `d e p ln F + g h ln G = 0`. -/
private theorem rubi23r54Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (rigid : ∀ (F : 𝕜) (q : 𝕜 → 𝕜) (t : 𝕜), ContinuousAt q t →
      (∀ᶠ v in 𝓝 t, P.powDefined F (q v)) →
        (I.lnDefined F ∧ ∀ p, P.powDefined F p) ∨ ∀ᶠ v in 𝓝 t, q v = q t)
    (laws : ∀ F : 𝕜, (I.lnDefined F → F ≠ 0 ∧ (∀ p, P.pow F p ≠ 0) ∧
      (∀ (s : 𝕜) (k : ℤ), P.pow F (s * k) = P.pow F s ^ k) ∧
      ∀ G, I.lnDefined G → ∀ p q r, q * I.ln G = r * I.ln F →
        P.pow G (p + q) = P.pow G p * P.pow F r) ∧
      ∀ p, P.powDefined F p → P.powDefined F (-p)) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi23r54Nondeg.conditions
      IntegrationNum1.rubi23r54Nondeg.body
      IntegrationNum1.rubi23r54Nondeg.result IntegrationNum1.rubi23r54Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi23r54Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "G" = G, env "H" = H, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h, env "p" = p, env "r" = r, env
    "s" = s, env "t" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hLF, hLG⟩, hr⟩, ⟨k, hk⟩, hd⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hG, hH⟩, hF, hA⟩ := hF
  obtain ⟨-, hY, hZ, -⟩ := (laws F).1 hLF
  have e1 (s : 𝕜) : P.pow F (-s) = (P.pow F s)⁻¹ := by simpa using hZ s (-1)
  have e2 (y : 𝕜) (hy : y ≠ 0) : b + a * y⁻¹ = (a + b * y) * y⁻¹ := by
    field_simp
    ring
  have hB (x : 𝕜) (h : P.powDefined (a + b * P.pow F (e * (c + d * x))) k) :
      P.powDefined (b + a * P.pow F (-(e * (c + d * x)))) k := by
    rw [e1, e2 _ (hY _)]
    exact K.int_defined _ k (mul_ne_zero (K.ne_zero _ _ h) (inv_ne_zero (hY _)))
  refine ⟨⟨hH, hF.mono fun x h => (laws F).2 _ h, hA.mono hB⟩, fun Φ h1 => ⟨⟨Or.inl hd, ?_⟩, ?_⟩⟩
  · rcases rigid G (fun v => h * (f + g * v)) t (by fun_prop) hG with h2 | h2
    · exact h2.2 _
    · have h3 : h * g = 0 := ((hasDerivAt_linear f g t).const_mul h).unique
        ((hasDerivAt_const t _).congr_of_eventuallyEq h2)
      have h4 : (f + -(c * g * d⁻¹)) * h = h * (f + g * t) := by
        linear_combination (-(c * d⁻¹) - t) * h3
      exact h4 ▸ hG.self_of_nhds
  · refine (h1.const_mul _).congr_deriv ?_
    have h5 : h * (f + g * t) = (f + -(c * g * d⁻¹)) * h + g * h * (c + d * t) * d⁻¹ := by
      field_simp
      ring
    have h6 : g * h * (c + d * t) * d⁻¹ * I.ln G = -(e * (c + d * t)) * k * I.ln F := by
      field_simp
      linear_combination (c + d * t) * hr
    rw [h5, ((laws F).1 hLF).2.2.2 G hLG _ _ _ h6, hZ, K.pow_int, K.pow_int, e1, e2 _ (hY _),
      mul_zpow]
    ring

theorem rubi23r54Nondeg_holdsF_real : IntegrationNum1.rubi23r54Nondeg.HoldsF .real :=
  rubi23r54Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_rigid real_laws

theorem rubi23r54Nondeg_holdsF_complex : IntegrationNum1.rubi23r54Nondeg.HoldsF .complex :=
  rubi23r54Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_rigid
    complex_laws

omit [CharZero 𝕜] in
/-- #83: an exponent that contains a logarithm. -/
private theorem repaired_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (laws : ∀ F : 𝕜, (I.lnDefined F → F ≠ 0 ∧ (∀ p, P.pow F p ≠ 0) ∧
      (∀ (s : 𝕜) (k : ℤ), P.pow F (s * k) = P.pow F s ^ k) ∧
      ∀ G, I.lnDefined G → ∀ p q r, q * I.ln G = r * I.ln F →
        P.pow G (p + q) = P.pow G p * P.pow F r) ∧
      ∀ p, P.powDefined F p → P.powDefined F (-p)) :
    AntiderivRecHoldsF I P "x" Lp49ExpSplit.repaired.conditions Lp49ExpSplit.repaired.body
      Lp49ExpSplit.repaired.result Lp49ExpSplit.repaired.integrals := by
  intro env hcs t hF
  simp [Lp49ExpSplit.repaired, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "u" = u, env "v" = v, env "z" = z at *
  obtain ⟨⟨i, hi⟩, hLF, j, hj⟩ := hcs
  have hi' := (I.toInt?_eq _ _).1 hi
  have hj' := (I.toInt?_eq _ _).1 hj
  obtain ⟨hLz, -⟩ := hF
  obtain ⟨hz0, -⟩ := (laws z).1 hLz
  obtain ⟨hF0, -⟩ := (laws F).1 hLF
  refine ⟨⟨hi' ▸ K.int_defined F i hF0, hLF, hj' ▸ K.int_defined z j hz0⟩, fun Φ h1 => ?_⟩
  have h2 : P.pow F (a * v + a * b * I.ln z) = P.pow F (a * v) * P.pow z (a * b * I.ln F) :=
    ((laws z).1 hLz).2.2.2 F hLF _ _ _ (by ring)
  rw [show a * (v + b * I.ln z) = a * v + a * b * I.ln z by ring, h2, ← mul_assoc]
  exact h1

theorem repaired_holdsF_real : Lp49ExpSplit.repaired.HoldsF .real :=
  repaired_holdsF Interp.real PowerExt.real PowerCalc.real real_laws

theorem repaired_holdsF_complex : Lp49ExpSplit.repaired.HoldsF .complex :=
  repaired_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_laws

end OSR.Rubi.Section2_3
