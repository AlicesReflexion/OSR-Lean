module

public import OSR.FractionalPower.Functions
public import OSR.Handoff.Lp49Elementary
public import OSR.Handoff.Lp50Elementary
public import OSR.Handoff.Lp50ElementaryRepairs
public import OSR.IntegrationNum1.MiscTrigonometric
public import OSR.IntegrationRec120
public import OSR.IntegrationRec130
public import OSR.IntegrationRec147
public import OSR.IntegrationRec148
public import OSR.IntegrationRec15
public import OSR.IntegrationRec155
public import OSR.IntegrationRec173
public import OSR.IntegrationRec174
public import OSR.IntegrationRec3

@[expose] public section

/-! # RUBI §4.7: miscellaneous trigonometric rules

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. -/

namespace OSR.Rubi.Section4_7

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem tan_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.cos u ≠ 0) :
    HasDerivAt I.tan ((I.cos u ^ 2)⁻¹) u := by
  have e : I.tan = fun v => I.sin v * (I.cos v)⁻¹ := funext C.tan_eq
  rw [e]
  refine ((C.sin u).fun_mul ((C.cos u).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination C.sq u

private theorem cot_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.sin u ≠ 0) :
    HasDerivAt (I.fn .cot) (-(I.sin u ^ 2)⁻¹) u := by
  have e : I.fn .cot = fun v => I.cos v * (I.sin v)⁻¹ := funext C.cot_eq
  rw [e]
  refine ((C.cos u).fun_mul ((C.sin u).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination -C.sq u

private theorem sec_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.cos u ≠ 0) :
    HasDerivAt (I.fn .sec) (I.sin u * (I.cos u ^ 2)⁻¹) u := by
  have e : I.fn .sec = fun v => (I.cos v)⁻¹ := funext C.sec_eq
  rw [e]
  refine ((C.cos u).fun_inv h).congr_deriv ?_
  field_simp

private theorem csc_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.sin u ≠ 0) :
    HasDerivAt (I.fn .csc) (-(I.cos u * (I.sin u ^ 2)⁻¹)) u := by
  have e : I.fn .csc = fun v => (I.sin v)⁻¹ := funext C.csc_eq
  rw [e]
  refine ((C.sin u).fun_inv h).congr_deriv ?_
  field_simp

private theorem real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

private theorem complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

private theorem euler_real (a b v : ℝ) (h : a ^ 2 + b ^ 2 = 0) (hb : b ≠ 0) :
    a * Interp.real.cos v + b * Interp.real.sin v = a * Interp.real.exp (-(a * b⁻¹ * v)) :=
  absurd h (by positivity)

private theorem euler_complex (a b v : ℂ) (h : a ^ 2 + b ^ 2 = 0) (hb : b ≠ 0) :
    a * Interp.complex.cos v + b * Interp.complex.sin v = a * Interp.complex.exp (-(a * b⁻¹ * v)) := by
  change a * Complex.cos v + b * Complex.sin v = a * Complex.exp (-(a * b⁻¹ * v))
  have h2 : (a - Complex.I * b) * (a + Complex.I * b) = 0 := by
    linear_combination h - b ^ 2 * Complex.I_sq
  rcases mul_eq_zero.1 h2 with h | h
  · have ha : a = Complex.I * b := by linear_combination h
    rw [ha, show -(Complex.I * b * b⁻¹ * v) = -v * Complex.I by field_simp, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    linear_combination b * Complex.sin v * Complex.I_sq
  · have ha : a = -(Complex.I * b) := by linear_combination h
    rw [ha, show -(-(Complex.I * b) * b⁻¹ * v) = v * Complex.I by field_simp, Complex.exp_mul_I]
    linear_combination b * Complex.sin v * Complex.I_sq

private theorem log_two_ne : Complex.log 2 ≠ 0 := by
  have h : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]
    norm_num
  rw [h]
  exact_mod_cast (Real.log_pos (by norm_num)).ne'

private theorem sin_one_ne : Complex.sin 1 ≠ 0 := by
  have h : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h]
  exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'

variable [CharZero 𝕜]

/-- 4.7.9 #17: splitting into two integrals. -/
private theorem rubi479r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec147.rubi479r17.conditions
      IntegrationRec147.rubi479r17.body IntegrationRec147.rubi479r17.result
      IntegrationRec147.rubi479r17.integrals := by
  intro env hcs t hF
  simp [IntegrationRec147.rubi479r17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_of_closed_neg_one hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sec (c + d * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sec (c + d * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdftan := hb2.mono fun x h => fc.tan_of _ (fc.sec_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sec (c + d * t)) (n + 2) = P.pow (I.fn Op1.sec (c + d * t)) n *
    (I.fn Op1.sec (c + d * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.sec (c + d * t)) (n + 1) = P.pow (I.fn Op1.sec (c + d * t)) n *
    (I.fn Op1.sec (c + d * t)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow ((I.cos (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.cos (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.cos (c + d * t))⁻¹) n = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hz4 : a + b * sn1 = z4 at *
  field_simp
  subst hz1 hz4
  grind

theorem rubi479r17_holdsF_real : IntegrationRec147.rubi479r17.HoldsF .real :=
  rubi479r17_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi479r17_holdsF_complex : IntegrationRec147.rubi479r17.HoldsF .complex :=
  rubi479r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.7.9 #18: splitting into two integrals. -/
private theorem rubi479r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec147.rubi479r18.conditions
      IntegrationRec147.rubi479r18.body IntegrationRec147.rubi479r18.result
      IntegrationRec147.rubi479r18.integrals := by
  intro env hcs t hF
  simp [IntegrationRec147.rubi479r18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_of_closed_neg_one hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csc (c + d * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csc (c + d * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdfcot := hb2.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.csc (c + d * t)) (n + 2) = P.pow (I.fn Op1.csc (c + d * t)) n *
    (I.fn Op1.csc (c + d * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.csc (c + d * t)) (n + 1) = P.pow (I.fn Op1.csc (c + d * t)) n *
    (I.fn Op1.csc (c + d * t)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow ((I.sin (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.sin (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.sin (c + d * t))⁻¹) n = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hz4 : a + b * cs1 = z4 at *
  field_simp
  subst hz1 hz4
  grind

theorem rubi479r18_holdsF_real : IntegrationRec147.rubi479r18.HoldsF .real :=
  rubi479r18_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi479r18_holdsF_complex : IntegrationRec147.rubi479r18.HoldsF .complex :=
  rubi479r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #1: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi476r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi476r1Nondeg.conditions
      IntegrationNum1.rubi476r1Nondeg.body IntegrationNum1.rubi476r1Nondeg.result
      IntegrationNum1.rubi476r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi476r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * t)) (n + 1) = P.pow (I.sin (a + b * t)) n * (I.sin (a + b * t))
    ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.sin (a + b * t)) (n + 1) = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (I.sin (a + b * t)) n = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi476r1Nondeg_holdsF_real : IntegrationNum1.rubi476r1Nondeg.HoldsF .real :=
  rubi476r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r1Nondeg_holdsF_complex : IntegrationNum1.rubi476r1Nondeg.HoldsF .complex :=
  rubi476r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #2: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi476r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi476r2Nondeg.conditions
      IntegrationNum1.rubi476r2Nondeg.body IntegrationNum1.rubi476r2Nondeg.result
      IntegrationNum1.rubi476r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi476r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * t)) (n + 1) = P.pow (I.cos (a + b * t)) n * (I.cos (a + b * t))
    ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.cos (a + b * t)) (n + 1) = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (I.cos (a + b * t)) n = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi476r2Nondeg_holdsF_real : IntegrationNum1.rubi476r2Nondeg.HoldsF .real :=
  rubi476r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r2Nondeg_holdsF_complex : IntegrationNum1.rubi476r2Nondeg.HoldsF .complex :=
  rubi476r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #16: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi476r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi476r16Nondeg.conditions
      IntegrationNum1.rubi476r16Nondeg.body IntegrationNum1.rubi476r16Nondeg.result
      IntegrationNum1.rubi476r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi476r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (c + d * t)) (n + 1) = P.pow (a + b * I.sin (c + d * t)) n *
    (a + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.sin (c + d * t)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi476r16Nondeg_holdsF_real : IntegrationNum1.rubi476r16Nondeg.HoldsF .real :=
  rubi476r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r16Nondeg_holdsF_complex : IntegrationNum1.rubi476r16Nondeg.HoldsF .complex :=
  rubi476r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #17: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi476r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi476r17Nondeg.conditions
      IntegrationNum1.rubi476r17Nondeg.body IntegrationNum1.rubi476r17Nondeg.result
      IntegrationNum1.rubi476r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi476r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (c + d * t)) (n + 1) = P.pow (a + b * I.cos (c + d * t)) n *
    (a + b * I.cos (c + d * t)) ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.cos (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (c + d * t)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * cs1 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi476r17Nondeg_holdsF_real : IntegrationNum1.rubi476r17Nondeg.HoldsF .real :=
  rubi476r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r17Nondeg_holdsF_complex : IntegrationNum1.rubi476r17Nondeg.HoldsF .complex :=
  rubi476r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.7.6 #10: splitting into two integrals. -/
private theorem rubi476r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec148.rubi476r10.conditions
      IntegrationRec148.rubi476r10.body IntegrationRec148.rubi476r10.result
      IntegrationRec148.rubi476r10.integrals := by
  intro env hcs t hF
  simp [IntegrationRec148.rubi476r10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.tan (a + b * t)) (p + (-2)) = P.pow (I.tan (a + b * t)) p /
    (I.tan (a + b * t)) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) p = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rubi476r10_holdsF_real : IntegrationRec148.rubi476r10.HoldsF .real :=
  rubi476r10_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r10_holdsF_complex : IntegrationRec148.rubi476r10.HoldsF .complex :=
  rubi476r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.7.6 #11: splitting into two integrals. -/
private theorem rubi476r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec148.rubi476r11.conditions
      IntegrationRec148.rubi476r11.body IntegrationRec148.rubi476r11.result
      IntegrationRec148.rubi476r11.integrals := by
  intro env hcs t hF
  simp [IntegrationRec148.rubi476r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tan_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sec (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sec (a + b * t)) (n + 2) = P.pow (I.fn Op1.sec (a + b * t)) n *
    (I.fn Op1.sec (a + b * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.tan (a + b * t)) (p + (-2)) = P.pow (I.tan (a + b * t)) p /
    (I.tan (a + b * t)) ^ 2 := by
    rw [K.pow_shift hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.cos (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.cos (a + b * t))⁻¹) n = W4 at *
  generalize P.pow (c + d * t) m = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi476r11_holdsF_real : IntegrationRec148.rubi476r11.HoldsF .real :=
  rubi476r11_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r11_holdsF_complex : IntegrationRec148.rubi476r11.HoldsF .complex :=
  rubi476r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.7.6 #12: splitting into two integrals. -/
private theorem rubi476r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec148.rubi476r12.conditions
      IntegrationRec148.rubi476r12.body IntegrationRec148.rubi476r12.result
      IntegrationRec148.rubi476r12.integrals := by
  intro env hcs t hF
  simp [IntegrationRec148.rubi476r12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cot (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cot (a + b * t)) (p + (-2)) = P.pow (I.fn Op1.cot (a + b * t)) p /
    (I.fn Op1.cot (a + b * t)) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) p = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rubi476r12_holdsF_real : IntegrationRec148.rubi476r12.HoldsF .real :=
  rubi476r12_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r12_holdsF_complex : IntegrationRec148.rubi476r12.HoldsF .complex :=
  rubi476r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.7.6 #13: splitting into two integrals. -/
private theorem rubi476r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec148.rubi476r13.conditions
      IntegrationRec148.rubi476r13.body IntegrationRec148.rubi476r13.result
      IntegrationRec148.rubi476r13.integrals := by
  intro env hcs t hF
  simp [IntegrationRec148.rubi476r13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.cot_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cot (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csc (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cot (a + b * t)) (p + (-2)) = P.pow (I.fn Op1.cot (a + b * t)) p /
    (I.fn Op1.cot (a + b * t)) ^ 2 := by
    rw [K.pow_shift hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn Op1.csc (a + b * t)) (n + 2) = P.pow (I.fn Op1.csc (a + b * t)) n *
    (I.fn Op1.csc (a + b * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.sin (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.sin (a + b * t))⁻¹) n = W4 at *
  generalize P.pow (c + d * t) m = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi476r13_holdsF_real : IntegrationRec148.rubi476r13.HoldsF .real :=
  rubi476r13_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r13_holdsF_complex : IntegrationRec148.rubi476r13.HoldsF .complex :=
  rubi476r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #19: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi476r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi476r19Nondeg.conditions
      IntegrationNum1.rubi476r19Nondeg.body IntegrationNum1.rubi476r19Nondeg.result
      IntegrationNum1.rubi476r19Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi476r19Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.cot (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.cot (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (cot_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.cot (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.cot (c + d * t)) n * (a + b * I.fn Op1.cot (c + d * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (cs1 * sn1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi476r19Nondeg_holdsF_real : IntegrationNum1.rubi476r19Nondeg.HoldsF .real :=
  rubi476r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r19Nondeg_holdsF_complex : IntegrationNum1.rubi476r19Nondeg.HoldsF .complex :=
  rubi476r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #21: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi476r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi476r21Nondeg.conditions
      IntegrationNum1.rubi476r21Nondeg.body IntegrationNum1.rubi476r21Nondeg.result
      IntegrationNum1.rubi476r21Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi476r21Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := fc.csc_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (csc_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csc (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.csc (c + d * t)) n * (a + b * I.fn Op1.csc (c + d * t)) ^ 1 :=
    K.pow_shift hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * sn1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rubi476r21Nondeg_holdsF_real : IntegrationNum1.rubi476r21Nondeg.HoldsF .real :=
  rubi476r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r21Nondeg_holdsF_complex : IntegrationNum1.rubi476r21Nondeg.HoldsF .complex :=
  rubi476r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #9: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi476r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi476r9Nondeg.conditions
      IntegrationNum1.rubi476r9Nondeg.body IntegrationNum1.rubi476r9Nondeg.result
      IntegrationNum1.rubi476r9Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi476r9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cot (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cot (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (cot_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cot (a + b * t)) (n + 1) = P.pow (I.fn Op1.cot (a + b * t)) n *
    (I.fn Op1.cot (a + b * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi476r9Nondeg_holdsF_real : IntegrationNum1.rubi476r9Nondeg.HoldsF .real :=
  rubi476r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r9Nondeg_holdsF_complex : IntegrationNum1.rubi476r9Nondeg.HoldsF .complex :=
  rubi476r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #18: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi476r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi476r18Nondeg.conditions
      IntegrationNum1.rubi476r18Nondeg.body IntegrationNum1.rubi476r18Nondeg.result
      IntegrationNum1.rubi476r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi476r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.tan (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.tan (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (tan_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.tan (c + d * t)) (n + 1) = P.pow (a + b * I.tan (c + d * t)) n *
    (a + b * I.tan (c + d * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (a + b * (I.sin (c + d * t) * (I.cos (c + d * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (c + d * t) * (I.cos (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (sn1 * cs1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi476r18Nondeg_holdsF_real : IntegrationNum1.rubi476r18Nondeg.HoldsF .real :=
  rubi476r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r18Nondeg_holdsF_complex : IntegrationNum1.rubi476r18Nondeg.HoldsF .complex :=
  rubi476r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #20: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi476r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi476r20Nondeg.conditions
      IntegrationNum1.rubi476r20Nondeg.body IntegrationNum1.rubi476r20Nondeg.result
      IntegrationNum1.rubi476r20Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi476r20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := fc.sec_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.sec (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.sec (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (sec_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.sec (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.sec (c + d * t)) n * (a + b * I.fn Op1.sec (c + d * t)) ^ 1 :=
    K.pow_shift hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (a + b * (I.cos (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.cos (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * cs1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rubi476r20Nondeg_holdsF_real : IntegrationNum1.rubi476r20Nondeg.HoldsF .real :=
  rubi476r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r20Nondeg_holdsF_complex : IntegrationNum1.rubi476r20Nondeg.HoldsF .complex :=
  rubi476r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #8: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi476r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi476r8Nondeg.conditions
      IntegrationNum1.rubi476r8Nondeg.body IntegrationNum1.rubi476r8Nondeg.result
      IntegrationNum1.rubi476r8Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi476r8Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.tan (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (tan_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.tan (a + b * t)) (n + 1) = P.pow (I.tan (a + b * t)) n * (I.tan (a + b * t))
    ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi476r8Nondeg_holdsF_real : IntegrationNum1.rubi476r8Nondeg.HoldsF .real :=
  rubi476r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r8Nondeg_holdsF_complex : IntegrationNum1.rubi476r8Nondeg.HoldsF .complex :=
  rubi476r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #6: lowering `m` by 1. -/
private theorem rubi476r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi476r6Nondeg.conditions
      IntegrationNum1.rubi476r6Nondeg.body IntegrationNum1.rubi476r6Nondeg.result
      IntegrationNum1.rubi476r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi476r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tan_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sec (a + b * v)) hb3.self_of_nhds
    (chain (f := fun v => a + b * v) (sec_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow ((I.cos (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi476r6Nondeg_holdsF_real : IntegrationNum1.rubi476r6Nondeg.HoldsF .real :=
  rubi476r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r6Nondeg_holdsF_complex : IntegrationNum1.rubi476r6Nondeg.HoldsF .complex :=
  rubi476r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #7: lowering `m` by 1. -/
private theorem rubi476r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi476r7Nondeg.conditions
      IntegrationNum1.rubi476r7Nondeg.body IntegrationNum1.rubi476r7Nondeg.result
      IntegrationNum1.rubi476r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi476r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.cot_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csc (a + b * v)) hb3.self_of_nhds
    (chain (f := fun v => a + b * v) (csc_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow ((I.sin (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi476r7Nondeg_holdsF_real : IntegrationNum1.rubi476r7Nondeg.HoldsF .real :=
  rubi476r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi476r7Nondeg_holdsF_complex : IntegrationNum1.rubi476r7Nondeg.HoldsF .complex :=
  rubi476r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.7.8 #47: rewriting as another integral. -/
private theorem rubi478r47Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi478r47Nondeg.conditions
      IntegrationNum1.rubi478r47Nondeg.body IntegrationNum1.rubi478r47Nondeg.result
      IntegrationNum1.rubi478r47Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi478r47Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := lc.ln_ne _ hb4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((chain (f := fun v => a * P.pow v n * I.ln (b * v)) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (chain (f := fun v => b * v) (lc.ln _ hb3.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 h1 hp1
  have hsc0 := fc.sq (a * P.pow t n * I.ln (b * t))
  generalize I.sin (a * P.pow t n * I.ln (b * t)) = sn1 at *
  generalize I.cos (a * P.pow t n * I.ln (b * t)) = cs1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize I.ln (b * t) = ln1 at *
  generalize P.pow t n = W2 at *
  field_simp
  grind

theorem rubi478r47Nondeg_holdsF_real : IntegrationNum1.rubi478r47Nondeg.HoldsF .real :=
  rubi478r47Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 4.7.8 #48: rewriting as another integral. -/
private theorem rubi478r48Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi478r48Nondeg.conditions
      IntegrationNum1.rubi478r48Nondeg.body IntegrationNum1.rubi478r48Nondeg.result
      IntegrationNum1.rubi478r48Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi478r48Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := lc.ln_ne _ hb4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((chain (f := fun v => a * P.pow v n * I.ln (b * v)) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (chain (f := fun v => b * v) (lc.ln _ hb3.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 h1 hp1
  have hsc0 := fc.sq (a * P.pow t n * I.ln (b * t))
  generalize I.sin (a * P.pow t n * I.ln (b * t)) = sn1 at *
  generalize I.cos (a * P.pow t n * I.ln (b * t)) = cs1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize I.ln (b * t) = ln1 at *
  generalize P.pow t n = W2 at *
  field_simp
  grind

theorem rubi478r48Nondeg_holdsF_real : IntegrationNum1.rubi478r48Nondeg.HoldsF .real :=
  rubi478r48Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 4.7.8 #13: lowering `p` by 2. -/
private theorem rubi478r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi478r13Nondeg.conditions
      IntegrationNum1.rubi478r13Nondeg.body IntegrationNum1.rubi478r13Nondeg.result
      IntegrationNum1.rubi478r13Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi478r13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d * (a + b * I.ln (c * P.pow x n)))) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d * (a + b * I.ln (c * P.pow x n)))) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (d * (a + b * I.ln (c * P.pow v n)))) hb4.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sin _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cos _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (d * (a + b * I.ln (c * P.pow v n)))) hd3.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sin _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.sin (d * (a + b * I.ln (c * P.pow t n)))) p / (I.sin (d * (a + b * I.ln (c * P.pow t n)))) ^
    1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.sin (d * (a + b * I.ln (c * P.pow t n)))) p / (I.sin (d * (a + b * I.ln (c * P.pow t n)))) ^
    2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.sq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.sin (d * (a + b * I.ln (c * P.pow t n))) = sn1 at *
  generalize I.cos (d * (a + b * I.ln (c * P.pow t n))) = cs1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi478r13Nondeg_holdsF_real : IntegrationNum1.rubi478r13Nondeg.HoldsF .real :=
  rubi478r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real
    real_ord

/-- 4.7.8 #14: lowering `p` by 2. -/
private theorem rubi478r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi478r14Nondeg.conditions
      IntegrationNum1.rubi478r14Nondeg.body IntegrationNum1.rubi478r14Nondeg.result
      IntegrationNum1.rubi478r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi478r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d * (a + b * I.ln (c * P.pow x n)))) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d * (a + b * I.ln (c * P.pow x n)))) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (d * (a + b * I.ln (c * P.pow v n)))) hb4.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cos _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sin _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (d * (a + b * I.ln (c * P.pow v n)))) hd3.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cos _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p / (I.cos (d * (a + b * I.ln (c * P.pow t n)))) ^
    1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p / (I.cos (d * (a + b * I.ln (c * P.pow t n)))) ^
    2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.sq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.sin (d * (a + b * I.ln (c * P.pow t n))) = sn1 at *
  generalize I.cos (d * (a + b * I.ln (c * P.pow t n))) = cs1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi478r14Nondeg_holdsF_real : IntegrationNum1.rubi478r14Nondeg.HoldsF .real :=
  rubi478r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real
    real_ord

/-- 4.7.7 #13: raising `n` by 2. -/
private theorem rubi477r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec155.rubi477r13.conditions
      IntegrationRec155.rubi477r13.body IntegrationRec155.rubi477r13.result
      IntegrationRec155.rubi477r13.integrals := by
  intro env hcs t hF
  simp [IntegrationRec155.rubi477r13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sec (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sec (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sec (d + e * v)) hb3.self_of_nhds
    (chain (f := fun v => d + e * v) (sec_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sec (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (sec_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sec (d + e * t)) (n + 1) = P.pow (I.fn Op1.sec (d + e * t)) n *
    (I.fn Op1.sec (d + e * t)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.sec (d + e * t)) (n + 2) = P.pow (I.fn Op1.sec (d + e * t)) n *
    (I.fn Op1.sec (d + e * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  simp only [fc.sec_eq] at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hw1 : e ^ 2 * n ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi477r13_holdsF_real : IntegrationRec155.rubi477r13.HoldsF .real :=
  rubi477r13_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real real_ord

theorem rubi477r13_holdsF_complex : IntegrationRec155.rubi477r13.HoldsF .complex :=
  rubi477r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 4.7.7 #14: raising `n` by 2. -/
private theorem rubi477r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec155.rubi477r14.conditions
      IntegrationRec155.rubi477r14.body IntegrationRec155.rubi477r14.result
      IntegrationRec155.rubi477r14.integrals := by
  intro env hcs t hF
  simp [IntegrationRec155.rubi477r14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csc (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csc (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csc (d + e * v)) hb3.self_of_nhds
    (chain (f := fun v => d + e * v) (csc_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csc (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (csc_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.csc (d + e * t)) (n + 1) = P.pow (I.fn Op1.csc (d + e * t)) n *
    (I.fn Op1.csc (d + e * t)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.csc (d + e * t)) (n + 2) = P.pow (I.fn Op1.csc (d + e * t)) n *
    (I.fn Op1.csc (d + e * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  simp only [fc.csc_eq] at *
  generalize P.pow ((I.sin (d + e * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow ((I.sin (d + e * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow ((I.sin (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hw1 : e ^ 2 * n ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi477r14_holdsF_real : IntegrationRec155.rubi477r14.HoldsF .real :=
  rubi477r14_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real real_ord

theorem rubi477r14_holdsF_complex : IntegrationRec155.rubi477r14.HoldsF .complex :=
  rubi477r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 4.7.4 #6: a double angle, with an integer power of `sin (c + d x)`. -/
private theorem rubi474r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi474r6Nondeg.conditions
      IntegrationNum1.rubi474r6Nondeg.body IntegrationNum1.rubi474r6Nondeg.result
      IntegrationNum1.rubi474r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi474r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, ⟨k, hk⟩, he, hep⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hd : d = 2 * b := by
    field_simp at he2
    linear_combination he2
  subst hd
  have hc : c = 2 * a := mul_left_cancel₀ hn1 (by linear_combination he1)
  subst hc
  have hs (x : 𝕜) : I.sin (2 * a + 2 * b * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) :=
    (fc.double _ (a + b * x) (by ring)).2
  simp only [hs] at hb2 ⊢
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * x)) k :=
    hb2.mono fun x h => K.int_defined _ k (by have := K.ne_zero _ _ h; grind)
  refine ⟨⟨hb1.mono fun x h => K.shift_defined _ _ k h, hd1⟩, fun Φ h1 =>
    ⟨⟨K.int_defined _ _ two_ne_zero, he, Or.inl hep⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_int _ _ _ hb10]
  simp only [K.pow_int, mul_zpow] at *
  field_simp

theorem rubi474r6Nondeg_holdsF_real : IntegrationNum1.rubi474r6Nondeg.HoldsF .real :=
  rubi474r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi474r6Nondeg_holdsF_complex : IntegrationNum1.rubi474r6Nondeg.HoldsF .complex :=
  rubi474r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.7.4 #7: a double angle, with an integer power of `sin (c + d x)`. -/
private theorem rubi474r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi474r7Nondeg.conditions
      IntegrationNum1.rubi474r7Nondeg.body IntegrationNum1.rubi474r7Nondeg.result
      IntegrationNum1.rubi474r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi474r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, ⟨k, hk⟩, he, hep⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hd : d = 2 * b := by
    field_simp at he2
    linear_combination he2
  subst hd
  have hc : c = 2 * a := mul_left_cancel₀ hn1 (by linear_combination he1)
  subst hc
  have hs (x : 𝕜) : I.sin (2 * a + 2 * b * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) :=
    (fc.double _ (a + b * x) (by ring)).2
  simp only [hs] at hb2 ⊢
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * x)) k :=
    hb2.mono fun x h => K.int_defined _ k (by have := K.ne_zero _ _ h; grind)
  refine ⟨⟨hd1, hb1.mono fun x h => K.shift_defined _ _ k h⟩, fun Φ h1 =>
    ⟨⟨K.int_defined _ _ two_ne_zero, he, Or.inl hep⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_int _ _ _ hb10]
  simp only [K.pow_int, mul_zpow] at *
  field_simp

theorem rubi474r7Nondeg_holdsF_real : IntegrationNum1.rubi474r7Nondeg.HoldsF .real :=
  rubi474r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi474r7Nondeg_holdsF_complex : IntegrationNum1.rubi474r7Nondeg.HoldsF .complex :=
  rubi474r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.7.4 #31: a double angle, with an integer power of `sin (c + d x)`. -/
private theorem rubi474r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi474r31Nondeg.conditions
      IntegrationNum1.rubi474r31Nondeg.body IntegrationNum1.rubi474r31Nondeg.result
      IntegrationNum1.rubi474r31Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi474r31Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb3⟩, hb2⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, ⟨k, hk⟩, ⟨he, hf⟩, hep, hfp⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hd : d = 2 * b := by
    field_simp at he2
    linear_combination he2
  subst hd
  have hc : c = 2 * a := mul_left_cancel₀ hn1 (by linear_combination he1)
  subst hc
  have hs (x : 𝕜) : I.sin (2 * a + 2 * b * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) :=
    (fc.double _ (a + b * x) (by ring)).2
  simp only [hs] at hb2 ⊢
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  refine ⟨⟨hb1.mono fun x h => K.shift_defined _ _ k h, hb3.mono fun x h => K.shift_defined _ _ k
    h⟩,
    fun Φ h1 => ⟨⟨K.int_defined _ _ two_ne_zero, ⟨he, hf⟩, Or.inl ⟨hep, hfp⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_int _ _ _ hb10, K.pow_add_int _ _ _ hb30]
  simp only [K.pow_int, mul_zpow] at *
  field_simp

theorem rubi474r31Nondeg_holdsF_real : IntegrationNum1.rubi474r31Nondeg.HoldsF .real :=
  rubi474r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi474r31Nondeg_holdsF_complex : IntegrationNum1.rubi474r31Nondeg.HoldsF .complex :=
  rubi474r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.9 #53: rewriting as another integral. -/
private theorem r479c53_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Lp49Elementary.r479c53.conditions
      Lp49Elementary.r479c53.body Lp49Elementary.r479c53.result
      Lp49Elementary.r479c53.integrals := by
  intro env hcs t hF
  simp [Lp49Elementary.r479c53, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v_, env "w" = w at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have he1 := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1
  have hb20 := K.ne_zero _ _ hb2
  have hd1 : P.powDefined (I.sin w) (p + q) := by
    have h := hb1
    exact (PowerAlg.combo K al (1) (1) (0) (p + q) h hb2 (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hb1w := al.ne_zero _ _ hb1
  have hb2w := al.ne_zero _ _ hb2
  have hp1 : P.pow (I.sin w) (p + q) = P.pow (I.sin w) p * P.pow (I.sin w) q := by
    have h := (PowerAlg.combo K al (1) (1) (0) (p + q) hb1 hb2 (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear h1 hp1
  generalize P.pow (I.sin w) (p + q) = W1 at *
  generalize P.pow (I.sin w) p = W2 at *
  generalize P.pow (I.sin w) q = W3 at *
  have hsc3 := fc.sq w
  generalize I.sin w = sn1 at *
  generalize I.cos w = cs1 at *
  field_simp

theorem r479c53_holdsF_real : Lp49Elementary.r479c53.HoldsF .real :=
  r479c53_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem r479c53_holdsF_complex : Lp49Elementary.r479c53.HoldsF .complex :=
  r479c53_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex PowerAlg.complex

omit [CharZero 𝕜] in
/-- 4.7.9 #54: rewriting as another integral. -/
private theorem r479c54_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Lp49Elementary.r479c54.conditions
      Lp49Elementary.r479c54.body Lp49Elementary.r479c54.result
      Lp49Elementary.r479c54.integrals := by
  intro env hcs t hF
  simp [Lp49Elementary.r479c54, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v_, env "w" = w at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have he1 := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1
  have hb20 := K.ne_zero _ _ hb2
  have hd1 : P.powDefined (I.cos w) (p + q) := by
    have h := hb1
    exact (PowerAlg.combo K al (1) (1) (0) (p + q) h hb2 (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hb1w := al.ne_zero _ _ hb1
  have hb2w := al.ne_zero _ _ hb2
  have hp1 : P.pow (I.cos w) (p + q) = P.pow (I.cos w) p * P.pow (I.cos w) q := by
    have h := (PowerAlg.combo K al (1) (1) (0) (p + q) hb1 hb2 (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear h1 hp1
  generalize P.pow (I.cos w) (p + q) = W1 at *
  generalize P.pow (I.cos w) p = W2 at *
  generalize P.pow (I.cos w) q = W3 at *
  have hsc3 := fc.sq w
  generalize I.sin w = sn1 at *
  generalize I.cos w = cs1 at *
  field_simp

theorem r479c54_holdsF_real : Lp49Elementary.r479c54.HoldsF .real :=
  r479c54_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem r479c54_holdsF_complex : Lp49Elementary.r479c54.HoldsF .complex :=
  r479c54_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex PowerAlg.complex

omit [CharZero 𝕜] in
/-- 4.7.9 #100: Euler's formula, where `a ^ 2 + b ^ 2 = 0`. -/
private theorem r479c100Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hE : ∀ a b v : 𝕜, a ^ 2 + b ^ 2 = 0 → b ≠ 0 → a * I.cos v + b * I.sin v = a * I.exp
      (-(a * b⁻¹ * v))) :
    AntiderivRecHoldsF I P "x" Lp50Elementary.r479c100Nondeg.conditions
      Lp50Elementary.r479c100Nondeg.body Lp50Elementary.r479c100Nondeg.result
      Lp50Elementary.r479c100Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp50Elementary.r479c100Nondeg, Lp50Elementary.r479c100, CondF, DefinedF, evalF, recEnv]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "u" = u, env "v" = v_ at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hb⟩ := hcs
  rw [hE a b v_ h0 hb] at *
  exact ⟨⟨Or.inl hb, hF⟩, fun Φ h1 => h1⟩

theorem r479c100Nondeg_holdsF_real : Lp50Elementary.r479c100Nondeg.HoldsF .real :=
  r479c100Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real euler_real

theorem r479c100Nondeg_holdsF_complex : Lp50Elementary.r479c100Nondeg.HoldsF .complex :=
  r479c100Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex euler_complex

omit [CharZero 𝕜] in
/-- With `e = 0` the result of 4.7.7 #17 divides by zero, while the integrand can be defined. -/
private theorem rubi477r17_fails (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (env : String → 𝕜)
    (hcs : ∀ c ∈ IntegrationRec155.rubi477r17.conditions, CondF I P env c) (he : env "e" = 0)
    (hF : ∀ᶠ v in 𝓝 (0 : 𝕜), DefinedF I P (Function.update env "x" v)
      IntegrationRec155.rubi477r17.body) :
    ¬AntiderivRecHoldsF I P "x" IntegrationRec155.rubi477r17.conditions
      IntegrationRec155.rubi477r17.body IntegrationRec155.rubi477r17.result
      IntegrationRec155.rubi477r17.integrals := by
  intro h
  have h0 : ¬P.powDefined (0 : 𝕜) (-1) := fun h => K.ne_zero _ _ h rfl
  have h1 := ((h env hcs 0 hF).2 (fun _ v => evalF I P (Function.update env "x" 0)
    (IntegrationRec155.rubi477r17.integrals.map Prod.snd).head! * v) (by
      intro i hi
      simp only [IntegrationRec155.rubi477r17, List.mem_singleton] at hi
      subst hi
      simpa [IntegrationRec155.rubi477r17] using (hasDerivAt_id' (0 : 𝕜)).const_mul
        _)).1.self_of_nhds
  simp [IntegrationRec155.rubi477r17, DefinedF, evalF, recEnv, he, h0] at h1

/-- 4.7.7 #17 fails at `F = 2`, `b = c = 1`, `d = 0`, `n = 3`, `a = e = 0`: the result divides by
`e`. -/
theorem rubi477r17_counterexample_holdsF_real : ¬IntegrationRec155.rubi477r17.HoldsF .real := by
  let env : String → ℝ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 0 else if s = "n" then 3 else 0
  refine rubi477r17_fails Interp.real PowerExt.real PowerCalc.real env ?_ (by simp [env]) ?_
  · have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [IntegrationRec155.rubi477r17, CondF, DefinedF, evalF, PowerExt.real, Interp.real, env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℝ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
    exact ⟨Or.inl (i2.imp fun _ h => h.1), i2⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExt.real.powDefined 2 v := Or.inl two_pos
    have hz : (1 / Real.cos 0) ≠ 0 := by simp
    have h3 := PowerCalc.real.int_defined _ (3) hz
    push_cast at h3
    simp [IntegrationRec155.rubi477r17, DefinedF, evalF, env, Function.update, Interp.real, Fn.sec]
    exact ⟨h2, by simpa using h3⟩

/-- 4.7.7 #17 fails over `ℂ` at `F = 2`, `b = c = 1`, `d = 0`, `n = 3`, `a = e = 0`: the result
  divides by
`e`. -/
theorem rubi477r17_counterexample_holdsF_complex : ¬IntegrationRec155.rubi477r17.HoldsF .complex :=
  by
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 0 else if s = "n" then 3 else 0
  refine rubi477r17_fails Interp.complex PowerExt.complex PowerCalc.complex env ?_ (by simp [env])
    ?_
  · have hl : Complex.log 2 ≠ 0 := log_two_ne
    simp [IntegrationRec155.rubi477r17, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex,
      env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℂ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
    exact ⟨Or.inl (i2.imp fun _ h => h.1), i2⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExt.complex.powDefined 2 v := Or.inl (Or.inl (by norm_num))
    have hz : (1 / Complex.cos 0) ≠ 0 := by simp
    have h3 := PowerCalc.complex.int_defined _ (3) hz
    push_cast at h3
    simp [IntegrationRec155.rubi477r17, DefinedF, evalF, env, Function.update, Interp.complex,
      FnC.sec]
    exact ⟨h2, by simpa using h3⟩

omit [CharZero 𝕜] in
/-- With `e = 0` the result of 4.7.7 #18 divides by zero, while the integrand can be defined. -/
private theorem rubi477r18_fails (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (env : String → 𝕜)
    (hcs : ∀ c ∈ IntegrationRec155.rubi477r18.conditions, CondF I P env c) (he : env "e" = 0)
    (hF : ∀ᶠ v in 𝓝 (0 : 𝕜), DefinedF I P (Function.update env "x" v)
      IntegrationRec155.rubi477r18.body) :
    ¬AntiderivRecHoldsF I P "x" IntegrationRec155.rubi477r18.conditions
      IntegrationRec155.rubi477r18.body IntegrationRec155.rubi477r18.result
      IntegrationRec155.rubi477r18.integrals := by
  intro h
  have h0 : ¬P.powDefined (0 : 𝕜) (-1) := fun h => K.ne_zero _ _ h rfl
  have h1 := ((h env hcs 0 hF).2 (fun _ v => evalF I P (Function.update env "x" 0)
    (IntegrationRec155.rubi477r18.integrals.map Prod.snd).head! * v) (by
      intro i hi
      simp only [IntegrationRec155.rubi477r18, List.mem_singleton] at hi
      subst hi
      simpa [IntegrationRec155.rubi477r18] using (hasDerivAt_id' (0 : 𝕜)).const_mul
        _)).1.self_of_nhds
  simp [IntegrationRec155.rubi477r18, DefinedF, evalF, recEnv, he, h0] at h1

/-- 4.7.7 #18 fails at `F = 2`, `b = c = 1`, `d = 1`, `n = 3`, `a = e = 0`: the result divides by
`e`. -/
theorem rubi477r18_counterexample_holdsF_real : ¬IntegrationRec155.rubi477r18.HoldsF .real := by
  let env : String → ℝ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then 3 else 0
  refine rubi477r18_fails Interp.real PowerExt.real PowerCalc.real env ?_ (by simp [env]) ?_
  · have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [IntegrationRec155.rubi477r18, CondF, DefinedF, evalF, PowerExt.real, Interp.real, env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℝ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
    exact ⟨Or.inl (i2.imp fun _ h => h.1), i2⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExt.real.powDefined 2 v := Or.inl two_pos
    have hs : Real.sin 1 ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'
    have hz : 1 / Real.sin 1 ≠ 0 := one_div_ne_zero hs
    have h3 := PowerCalc.real.int_defined _ (3) hz
    push_cast at h3
    simp [IntegrationRec155.rubi477r18, DefinedF, evalF, env, Function.update, Interp.real, Fn.csc]
    exact ⟨h2, hs, by simpa using h3⟩

/-- 4.7.7 #18 fails over `ℂ` at `F = 2`, `b = c = 1`, `d = 1`, `n = 3`, `a = e = 0`: the result
  divides by
`e`. -/
theorem rubi477r18_counterexample_holdsF_complex : ¬IntegrationRec155.rubi477r18.HoldsF .complex :=
  by
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then 3 else 0
  refine rubi477r18_fails Interp.complex PowerExt.complex PowerCalc.complex env ?_ (by simp [env])
    ?_
  · have hl : Complex.log 2 ≠ 0 := log_two_ne
    simp [IntegrationRec155.rubi477r18, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex,
      env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℂ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
    exact ⟨Or.inl (i2.imp fun _ h => h.1), i2⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExt.complex.powDefined 2 v := Or.inl (Or.inl (by norm_num))
    have hs : Complex.sin 1 ≠ 0 := sin_one_ne
    have hz : 1 / Complex.sin 1 ≠ 0 := one_div_ne_zero hs
    have h3 := PowerCalc.complex.int_defined _ (3) hz
    push_cast at h3
    simp [IntegrationRec155.rubi477r18, DefinedF, evalF, env, Function.update, Interp.complex,
      FnC.csc]
    exact ⟨h2, hs, by simpa using h3⟩

end OSR.Rubi.Section4_7
