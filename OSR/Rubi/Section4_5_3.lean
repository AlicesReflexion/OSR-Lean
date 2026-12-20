module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp48Elementary
public import OSR.Handoff.Lp48ElementaryRepairs
public import OSR.Handoff.Lp52Elementary
public import OSR.Handoff.Lp52ElementaryRepairs
public import OSR.Handoff.NextCscRescale
public import OSR.IntegrationNum1.Secant
public import OSR.IntegrationRec173
public import OSR.IntegrationRec176
public import OSR.IntegrationRec177
public import OSR.IntegrationRec178
public import OSR.IntegrationRec190
public import OSR.IntegrationRec191
public import OSR.IntegrationRec192
public import OSR.IntegrationRec193

@[expose] public section

/-! # RUBI §§4.5.2 to 4.5.11: products of powers of secants

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. Rubi
  4.16.1 numbers. -/

namespace OSR.Rubi.Section4_5_3

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] IntegrationRec173.rubi459r1
  IntegrationRec176.rubi4531r14
  IntegrationRec176.rubi4531r33
  IntegrationRec176.rubi4531r7
  IntegrationRec176.rubi4541r7
  IntegrationRec176.rubi4542r10
  IntegrationRec176.rubi4542r27
  IntegrationRec176.rubi4542r3
  IntegrationRec177.rubi4522r39
  IntegrationRec177.rubi4531r22
  IntegrationRec177.rubi4531r26
  IntegrationRec177.rubi4531r34
  IntegrationRec177.rubi4531r43
  IntegrationRec177.rubi4531r8
  IntegrationRec177.rubi4541r1
  IntegrationRec177.rubi4542r2
  IntegrationRec177.rubi4542r20
  IntegrationRec177.rubi4542r28
  IntegrationRec177.rubi4542r4
  IntegrationRec177.rubi4542r9
  IntegrationRec177.rubi459r2
  IntegrationRec177.rubi459r6
  IntegrationRec178.rubi4522r1
  IntegrationRec178.rubi4531r12
  IntegrationRec178.rubi4531r27
  IntegrationRec178.rubi4531r4
  IntegrationRec178.rubi4541r16
  IntegrationRec178.rubi4541r2
  IntegrationRec178.rubi4541r3
  IntegrationRec178.rubi4542r1
  IntegrationRec178.rubi4542r19
  IntegrationRec178.rubi4542r31
  IntegrationRec178.rubi4542r32
  IntegrationRec178.rubi459r5
  IntegrationRec190.rubi4531r15
  IntegrationRec190.rubi4531r29
  IntegrationRec190.rubi4531r30
  IntegrationRec190.rubi4531r6
  IntegrationRec190.rubi4541r14
  IntegrationRec190.rubi4541r5
  IntegrationRec190.rubi4542r11
  IntegrationRec190.rubi4542r18
  IntegrationRec190.rubi4542r21
  IntegrationRec190.rubi4542r22
  IntegrationRec190.rubi4542r34
  IntegrationRec190.rubi4542r5
  IntegrationRec190.rubi4542r6
  IntegrationRec191.rubi4531r1
  IntegrationRec191.rubi4531r23
  IntegrationRec191.rubi4531r39
  IntegrationRec191.rubi4541r15
  IntegrationRec191.rubi4542r12
  IntegrationRec191.rubi4542r17
  IntegrationRec191.rubi4542r23
  IntegrationRec191.rubi4542r24
  IntegrationRec191.rubi4542r33
  IntegrationRec192.rubi4542r15
  IntegrationRec192.rubi4542r16
  IntegrationRec193.rubi4531r18
  IntegrationRec193.rubi4531r2
  IntegrationRec193.rubi4541r6
  IntegrationRec193.rubi4542r25
  IntegrationRec193.rubi4542r26
  Lp48Elementary.r4521c15
  Lp48Elementary.r4521c16
  Lp48Elementary.r4521c20
  Lp48Elementary.r4521c21
  Lp48Elementary.r4541c12
  Lp48Elementary.r4541c13
  Lp48Elementary.r4541c20
  Lp48Elementary.r4541c21
  Lp52Elementary.r457c23
  Lp52Elementary.r457c24

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem real_trig : (∀ z, HasDerivAt Interp.real.sin (Interp.real.cos z) z) ∧
    (∀ z, HasDerivAt Interp.real.cos (-Interp.real.sin z) z) ∧
      ∀ z, Interp.real.sin z ^ 2 + Interp.real.cos z ^ 2 = 1 :=
  ⟨Real.hasDerivAt_sin, Real.hasDerivAt_cos, Real.sin_sq_add_cos_sq⟩

private theorem complex_trig : (∀ z, HasDerivAt Interp.complex.sin (Interp.complex.cos z) z) ∧
    (∀ z, HasDerivAt Interp.complex.cos (-Interp.complex.sin z) z) ∧
      ∀ z, Interp.complex.sin z ^ 2 + Interp.complex.cos z ^ 2 = 1 :=
  ⟨Complex.hasDerivAt_sin, Complex.hasDerivAt_cos, Complex.sin_sq_add_cos_sq⟩

private theorem real_ord :
    (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.real] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> linarith

private theorem complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

private theorem real_csc (z : ℝ) (h : Interp.real.fnDefined .csc z) : Interp.real.sin z ≠ 0 := h

private theorem complex_csc (z : ℂ) (h : Interp.complex.fnDefined .csc z) :
    Interp.complex.sin z ≠ 0 := h

private theorem hasDerivAt_sin {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) (a b t : 𝕜) :
    HasDerivAt (fun v => I.sin (a + b * v)) (I.cos (a + b * t) * b) t :=
  (trig.1 _).comp t ((((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b))

private theorem hasDerivAt_cos {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) (a b t : 𝕜) :
    HasDerivAt (fun v => I.cos (a + b * v)) (-I.sin (a + b * t) * b) t :=
  (trig.2.1 _).comp t ((((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b))

private theorem real_tri : (∀ z, Interp.real.tan z = Interp.real.sin z * (Interp.real.cos z)⁻¹) ∧
    (∀ z, Interp.real.fn .sec z = (Interp.real.cos z)⁻¹) ∧
      (∀ z, Interp.real.fn .csc z = (Interp.real.sin z)⁻¹) ∧
      (∀ z, Interp.real.cos z ≠ 0 → Interp.real.fnDefined .sec z) ∧
      ∀ z, Interp.real.tanDefined z → Interp.real.cos z ≠ 0 :=
  ⟨fun z => by simpa [Interp.real, div_eq_mul_inv] using Real.tan_eq_sin_div_cos z,
    fun z => by simp [Interp.real, Fn.sec, one_div], fun z => by simp
      [Interp.real, Fn.csc, one_div], fun _ h => h, fun _ h => h⟩

private theorem complex_tri :
    (∀ z, Interp.complex.tan z = Interp.complex.sin z * (Interp.complex.cos z)⁻¹) ∧
    (∀ z, Interp.complex.fn .sec z = (Interp.complex.cos z)⁻¹) ∧
      (∀ z, Interp.complex.fn .csc z = (Interp.complex.sin z)⁻¹) ∧
      (∀ z, Interp.complex.cos z ≠ 0 → Interp.complex.fnDefined .sec z) ∧
      ∀ z, Interp.complex.tanDefined z → Interp.complex.cos z ≠ 0 :=
  ⟨fun z => by simpa [Interp.complex, div_eq_mul_inv] using Complex.tan_eq_sin_div_cos z,
    fun z => by simp [Interp.complex, FnC.sec, one_div], fun z => by simp
      [Interp.complex, FnC.csc, one_div], fun _ h => h, fun _ h => h⟩

private theorem hasDerivAt_tan {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) (a b t : 𝕜) (hc : I.cos (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.tan (a + b * v)) ((I.cos (a + b * t) ^ 2)⁻¹ * b) t := by
  simp only [h]
  refine ((hasDerivAt_sin trig a b t).mul ((hasDerivAt_cos trig a b t).fun_inv hc)).congr_deriv ?_
  have := trig.2.2 (a + b * t)
  field_simp
  linear_combination b * this

private theorem hasDerivAt_sec {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.fn .sec z = (I.cos z)⁻¹) (a b t : 𝕜) (hc : I.cos (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.fn .sec (a + b * v))
      (I.sin (a + b * t) * (I.cos (a + b * t) ^ 2)⁻¹ * b) t := by
  simp only [h]
  refine ((hasDerivAt_cos trig a b t).fun_inv hc).congr_deriv ?_
  field_simp

private theorem hasDerivAt_csc {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.fn .csc z = (I.sin z)⁻¹) (a b t : 𝕜) (hs : I.sin (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.fn .csc (a + b * v))
      (-(I.cos (a + b * t) * (I.sin (a + b * t) ^ 2)⁻¹) * b) t := by
  simp only [h]
  refine ((hasDerivAt_sin trig a b t).fun_inv hs).congr_deriv ?_
  field_simp

private theorem real_ord2 :
    (∀ a, Interp.real.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, Interp.real.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, Interp.real.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, Interp.real.lt 1 a → Interp.real.lt 0 b → ¬a + b + -1 = 0 := by
  simp only [Interp.real]
  refine ⟨fun a h h' => ?_, fun a h => ⟨fun h' => ?_, fun h' => ?_⟩, fun a h h' => ?_,
    fun a b h1 h2 h' => ?_⟩
  · rcases h with h | h <;> linarith
  all_goals linarith

private theorem complex_ord2 :
    (∀ a, Interp.complex.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, Interp.complex.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, Interp.complex.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, Interp.complex.lt 1 a → Interp.complex.lt 0 b → ¬a + b + -1 = 0 := by
  simp only [Interp.complex]
  refine ⟨fun a h h' => ?_, fun a h => ⟨fun h' => ?_, fun h' => ?_⟩, fun a h h' => ?_,
    fun a b h1 h2 h' => ?_⟩
  · have h3 := congrArg Complex.re h'
    rcases h with h | rfl
    · simp at h3 h
      linarith [h.1]
    · norm_num at h3
  · have h3 := congrArg Complex.re h'
    simp at h3 h
    linarith [h.1]
  · have h3 := congrArg Complex.re h'
    simp at h3 h
    linarith [h.1]
  · have h3 := congrArg Complex.re h'
    have h4 : ((-2⁻¹ : ℂ)).re = -2⁻¹ := by norm_num
    simp at h3 h h4
    linarith [h.1]
  · have h3 := congrArg Complex.re h'
    simp at h3 h1 h2
    linarith [h1.1, h2.1]

private theorem real_cotd (z : ℝ) (h : Interp.real.fnDefined .csc z) : Interp.real.fnDefined .cot z
  :=
  h

private theorem real_cot (z : ℝ) :
    Interp.real.fn .cot z = Interp.real.cos z * (Interp.real.sin z)⁻¹ := by
  simpa [Interp.real, div_eq_mul_inv] using Real.cot_eq_cos_div_sin z

private theorem real_cscr (z : ℝ) (h : Interp.real.fnDefined .csc z) :
    Interp.real.fn .csc z ^ 2 = 1 + Interp.real.fn .cot z ^ 2 := by
  rw [real_cot, real_tri.2.2.1]
  have h1 := real_trig.2.2 z
  have h2 : Interp.real.sin z ≠ 0 := h
  field_simp
  linear_combination -h1

private theorem real_cscd (a b t : ℝ) (h : Interp.real.fnDefined .csc (a + b * t)) :
    HasDerivAt (fun v => Interp.real.fn .csc (a + b * v))
      (-(Interp.real.fn .csc (a + b * t) * Interp.real.fn .cot (a + b * t)) * b) t ∧
    HasDerivAt (fun v => Interp.real.fn .cot (a + b * v))
      (-(Interp.real.fn .csc (a + b * t) ^ 2) * b) t := by
  have h2 : Interp.real.sin (a + b * t) ≠ 0 := h
  have h1 := real_trig.2.2 (a + b * t)
  constructor
  · refine (hasDerivAt_csc real_trig real_tri.2.2.1 a b t h2).congr_deriv ?_
    rw [real_cot, real_tri.2.2.1]
    field_simp
  · simp only [real_cot]
    refine ((hasDerivAt_cos real_trig a b t).mul
      ((hasDerivAt_sin real_trig a b t).fun_inv h2)).congr_deriv ?_
    rw [real_tri.2.2.1]
    field_simp
    linear_combination -b * h1

private theorem complex_cotd (z : ℂ) (h : Interp.complex.fnDefined .csc z) :
  Interp.complex.fnDefined .cot z :=
  h

private theorem complex_cot (z : ℂ) :
    Interp.complex.fn .cot z = Interp.complex.cos z * (Interp.complex.sin z)⁻¹ := by
  simpa [Interp.complex, div_eq_mul_inv] using Complex.cot_eq_cos_div_sin z

private theorem complex_cscr (z : ℂ) (h : Interp.complex.fnDefined .csc z) :
    Interp.complex.fn .csc z ^ 2 = 1 + Interp.complex.fn .cot z ^ 2 := by
  rw [complex_cot, complex_tri.2.2.1]
  have h1 := complex_trig.2.2 z
  have h2 : Interp.complex.sin z ≠ 0 := h
  field_simp
  linear_combination -h1

private theorem complex_cscd (a b t : ℂ) (h : Interp.complex.fnDefined .csc (a + b * t)) :
    HasDerivAt (fun v => Interp.complex.fn .csc (a + b * v))
      (-(Interp.complex.fn .csc (a + b * t) * Interp.complex.fn .cot (a + b * t)) * b) t ∧
    HasDerivAt (fun v => Interp.complex.fn .cot (a + b * v))
      (-(Interp.complex.fn .csc (a + b * t) ^ 2) * b) t := by
  have h2 : Interp.complex.sin (a + b * t) ≠ 0 := h
  have h1 := complex_trig.2.2 (a + b * t)
  constructor
  · refine (hasDerivAt_csc complex_trig complex_tri.2.2.1 a b t h2).congr_deriv ?_
    rw [complex_cot, complex_tri.2.2.1]
    field_simp
  · simp only [complex_cot]
    refine ((hasDerivAt_cos complex_trig a b t).mul
      ((hasDerivAt_sin complex_trig a b t).fun_inv h2)).congr_deriv ?_
    rw [complex_tri.2.2.1]
    field_simp
    linear_combination -b * h1

variable [CharZero 𝕜]

private theorem real_dbl (u p : ℝ) (h : PowerExt.real.powDefined u p) :
    PowerExt.real.pow u (2 * p) = PowerExt.real.pow u p ^ 2 := by
  change u ^ (2 * p) = (u ^ p) ^ 2
  rcases h with h | ⟨h, k, rfl⟩
  · rw [two_mul, Real.rpow_add h, pow_two]
  · rw [show (2 : ℝ) * k = ((2 * k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
      Real.rpow_intCast, two_mul, zpow_add₀ h, pow_two]

private theorem complex_dbl (u p : ℂ) (h : PowerExt.complex.powDefined u p) :
    PowerExt.complex.pow u (2 * p) = PowerExt.complex.pow u p ^ 2 := by
  change u ^ (2 * p) = (u ^ p) ^ 2
  exact_mod_cast Complex.cpow_nat_mul u 2 p

/-- 4.5.2.1 #15: lowering `m` by 1. -/
private theorem r4521c15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp48Elementary.r4521c15Nondeg.conditions
      Lp48Elementary.r4521c15Nondeg.body
      Lp48Elementary.r4521c15Nondeg.result Lp48Elementary.r4521c15Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp48Elementary.r4521c15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hl1, he1, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hn2 hg1 hb20 hl1
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hn2 hg1 hb20 hl1
    grind

theorem r4521c15Nondeg_holdsF_real : Lp48Elementary.r4521c15Nondeg.HoldsF .real :=
  r4521c15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_ord

theorem r4521c15Nondeg_holdsF_complex : Lp48Elementary.r4521c15Nondeg.HoldsF .complex :=
  r4521c15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_ord

/-- 4.5.2.1 #16: lowering `m` by 2. -/
private theorem r4521c16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp48Elementary.r4521c16Nondeg.conditions
      Lp48Elementary.r4521c16Nondeg.body
      Lp48Elementary.r4521c16Nondeg.result Lp48Elementary.r4521c16Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp48Elementary.r4521c16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hl1, hn2, -, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hg1 hb20 hl1
  grind

theorem r4521c16Nondeg_holdsF_real : Lp48Elementary.r4521c16Nondeg.HoldsF .real :=
  r4521c16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_ord

theorem r4521c16Nondeg_holdsF_complex : Lp48Elementary.r4521c16Nondeg.HoldsF .complex :=
  r4521c16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_ord

/-- 4.5.2.1 #20: raising `m` by 1. -/
private theorem r4521c20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp48Elementary.r4521c20Nondeg.conditions
      Lp48Elementary.r4521c20Nondeg.body
      Lp48Elementary.r4521c20Nondeg.result Lp48Elementary.r4521c20Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp48Elementary.r4521c20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hl1, he1, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  have hg4 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : 2 * m + 1 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz2
    clear hn1 hn2 hg1 hg2 hg3 hg4 hb20 hl1
    grind
  · field_simp
    subst hw1 hw2 hz2
    clear hn1 hn2 hg1 hg2 hg3 hg4 hb20 hl1
    grind

theorem r4521c20Nondeg_holdsF_real : Lp48Elementary.r4521c20Nondeg.HoldsF .real :=
  r4521c20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_ord

theorem r4521c20Nondeg_holdsF_complex : Lp48Elementary.r4521c20Nondeg.HoldsF .complex :=
  r4521c20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_ord

/-- 4.5.2.1 #21: raising `m` by 1. -/
private theorem r4521c21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp48Elementary.r4521c21Nondeg.conditions
      Lp48Elementary.r4521c21Nondeg.body
      Lp48Elementary.r4521c21Nondeg.result Lp48Elementary.r4521c21Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp48Elementary.r4521c21Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hl1, hn2, -, hn3, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hg1 hb20 hl1
  grind

theorem r4521c21Nondeg_holdsF_real : Lp48Elementary.r4521c21Nondeg.HoldsF .real :=
  r4521c21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_ord

theorem r4521c21Nondeg_holdsF_complex : Lp48Elementary.r4521c21Nondeg.HoldsF .complex :=
  r4521c21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_ord

/-- 4.5.2.2 #1: closed form. -/
private theorem rubi4522r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi4522r1Nondeg.conditions
      IntegrationNum1.rubi4522r1Nondeg.body
      IntegrationNum1.rubi4522r1Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4522r1Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨he1, he2, he3, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, ?_⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (c + d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : c + d * cn = z4 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he2)
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hn4 hb20 hb40
    grind
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hn4 hb20 hb40
    grind

theorem rubi4522r1Nondeg_holdsF_real : IntegrationNum1.rubi4522r1Nondeg.HoldsF .real :=
  rubi4522r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4522r1Nondeg_holdsF_complex : IntegrationNum1.rubi4522r1Nondeg.HoldsF .complex :=
  rubi4522r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

omit [CharZero 𝕜] in
/-- 4.5.2.2 #39: rewriting as another integral. -/
private theorem rubi4522r39Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4522r39Nondeg.conditions
      IntegrationNum1.rubi4522r39Nondeg.body
      IntegrationNum1.rubi4522r39Nondeg.result IntegrationNum1.rubi4522r39Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4522r39Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩, hg1, hg2⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hi
  obtain rfl := (I.toInt?_eq _ _).1 hj
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.fn .csc (e + f * x)) p := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .csc (e + f * x)) i := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.fn .csc (e + f * x)) j := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb4.mono fun x h => cscne _ h
  have e1 (a b z : 𝕜) (h : I.sin z ≠ 0) :
      a + b * I.fn .csc z = (b + a * I.sin z) * (I.sin z)⁻¹ := by
    rw [tri.2.2.1]
    field_simp
    ring
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined (b + a * I.sin (e + f * x)) i :=
    (hb2.and hs).mono fun x h => K.int_defined _ _
      (left_ne_zero_of_mul (e1 _ _ _ h.2 ▸ K.ne_zero _ _ h.1))
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c * I.sin (e + f * x)) j :=
    (hb3.and hs).mono fun x h => K.int_defined _ _
      (left_ne_zero_of_mul (e1 _ _ _ h.2 ▸ K.ne_zero _ _ h.1))
  have hb7 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.fn .csc (e + f * x)) (i + j + p) :=
    hb1.mono fun x h => K.defined_of_eq (i + j) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hs0 := hs.self_of_nhds
  have h10 := K.ne_zero _ _ hb1.self_of_nhds
  have hg0 := left_ne_zero_of_mul h10
  rw [e1 _ _ _ hs0, e1 _ _ _ hs0, K.pow_eq (p := p) (i + j) h10 (by push_cast; ring),
    show (i : 𝕜) + j = ((i + j : ℤ) : 𝕜) by push_cast; ring, tri.2.2.1]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_add₀ hs0, zpow_add₀ hg0]
  have h3 := zpow_ne_zero i hg0
  have h4 := zpow_ne_zero j hg0
  field_simp

theorem rubi4522r39Nondeg_holdsF_real : IntegrationNum1.rubi4522r39Nondeg.HoldsF .real :=
  rubi4522r39Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tri real_csc

theorem rubi4522r39Nondeg_holdsF_complex : IntegrationNum1.rubi4522r39Nondeg.HoldsF .complex :=
  rubi4522r39Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tri complex_csc

/-- 4.5.3.1 #1: raising `n` by 1. -/
private theorem rubi4531r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r1Nondeg.conditions
      IntegrationNum1.rubi4531r1Nondeg.body
      IntegrationNum1.rubi4531r1Nondeg.result IntegrationNum1.rubi4531r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hn3 hg1 hb20
  grind

theorem rubi4531r1Nondeg_holdsF_real : IntegrationNum1.rubi4531r1Nondeg.HoldsF .real :=
  rubi4531r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r1Nondeg_holdsF_complex : IntegrationNum1.rubi4531r1Nondeg.HoldsF .complex :=
  rubi4531r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #2: rewriting as another integral. -/
private theorem rubi4531r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r2Nondeg.conditions
      IntegrationNum1.rubi4531r2Nondeg.body
      IntegrationNum1.rubi4531r2Nondeg.result IntegrationNum1.rubi4531r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi4531r2Nondeg_holdsF_real : IntegrationNum1.rubi4531r2Nondeg.HoldsF .real :=
  rubi4531r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r2Nondeg_holdsF_complex : IntegrationNum1.rubi4531r2Nondeg.HoldsF .complex :=
  rubi4531r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #4: closed form. -/
private theorem rubi4531r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi4531r4Nondeg.conditions
      IntegrationNum1.rubi4531r4Nondeg.body
      IntegrationNum1.rubi4531r4Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r4Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, he1, he2, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, ?_⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const
    _).neg).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz2
    clear hn1 hn2 hn3 hb20
    grind
  · field_simp
    subst hw1 hw2 hz2
    clear hn1 hn2 hn3 hb20
    grind

theorem rubi4531r4Nondeg_holdsF_real : IntegrationNum1.rubi4531r4Nondeg.HoldsF .real :=
  rubi4531r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r4Nondeg_holdsF_complex : IntegrationNum1.rubi4531r4Nondeg.HoldsF .complex :=
  rubi4531r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #6: rewriting as another integral. -/
private theorem rubi4531r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r6Nondeg.conditions
      IntegrationNum1.rubi4531r6Nondeg.body
      IntegrationNum1.rubi4531r6Nondeg.result IntegrationNum1.rubi4531r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, he1, hn2, -, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a * B * m + A * b * (m + 1) = w2 at *
  generalize hw3 : m + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb20
    grind

theorem rubi4531r6Nondeg_holdsF_real : IntegrationNum1.rubi4531r6Nondeg.HoldsF .real :=
  rubi4531r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r6Nondeg_holdsF_complex : IntegrationNum1.rubi4531r6Nondeg.HoldsF .complex :=
  rubi4531r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #7: lowering `m` by 1. -/
private theorem rubi4531r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r7Nondeg.conditions
      IntegrationNum1.rubi4531r7Nondeg.body
      IntegrationNum1.rubi4531r7Nondeg.result IntegrationNum1.rubi4531r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, -, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi4531r7Nondeg_holdsF_real : IntegrationNum1.rubi4531r7Nondeg.HoldsF .real :=
  rubi4531r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r7Nondeg_holdsF_complex : IntegrationNum1.rubi4531r7Nondeg.HoldsF .complex :=
  rubi4531r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #8: raising `m` by 1. -/
private theorem rubi4531r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r8Nondeg.conditions
      IntegrationNum1.rubi4531r8Nondeg.body
      IntegrationNum1.rubi4531r8Nondeg.result IntegrationNum1.rubi4531r8Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r8Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb20
  grind

theorem rubi4531r8Nondeg_holdsF_real : IntegrationNum1.rubi4531r8Nondeg.HoldsF .real :=
  rubi4531r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r8Nondeg_holdsF_complex : IntegrationNum1.rubi4531r8Nondeg.HoldsF .complex :=
  rubi4531r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

omit [CharZero 𝕜] in
/-- 4.5.3.1 #12: splitting into two integrals. -/
private theorem rubi4531r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r12Nondeg.conditions
      IntegrationNum1.rubi4531r12Nondeg.body
      IntegrationNum1.rubi4531r12Nondeg.result IntegrationNum1.rubi4531r12Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r12Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi4531r12Nondeg_holdsF_real : IntegrationNum1.rubi4531r12Nondeg.HoldsF .real :=
  rubi4531r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r12Nondeg_holdsF_complex : IntegrationNum1.rubi4531r12Nondeg.HoldsF .complex :=
  rubi4531r12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #14: raising `m` by 1. -/
private theorem rubi4531r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r14Nondeg.conditions
      IntegrationNum1.rubi4531r14Nondeg.body
      IntegrationNum1.rubi4531r14Nondeg.result IntegrationNum1.rubi4531r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hb20
  grind

theorem rubi4531r14Nondeg_holdsF_real : IntegrationNum1.rubi4531r14Nondeg.HoldsF .real :=
  rubi4531r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r14Nondeg_holdsF_complex : IntegrationNum1.rubi4531r14Nondeg.HoldsF .complex :=
  rubi4531r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #15: rewriting as another integral. -/
private theorem rubi4531r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r15Nondeg.conditions
      IntegrationNum1.rubi4531r15Nondeg.body
      IntegrationNum1.rubi4531r15Nondeg.result IntegrationNum1.rubi4531r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi4531r15Nondeg_holdsF_real : IntegrationNum1.rubi4531r15Nondeg.HoldsF .real :=
  rubi4531r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r15Nondeg_holdsF_complex : IntegrationNum1.rubi4531r15Nondeg.HoldsF .complex :=
  rubi4531r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #18: raising `n` by 1. -/
private theorem rubi4531r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r18Nondeg.conditions
      IntegrationNum1.rubi4531r18Nondeg.body
      IntegrationNum1.rubi4531r18Nondeg.result IntegrationNum1.rubi4531r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, he1, he2, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hg1 hg2 hb20 hb40
    grind
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hg1 hg2 hb20 hb40
    grind

theorem rubi4531r18Nondeg_holdsF_real : IntegrationNum1.rubi4531r18Nondeg.HoldsF .real :=
  rubi4531r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r18Nondeg_holdsF_complex : IntegrationNum1.rubi4531r18Nondeg.HoldsF .complex :=
  rubi4531r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #22: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi4531r22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r22Nondeg.conditions
      IntegrationNum1.rubi4531r22Nondeg.body
      IntegrationNum1.rubi4531r22Nondeg.result IntegrationNum1.rubi4531r22Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r22Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, he1, -, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hg1 hg2 hb20 hb40
    grind
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hg1 hg2 hb20 hb40
    grind

theorem rubi4531r22Nondeg_holdsF_real : IntegrationNum1.rubi4531r22Nondeg.HoldsF .real :=
  rubi4531r22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r22Nondeg_holdsF_complex : IntegrationNum1.rubi4531r22Nondeg.HoldsF .complex :=
  rubi4531r22Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #23: lowering `m` by 1. -/
private theorem rubi4531r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r23Nondeg.conditions
      IntegrationNum1.rubi4531r23Nondeg.body
      IntegrationNum1.rubi4531r23Nondeg.result IntegrationNum1.rubi4531r23Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, he1, -, -, ⟨hn2, hn3⟩, hn4, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hb2m.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : m + n = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz2 hz4
    clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
    grind
  · field_simp
    subst hw1 hw2 hz2 hz4
    clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
    grind

theorem rubi4531r23Nondeg_holdsF_real : IntegrationNum1.rubi4531r23Nondeg.HoldsF .real :=
  rubi4531r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r23Nondeg_holdsF_complex : IntegrationNum1.rubi4531r23Nondeg.HoldsF .complex :=
  rubi4531r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #26: lowering `n` by 1. -/
private theorem rubi4531r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r26Nondeg.conditions
      IntegrationNum1.rubi4531r26Nondeg.body
      IntegrationNum1.rubi4531r26Nondeg.result IntegrationNum1.rubi4531r26Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r26Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, he1, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hb2.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4m.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : m + n = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz2 hz4
    clear hn1 hn2 hn3 hg1 hb20 hb40
    grind
  · field_simp
    subst hw1 hw2 hz2 hz4
    clear hn1 hn2 hn3 hg1 hb20 hb40
    grind

theorem rubi4531r26Nondeg_holdsF_real : IntegrationNum1.rubi4531r26Nondeg.HoldsF .real :=
  rubi4531r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r26Nondeg_holdsF_complex : IntegrationNum1.rubi4531r26Nondeg.HoldsF .complex :=
  rubi4531r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #27: raising `n` by 1. -/
private theorem rubi4531r27Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r27Nondeg.conditions
      IntegrationNum1.rubi4531r27Nondeg.body
      IntegrationNum1.rubi4531r27Nondeg.result IntegrationNum1.rubi4531r27Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r27Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, he1, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hg1 hg2 hb20 hb40
    grind
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hg1 hg2 hb20 hb40
    grind

theorem rubi4531r27Nondeg_holdsF_real : IntegrationNum1.rubi4531r27Nondeg.HoldsF .real :=
  rubi4531r27Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r27Nondeg_holdsF_complex : IntegrationNum1.rubi4531r27Nondeg.HoldsF .complex :=
  rubi4531r27Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #29: raising `n` by 1. -/
private theorem rubi4531r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r29Nondeg.conditions
      IntegrationNum1.rubi4531r29Nondeg.body
      IntegrationNum1.rubi4531r29Nondeg.result IntegrationNum1.rubi4531r29Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r29Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hcs' := hasDerivAt_csc trig tri.2.2.1 e f t hs0
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v))
    hb2p.self_of_nhds ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2
  clear hn1 hn2 hn3 hn4 hn5 hb20 hb2c tri hs0
  grind

theorem rubi4531r29Nondeg_holdsF_real : IntegrationNum1.rubi4531r29Nondeg.HoldsF .real :=
  rubi4531r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri

theorem rubi4531r29Nondeg_holdsF_complex : IntegrationNum1.rubi4531r29Nondeg.HoldsF .complex :=
  rubi4531r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig
    complex_tri

/-- 4.5.3.1 #30: lowering `m` by 2 and raising `n` by 1. -/
private theorem rubi4531r30Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r30Nondeg.conditions
      IntegrationNum1.rubi4531r30Nondeg.body
      IntegrationNum1.rubi4531r30Nondeg.result IntegrationNum1.rubi4531r30Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r30Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, hn2, -, -, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn1 hn2 hn3 hn4 hg1 hb20 hb40
  grind

theorem rubi4531r30Nondeg_holdsF_real : IntegrationNum1.rubi4531r30Nondeg.HoldsF .real :=
  rubi4531r30Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r30Nondeg_holdsF_complex : IntegrationNum1.rubi4531r30Nondeg.HoldsF .complex :=
  rubi4531r30Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #33: raising `m` by 1. -/
private theorem rubi4531r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r33Nondeg.conditions
      IntegrationNum1.rubi4531r33Nondeg.body
      IntegrationNum1.rubi4531r33Nondeg.result IntegrationNum1.rubi4531r33Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r33Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb20
  grind

theorem rubi4531r33Nondeg_holdsF_real : IntegrationNum1.rubi4531r33Nondeg.HoldsF .real :=
  rubi4531r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r33Nondeg_holdsF_complex : IntegrationNum1.rubi4531r33Nondeg.HoldsF .complex :=
  rubi4531r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #34: raising `m` by 1 and lowering `n` by 2. -/
private theorem rubi4531r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r34Nondeg.conditions
      IntegrationNum1.rubi4531r34Nondeg.body
      IntegrationNum1.rubi4531r34Nondeg.result IntegrationNum1.rubi4531r34Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r34Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, hn2, -, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb4n := hb4.mono fun x h => K.defined_add_neg_two h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4n.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_two _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz4
  clear hn1 hn2 hn3 hn4 hn5 hn6 hb20 hb40
  grind

theorem rubi4531r34Nondeg_holdsF_real : IntegrationNum1.rubi4531r34Nondeg.HoldsF .real :=
  rubi4531r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r34Nondeg_holdsF_complex : IntegrationNum1.rubi4531r34Nondeg.HoldsF .complex :=
  rubi4531r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.3.1 #39: raising `n` by 1. -/
private theorem rubi4531r39Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r39Nondeg.conditions
      IntegrationNum1.rubi4531r39Nondeg.body
      IntegrationNum1.rubi4531r39Nondeg.result IntegrationNum1.rubi4531r39Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r39Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn1 hn2 hn3 hn4 hn5 hg1 hb20 hb40
  grind

theorem rubi4531r39Nondeg_holdsF_real : IntegrationNum1.rubi4531r39Nondeg.HoldsF .real :=
  rubi4531r39Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r39Nondeg_holdsF_complex : IntegrationNum1.rubi4531r39Nondeg.HoldsF .complex :=
  rubi4531r39Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

omit [CharZero 𝕜] in
/-- 4.5.3.1 #43: splitting into two integrals. -/
private theorem rubi4531r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4531r43Nondeg.conditions
      IntegrationNum1.rubi4531r43Nondeg.body
      IntegrationNum1.rubi4531r43Nondeg.result IntegrationNum1.rubi4531r43Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4531r43Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb50 := K.ne_of_closed_neg_one hb5.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  generalize hz5 : a + b * cn = z5 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz5
  clear hn1 hn2 hn3 hn4 hb20 hb50
  grind

theorem rubi4531r43Nondeg_holdsF_real : IntegrationNum1.rubi4531r43Nondeg.HoldsF .real :=
  rubi4531r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4531r43Nondeg_holdsF_complex : IntegrationNum1.rubi4531r43Nondeg.HoldsF .complex :=
  rubi4531r43Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.1 #1: raising `m` by 1. -/
private theorem rubi4541r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4541r1Nondeg.conditions
      IntegrationNum1.rubi4541r1Nondeg.body
      IntegrationNum1.rubi4541r1Nondeg.result IntegrationNum1.rubi4541r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4541r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hg1 hb20
  grind

theorem rubi4541r1Nondeg_holdsF_real : IntegrationNum1.rubi4541r1Nondeg.HoldsF .real :=
  rubi4541r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4541r1Nondeg_holdsF_complex : IntegrationNum1.rubi4541r1Nondeg.HoldsF .complex :=
  rubi4541r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.1 #2: raising `m` by 1. -/
private theorem rubi4541r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4541r2Nondeg.conditions
      IntegrationNum1.rubi4541r2Nondeg.body
      IntegrationNum1.rubi4541r2Nondeg.result IntegrationNum1.rubi4541r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4541r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hg1 hb20
  grind

theorem rubi4541r2Nondeg_holdsF_real : IntegrationNum1.rubi4541r2Nondeg.HoldsF .real :=
  rubi4541r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4541r2Nondeg_holdsF_complex : IntegrationNum1.rubi4541r2Nondeg.HoldsF .complex :=
  rubi4541r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.1 #3: closed form. -/
private theorem rubi4541r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi4541r3Nondeg.conditions
      IntegrationNum1.rubi4541r3Nondeg.body
      IntegrationNum1.rubi4541r3Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4541r3Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, ?_⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hn2 hb20
  grind

theorem rubi4541r3Nondeg_holdsF_real : IntegrationNum1.rubi4541r3Nondeg.HoldsF .real :=
  rubi4541r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4541r3Nondeg_holdsF_complex : IntegrationNum1.rubi4541r3Nondeg.HoldsF .complex :=
  rubi4541r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.1 #5: raising `m` by 2. -/
private theorem rubi4541r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4541r5Nondeg.conditions
      IntegrationNum1.rubi4541r5Nondeg.body
      IntegrationNum1.rubi4541r5Nondeg.result IntegrationNum1.rubi4541r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4541r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_two _ hb20]
  generalize P.pow (b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  generalize hw1 : C * m + A * (m + 1) = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hn3 hg1 hg2 hb20
  grind

theorem rubi4541r5Nondeg_holdsF_real : IntegrationNum1.rubi4541r5Nondeg.HoldsF .real :=
  rubi4541r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4541r5Nondeg_holdsF_complex : IntegrationNum1.rubi4541r5Nondeg.HoldsF .complex :=
  rubi4541r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.1 #6: rewriting as another integral. -/
private theorem rubi4541r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4541r6Nondeg.conditions
      IntegrationNum1.rubi4541r6Nondeg.body
      IntegrationNum1.rubi4541r6Nondeg.result IntegrationNum1.rubi4541r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4541r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  generalize hw1 : C * m + A * (m + 1) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi4541r6Nondeg_holdsF_real : IntegrationNum1.rubi4541r6Nondeg.HoldsF .real :=
  rubi4541r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4541r6Nondeg_holdsF_complex : IntegrationNum1.rubi4541r6Nondeg.HoldsF .complex :=
  rubi4541r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

omit [CharZero 𝕜] in
/-- 4.5.4.1 #7: splitting into two integrals. -/
private theorem rubi4541r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4541r7Nondeg.conditions
      IntegrationNum1.rubi4541r7Nondeg.body
      IntegrationNum1.rubi4541r7Nondeg.result IntegrationNum1.rubi4541r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4541r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn1 := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add h2).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hb20
  grind

theorem rubi4541r7Nondeg_holdsF_real : IntegrationNum1.rubi4541r7Nondeg.HoldsF .real :=
  rubi4541r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4541r7Nondeg_holdsF_complex : IntegrationNum1.rubi4541r7Nondeg.HoldsF .complex :=
  rubi4541r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.1 #12: raising `m` by 1. -/
private theorem r4541c12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    AntiderivRecHoldsF I P "x" Lp48Elementary.r4541c12Nondeg.conditions
      Lp48Elementary.r4541c12Nondeg.body
      Lp48Elementary.r4541c12Nondeg.result Lp48Elementary.r4541c12Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp48Elementary.r4541c12Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hx : ¬2 * m + 1 = 0 := ord2.2.2.1 _ hcs.2.1
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, -, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind

theorem r4541c12Nondeg_holdsF_real : Lp48Elementary.r4541c12Nondeg.HoldsF .real :=
  r4541c12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_ord2

theorem r4541c12Nondeg_holdsF_complex : Lp48Elementary.r4541c12Nondeg.HoldsF .complex :=
  r4541c12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_ord2

/-- 4.5.4.1 #13: raising `m` by 1. -/
private theorem r4541c13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    AntiderivRecHoldsF I P "x" Lp48Elementary.r4541c13Nondeg.conditions
      Lp48Elementary.r4541c13Nondeg.body
      Lp48Elementary.r4541c13Nondeg.result Lp48Elementary.r4541c13Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp48Elementary.r4541c13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hx : ¬2 * m + 1 = 0 := ord2.2.2.1 _ hcs.2.1
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, -, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind

theorem r4541c13Nondeg_holdsF_real : Lp48Elementary.r4541c13Nondeg.HoldsF .real :=
  r4541c13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_ord2

theorem r4541c13Nondeg_holdsF_complex : Lp48Elementary.r4541c13Nondeg.HoldsF .complex :=
  r4541c13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_ord2

/-- 4.5.4.1 #14: rewriting as another integral. -/
private theorem rubi4541r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4541r14Nondeg.conditions
      IntegrationNum1.rubi4541r14Nondeg.body
      IntegrationNum1.rubi4541r14Nondeg.result IntegrationNum1.rubi4541r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4541r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, -, ⟨hn1, hn2⟩, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hn2 hn3 hn4 hb20
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hn2 hn3 hn4 hb20
    grind

theorem rubi4541r14Nondeg_holdsF_real : IntegrationNum1.rubi4541r14Nondeg.HoldsF .real :=
  rubi4541r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4541r14Nondeg_holdsF_complex : IntegrationNum1.rubi4541r14Nondeg.HoldsF .complex :=
  rubi4541r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.1 #15: rewriting as another integral. -/
private theorem rubi4541r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4541r15Nondeg.conditions
      IntegrationNum1.rubi4541r15Nondeg.body
      IntegrationNum1.rubi4541r15Nondeg.result IntegrationNum1.rubi4541r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4541r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, -, ⟨hn1, hn2⟩, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hn2 hn3 hn4 hb20
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hn2 hn3 hn4 hb20
    grind

theorem rubi4541r15Nondeg_holdsF_real : IntegrationNum1.rubi4541r15Nondeg.HoldsF .real :=
  rubi4541r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4541r15Nondeg_holdsF_complex : IntegrationNum1.rubi4541r15Nondeg.HoldsF .complex :=
  rubi4541r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.1 #16: lowering `m` by 1. -/
private theorem rubi4541r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4541r16Nondeg.conditions
      IntegrationNum1.rubi4541r16Nondeg.body
      IntegrationNum1.rubi4541r16Nondeg.result IntegrationNum1.rubi4541r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4541r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi4541r16Nondeg_holdsF_real : IntegrationNum1.rubi4541r16Nondeg.HoldsF .real :=
  rubi4541r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4541r16Nondeg_holdsF_complex : IntegrationNum1.rubi4541r16Nondeg.HoldsF .complex :=
  rubi4541r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.1 #20: raising `m` by 1. -/
private theorem r4541c20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp48Elementary.r4541c20Nondeg.conditions
      Lp48Elementary.r4541c20Nondeg.body
      Lp48Elementary.r4541c20Nondeg.result Lp48Elementary.r4541c20Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp48Elementary.r4541c20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hg1 hb20 hl1
  grind

theorem r4541c20Nondeg_holdsF_real : Lp48Elementary.r4541c20Nondeg.HoldsF .real :=
  r4541c20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_ord

theorem r4541c20Nondeg_holdsF_complex : Lp48Elementary.r4541c20Nondeg.HoldsF .complex :=
  r4541c20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_ord

/-- 4.5.4.1 #21: raising `m` by 1. -/
private theorem r4541c21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp48Elementary.r4541c21Nondeg.conditions
      Lp48Elementary.r4541c21Nondeg.body
      Lp48Elementary.r4541c21Nondeg.result Lp48Elementary.r4541c21Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp48Elementary.r4541c21Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hg1 hb20 hl1
  grind

theorem r4541c21Nondeg_holdsF_real : Lp48Elementary.r4541c21Nondeg.HoldsF .real :=
  r4541c21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_ord

theorem r4541c21Nondeg_holdsF_complex : Lp48Elementary.r4541c21Nondeg.HoldsF .complex :=
  r4541c21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_ord

/-- 4.5.4.2 #1: raising `m` by 1. -/
private theorem rubi4542r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r1Nondeg.conditions
      IntegrationNum1.rubi4542r1Nondeg.body
      IntegrationNum1.rubi4542r1Nondeg.result IntegrationNum1.rubi4542r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (c + d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : c + d * cn = z4 at *
  field_simp
  subst hz2 hz4
  clear hn1 hg1 hb20 hb40
  grind

theorem rubi4542r1Nondeg_holdsF_real : IntegrationNum1.rubi4542r1Nondeg.HoldsF .real :=
  rubi4542r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r1Nondeg_holdsF_complex : IntegrationNum1.rubi4542r1Nondeg.HoldsF .complex :=
  rubi4542r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #2: raising `m` by 1. -/
private theorem rubi4542r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r2Nondeg.conditions
      IntegrationNum1.rubi4542r2Nondeg.body
      IntegrationNum1.rubi4542r2Nondeg.result IntegrationNum1.rubi4542r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (c + d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : c + d * cn = z4 at *
  field_simp
  subst hz2 hz4
  clear hn1 hg1 hb20 hb40
  grind

theorem rubi4542r2Nondeg_holdsF_real : IntegrationNum1.rubi4542r2Nondeg.HoldsF .real :=
  rubi4542r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r2Nondeg_holdsF_complex : IntegrationNum1.rubi4542r2Nondeg.HoldsF .complex :=
  rubi4542r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #3: raising `n` by 1. -/
private theorem rubi4542r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r3Nondeg.conditions
      IntegrationNum1.rubi4542r3Nondeg.body
      IntegrationNum1.rubi4542r3Nondeg.result IntegrationNum1.rubi4542r3Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r3Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hn2 hg1 hb20
  grind

theorem rubi4542r3Nondeg_holdsF_real : IntegrationNum1.rubi4542r3Nondeg.HoldsF .real :=
  rubi4542r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r3Nondeg_holdsF_complex : IntegrationNum1.rubi4542r3Nondeg.HoldsF .complex :=
  rubi4542r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #4: raising `n` by 1. -/
private theorem rubi4542r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r4Nondeg.conditions
      IntegrationNum1.rubi4542r4Nondeg.body
      IntegrationNum1.rubi4542r4Nondeg.result IntegrationNum1.rubi4542r4Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r4Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hn2 hg1 hb20
  grind

theorem rubi4542r4Nondeg_holdsF_real : IntegrationNum1.rubi4542r4Nondeg.HoldsF .real :=
  rubi4542r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r4Nondeg_holdsF_complex : IntegrationNum1.rubi4542r4Nondeg.HoldsF .complex :=
  rubi4542r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #5: rewriting as another integral. -/
private theorem rubi4542r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r5Nondeg.conditions
      IntegrationNum1.rubi4542r5Nondeg.body
      IntegrationNum1.rubi4542r5Nondeg.result IntegrationNum1.rubi4542r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((((hcs').const_mul _).mul hco).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hb2.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  generalize hw1 : n + 2 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hb20
  grind

theorem rubi4542r5Nondeg_holdsF_real : IntegrationNum1.rubi4542r5Nondeg.HoldsF .real :=
  rubi4542r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r5Nondeg_holdsF_complex : IntegrationNum1.rubi4542r5Nondeg.HoldsF .complex :=
  rubi4542r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #6: rewriting as another integral. -/
private theorem rubi4542r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r6Nondeg.conditions
      IntegrationNum1.rubi4542r6Nondeg.body
      IntegrationNum1.rubi4542r6Nondeg.result IntegrationNum1.rubi4542r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((((hcs').const_mul _).mul hco).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hb2.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  generalize hw1 : n + 2 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hb20
  grind

theorem rubi4542r6Nondeg_holdsF_real : IntegrationNum1.rubi4542r6Nondeg.HoldsF .real :=
  rubi4542r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r6Nondeg_holdsF_complex : IntegrationNum1.rubi4542r6Nondeg.HoldsF .complex :=
  rubi4542r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #9: raising `m` by 1. -/
private theorem rubi4542r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r9Nondeg.conditions
      IntegrationNum1.rubi4542r9Nondeg.body
      IntegrationNum1.rubi4542r9Nondeg.result IntegrationNum1.rubi4542r9Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb20
  grind

theorem rubi4542r9Nondeg_holdsF_real : IntegrationNum1.rubi4542r9Nondeg.HoldsF .real :=
  rubi4542r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r9Nondeg_holdsF_complex : IntegrationNum1.rubi4542r9Nondeg.HoldsF .complex :=
  rubi4542r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #10: raising `m` by 1. -/
private theorem rubi4542r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r10Nondeg.conditions
      IntegrationNum1.rubi4542r10Nondeg.body
      IntegrationNum1.rubi4542r10Nondeg.result IntegrationNum1.rubi4542r10Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb20
  grind

theorem rubi4542r10Nondeg_holdsF_real : IntegrationNum1.rubi4542r10Nondeg.HoldsF .real :=
  rubi4542r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r10Nondeg_holdsF_complex : IntegrationNum1.rubi4542r10Nondeg.HoldsF .complex :=
  rubi4542r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #11: rewriting as another integral. -/
private theorem rubi4542r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r11Nondeg.conditions
      IntegrationNum1.rubi4542r11Nondeg.body
      IntegrationNum1.rubi4542r11Nondeg.result IntegrationNum1.rubi4542r11Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r11Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : m + 2 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi4542r11Nondeg_holdsF_real : IntegrationNum1.rubi4542r11Nondeg.HoldsF .real :=
  rubi4542r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r11Nondeg_holdsF_complex : IntegrationNum1.rubi4542r11Nondeg.HoldsF .complex :=
  rubi4542r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #12: rewriting as another integral. -/
private theorem rubi4542r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r12Nondeg.conditions
      IntegrationNum1.rubi4542r12Nondeg.body
      IntegrationNum1.rubi4542r12Nondeg.result IntegrationNum1.rubi4542r12Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r12Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : m + 2 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi4542r12Nondeg_holdsF_real : IntegrationNum1.rubi4542r12Nondeg.HoldsF .real :=
  rubi4542r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r12Nondeg_holdsF_complex : IntegrationNum1.rubi4542r12Nondeg.HoldsF .complex :=
  rubi4542r12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #15: raising `n` by 1. -/
private theorem rubi4542r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r15Nondeg.conditions
      IntegrationNum1.rubi4542r15Nondeg.body
      IntegrationNum1.rubi4542r15Nondeg.result IntegrationNum1.rubi4542r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, -, -, ⟨hn1, hn2⟩, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz2 hz4
    clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
    grind
  · field_simp
    subst hz2 hz4
    clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
    grind

theorem rubi4542r15Nondeg_holdsF_real : IntegrationNum1.rubi4542r15Nondeg.HoldsF .real :=
  rubi4542r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r15Nondeg_holdsF_complex : IntegrationNum1.rubi4542r15Nondeg.HoldsF .complex :=
  rubi4542r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #16: raising `n` by 1. -/
private theorem rubi4542r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r16Nondeg.conditions
      IntegrationNum1.rubi4542r16Nondeg.body
      IntegrationNum1.rubi4542r16Nondeg.result IntegrationNum1.rubi4542r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, -, -, ⟨⟨hn1, hn2⟩, hn3⟩, hn4, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz2 hz4
    clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
    grind
  · field_simp
    subst hz2 hz4
    clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
    grind

theorem rubi4542r16Nondeg_holdsF_real : IntegrationNum1.rubi4542r16Nondeg.HoldsF .real :=
  rubi4542r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r16Nondeg_holdsF_complex : IntegrationNum1.rubi4542r16Nondeg.HoldsF .complex :=
  rubi4542r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #17: rewriting as another integral. -/
private theorem rubi4542r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r17Nondeg.conditions
      IntegrationNum1.rubi4542r17Nondeg.body
      IntegrationNum1.rubi4542r17Nondeg.result IntegrationNum1.rubi4542r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, -, -, hn1, ⟨hn2, hn3⟩, hn4, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hb2.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : m + n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
    grind
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
    grind

theorem rubi4542r17Nondeg_holdsF_real : IntegrationNum1.rubi4542r17Nondeg.HoldsF .real :=
  rubi4542r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r17Nondeg_holdsF_complex : IntegrationNum1.rubi4542r17Nondeg.HoldsF .complex :=
  rubi4542r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #18: rewriting as another integral. -/
private theorem rubi4542r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r18Nondeg.conditions
      IntegrationNum1.rubi4542r18Nondeg.body
      IntegrationNum1.rubi4542r18Nondeg.result IntegrationNum1.rubi4542r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, -, -, hn1, ⟨hn2, hn3⟩, hn4, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hb2.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : m + n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
    grind
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
    grind

theorem rubi4542r18Nondeg_holdsF_real : IntegrationNum1.rubi4542r18Nondeg.HoldsF .real :=
  rubi4542r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r18Nondeg_holdsF_complex : IntegrationNum1.rubi4542r18Nondeg.HoldsF .complex :=
  rubi4542r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #19: raising `m` by 1. -/
private theorem rubi4542r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r19Nondeg.conditions
      IntegrationNum1.rubi4542r19Nondeg.body
      IntegrationNum1.rubi4542r19Nondeg.result IntegrationNum1.rubi4542r19Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r19Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hn5 hg1 hb20
  grind

theorem rubi4542r19Nondeg_holdsF_real : IntegrationNum1.rubi4542r19Nondeg.HoldsF .real :=
  rubi4542r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r19Nondeg_holdsF_complex : IntegrationNum1.rubi4542r19Nondeg.HoldsF .complex :=
  rubi4542r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #20: raising `m` by 1. -/
private theorem rubi4542r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r20Nondeg.conditions
      IntegrationNum1.rubi4542r20Nondeg.body
      IntegrationNum1.rubi4542r20Nondeg.result IntegrationNum1.rubi4542r20Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hn5 hg1 hb20
  grind

theorem rubi4542r20Nondeg_holdsF_real : IntegrationNum1.rubi4542r20Nondeg.HoldsF .real :=
  rubi4542r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r20Nondeg_holdsF_complex : IntegrationNum1.rubi4542r20Nondeg.HoldsF .complex :=
  rubi4542r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #21: rewriting as another integral. -/
private theorem rubi4542r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r21Nondeg.conditions
      IntegrationNum1.rubi4542r21Nondeg.body
      IntegrationNum1.rubi4542r21Nondeg.result IntegrationNum1.rubi4542r21Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r21Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((((hcs').const_mul _).mul hco).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hb2p.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 3 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi4542r21Nondeg_holdsF_real : IntegrationNum1.rubi4542r21Nondeg.HoldsF .real :=
  rubi4542r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r21Nondeg_holdsF_complex : IntegrationNum1.rubi4542r21Nondeg.HoldsF .complex :=
  rubi4542r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #22: rewriting as another integral. -/
private theorem rubi4542r22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r22Nondeg.conditions
      IntegrationNum1.rubi4542r22Nondeg.body
      IntegrationNum1.rubi4542r22Nondeg.result IntegrationNum1.rubi4542r22Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r22Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((((hcs').const_mul _).mul hco).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hb2p.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 3 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi4542r22Nondeg_holdsF_real : IntegrationNum1.rubi4542r22Nondeg.HoldsF .real :=
  rubi4542r22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r22Nondeg_holdsF_complex : IntegrationNum1.rubi4542r22Nondeg.HoldsF .complex :=
  rubi4542r22Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #23: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi4542r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r23Nondeg.conditions
      IntegrationNum1.rubi4542r23Nondeg.body
      IntegrationNum1.rubi4542r23Nondeg.result IntegrationNum1.rubi4542r23Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, -, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hn3 hg1 hb20 hb40
  grind

theorem rubi4542r23Nondeg_holdsF_real : IntegrationNum1.rubi4542r23Nondeg.HoldsF .real :=
  rubi4542r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r23Nondeg_holdsF_complex : IntegrationNum1.rubi4542r23Nondeg.HoldsF .complex :=
  rubi4542r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #24: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi4542r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r24Nondeg.conditions
      IntegrationNum1.rubi4542r24Nondeg.body
      IntegrationNum1.rubi4542r24Nondeg.result IntegrationNum1.rubi4542r24Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r24Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, -, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hn3 hg1 hb20 hb40
  grind

theorem rubi4542r24Nondeg_holdsF_real : IntegrationNum1.rubi4542r24Nondeg.HoldsF .real :=
  rubi4542r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r24Nondeg_holdsF_complex : IntegrationNum1.rubi4542r24Nondeg.HoldsF .complex :=
  rubi4542r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #25: lowering `m` by 1. -/
private theorem rubi4542r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r25Nondeg.conditions
      IntegrationNum1.rubi4542r25Nondeg.body
      IntegrationNum1.rubi4542r25Nondeg.result IntegrationNum1.rubi4542r25Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r25Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, -, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hb2.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn1 hn2 hn3 hb20 hb40
  grind

theorem rubi4542r25Nondeg_holdsF_real : IntegrationNum1.rubi4542r25Nondeg.HoldsF .real :=
  rubi4542r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r25Nondeg_holdsF_complex : IntegrationNum1.rubi4542r25Nondeg.HoldsF .complex :=
  rubi4542r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #26: lowering `m` by 1. -/
private theorem rubi4542r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r26Nondeg.conditions
      IntegrationNum1.rubi4542r26Nondeg.body
      IntegrationNum1.rubi4542r26Nondeg.result IntegrationNum1.rubi4542r26Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r26Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, -, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hb2.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn1 hn2 hn3 hb20 hb40
  grind

theorem rubi4542r26Nondeg_holdsF_real : IntegrationNum1.rubi4542r26Nondeg.HoldsF .real :=
  rubi4542r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r26Nondeg_holdsF_complex : IntegrationNum1.rubi4542r26Nondeg.HoldsF .complex :=
  rubi4542r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #27: raising `m` by 1 and lowering `n` by 1. -/
private theorem rubi4542r27Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r27Nondeg.conditions
      IntegrationNum1.rubi4542r27Nondeg.body
      IntegrationNum1.rubi4542r27Nondeg.result IntegrationNum1.rubi4542r27Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r27Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, -, -, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hb2p.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4m.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
  grind

theorem rubi4542r27Nondeg_holdsF_real : IntegrationNum1.rubi4542r27Nondeg.HoldsF .real :=
  rubi4542r27Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r27Nondeg_holdsF_complex : IntegrationNum1.rubi4542r27Nondeg.HoldsF .complex :=
  rubi4542r27Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #28: raising `m` by 1 and lowering `n` by 1. -/
private theorem rubi4542r28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r28Nondeg.conditions
      IntegrationNum1.rubi4542r28Nondeg.body
      IntegrationNum1.rubi4542r28Nondeg.result IntegrationNum1.rubi4542r28Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r28Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, -, -, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hb2p.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4m.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
  grind

theorem rubi4542r28Nondeg_holdsF_real : IntegrationNum1.rubi4542r28Nondeg.HoldsF .real :=
  rubi4542r28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r28Nondeg_holdsF_complex : IntegrationNum1.rubi4542r28Nondeg.HoldsF .complex :=
  rubi4542r28Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #31: lowering `n` by 1. -/
private theorem rubi4542r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r31Nondeg.conditions
      IntegrationNum1.rubi4542r31Nondeg.body
      IntegrationNum1.rubi4542r31Nondeg.result IntegrationNum1.rubi4542r31Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r31Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hb2p.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4m.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn1 hn2 hn3 hn4 hb20 hb40
  grind

theorem rubi4542r31Nondeg_holdsF_real : IntegrationNum1.rubi4542r31Nondeg.HoldsF .real :=
  rubi4542r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r31Nondeg_holdsF_complex : IntegrationNum1.rubi4542r31Nondeg.HoldsF .complex :=
  rubi4542r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #32: lowering `n` by 1. -/
private theorem rubi4542r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r32Nondeg.conditions
      IntegrationNum1.rubi4542r32Nondeg.body
      IntegrationNum1.rubi4542r32Nondeg.result IntegrationNum1.rubi4542r32Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r32Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hb2p.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4m.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn1 hn2 hn3 hn4 hb20 hb40
  grind

theorem rubi4542r32Nondeg_holdsF_real : IntegrationNum1.rubi4542r32Nondeg.HoldsF .real :=
  rubi4542r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r32Nondeg_holdsF_complex : IntegrationNum1.rubi4542r32Nondeg.HoldsF .complex :=
  rubi4542r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #33: raising `n` by 1. -/
private theorem rubi4542r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r33Nondeg.conditions
      IntegrationNum1.rubi4542r33Nondeg.body
      IntegrationNum1.rubi4542r33Nondeg.result IntegrationNum1.rubi4542r33Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r33Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hn3 hn4 hg1 hb20 hb40
  grind

theorem rubi4542r33Nondeg_holdsF_real : IntegrationNum1.rubi4542r33Nondeg.HoldsF .real :=
  rubi4542r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r33Nondeg_holdsF_complex : IntegrationNum1.rubi4542r33Nondeg.HoldsF .complex :=
  rubi4542r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.4.2 #34: raising `n` by 1. -/
private theorem rubi4542r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4542r34Nondeg.conditions
      IntegrationNum1.rubi4542r34Nondeg.body
      IntegrationNum1.rubi4542r34Nondeg.result IntegrationNum1.rubi4542r34Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4542r34Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hn3 hn4 hg1 hb20 hb40
  grind

theorem rubi4542r34Nondeg_holdsF_real : IntegrationNum1.rubi4542r34Nondeg.HoldsF .real :=
  rubi4542r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4542r34Nondeg_holdsF_complex : IntegrationNum1.rubi4542r34Nondeg.HoldsF .complex :=
  rubi4542r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.7 #23: lowering `m` by 2. -/
private theorem r457c23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp52Elementary.r457c23Nondeg.conditions
      Lp52Elementary.r457c23Nondeg.body
      Lp52Elementary.r457c23Nondeg.result Lp52Elementary.r457c23Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp52Elementary.r457c23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hW := right_ne_zero_of_mul hb50
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hb5c := left_ne_zero_of_mul hb50
  have ht := hasDerivAt_tan trig tri.1 e f t hc0
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => d * I.tan (e + f * v)) hb2m.self_of_nhds
    (ht.const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => b * P.pow (c * I.fn Op1.sec (e + f * v)) n) hb5.self_of_nhds
    ((K.hasDerivAt_comp' (f := fun v => c * I.fn Op1.sec (e + f * v)) hb4.self_of_nhds
    (hse.const_mul _)).const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (b * P.pow (c * I.fn Op1.sec (e + f * t)) n) p = W5
  generalize P.pow (c * I.fn Op1.sec (e + f * t)) n = W4 at hW ⊢
  generalize P.pow (d * I.tan (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : p * n + m + -1 = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hb20 hb40 hb50 hb2c hb4c hb5c hl1 tri hc0 hs0
  grind

theorem r457c23Nondeg_holdsF_real : Lp52Elementary.r457c23Nondeg.HoldsF .real :=
  r457c23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r457c23Nondeg_holdsF_complex : Lp52Elementary.r457c23Nondeg.HoldsF .complex :=
  r457c23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- 4.5.7 #24: raising `m` by 2. -/
private theorem r457c24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp52Elementary.r457c24Nondeg.conditions
      Lp52Elementary.r457c24Nondeg.body
      Lp52Elementary.r457c24Nondeg.result Lp52Elementary.r457c24Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp52Elementary.r457c24Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  have hW := right_ne_zero_of_mul hb50
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hb5c := left_ne_zero_of_mul hb50
  have ht := hasDerivAt_tan trig tri.1 e f t hc0
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  refine ((((K.hasDerivAt_comp' (f := fun v => d * I.tan (e + f * v)) hb2p.self_of_nhds
    (ht.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => b * P.pow
    (c * I.fn Op1.sec (e + f * v)) n) hb5.self_of_nhds ((K.hasDerivAt_comp'
    (f := fun v => c * I.fn Op1.sec (e + f * v)) hb4.self_of_nhds (hse.const_mul _)).const_mul
    _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_two _ hb20]
  generalize P.pow (b * P.pow (c * I.fn Op1.sec (e + f * t)) n) p = W5
  generalize P.pow (c * I.fn Op1.sec (e + f * t)) n = W4 at hW ⊢
  generalize P.pow (d * I.tan (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : p * n + m + 1 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2
  clear hn1 hn2 hg1 hg2 hg3 hb20 hb40 hb50 hb2c hb4c hb5c hl1 tri hc0 hs0
  grind

theorem r457c24Nondeg_holdsF_real : Lp52Elementary.r457c24Nondeg.HoldsF .real :=
  r457c24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r457c24Nondeg_holdsF_complex : Lp52Elementary.r457c24Nondeg.HoldsF .complex :=
  r457c24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- 4.5.9 #1: rewriting as another integral. -/
private theorem rubi459r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi459r1Nondeg.conditions
      IntegrationNum1.rubi459r1Nondeg.body
      IntegrationNum1.rubi459r1Nondeg.result IntegrationNum1.rubi459r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi459r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sec (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .sec (d + e * x)) n +
      c * P.pow (I.fn .sec (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .sec (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .sec (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi459r1Nondeg_holdsF_real : IntegrationNum1.rubi459r1Nondeg.HoldsF .real :=
  rubi459r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_dbl

theorem rubi459r1Nondeg_holdsF_complex : IntegrationNum1.rubi459r1Nondeg.HoldsF .complex :=
  rubi459r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_dbl

/-- 4.5.9 #2: rewriting as another integral. -/
private theorem rubi459r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi459r2Nondeg.conditions
      IntegrationNum1.rubi459r2Nondeg.body
      IntegrationNum1.rubi459r2Nondeg.result IntegrationNum1.rubi459r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi459r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csc (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .csc (d + e * x)) n +
      c * P.pow (I.fn .csc (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .csc (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .csc (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi459r2Nondeg_holdsF_real : IntegrationNum1.rubi459r2Nondeg.HoldsF .real :=
  rubi459r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_dbl

theorem rubi459r2Nondeg_holdsF_complex : IntegrationNum1.rubi459r2Nondeg.HoldsF .complex :=
  rubi459r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_dbl

/-- 4.5.9 #5: rewriting as another integral. -/
private theorem rubi459r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi459r5Nondeg.conditions
      IntegrationNum1.rubi459r5Nondeg.body
      IntegrationNum1.rubi459r5Nondeg.result IntegrationNum1.rubi459r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi459r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sec (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .sec (d + e * x)) n +
      c * P.pow (I.fn .sec (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .sec (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .sec (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi459r5Nondeg_holdsF_real : IntegrationNum1.rubi459r5Nondeg.HoldsF .real :=
  rubi459r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_dbl

theorem rubi459r5Nondeg_holdsF_complex : IntegrationNum1.rubi459r5Nondeg.HoldsF .complex :=
  rubi459r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_dbl

/-- 4.5.9 #6: rewriting as another integral. -/
private theorem rubi459r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi459r6Nondeg.conditions
      IntegrationNum1.rubi459r6Nondeg.body
      IntegrationNum1.rubi459r6Nondeg.result IntegrationNum1.rubi459r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi459r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csc (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .csc (d + e * x)) n +
      c * P.pow (I.fn .csc (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .csc (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .csc (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi459r6Nondeg_holdsF_real : IntegrationNum1.rubi459r6Nondeg.HoldsF .real :=
  rubi459r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_dbl

theorem rubi459r6Nondeg_holdsF_complex : IntegrationNum1.rubi459r6Nondeg.HoldsF .complex :=
  rubi459r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_dbl

end OSR.Rubi.Section4_5_3
