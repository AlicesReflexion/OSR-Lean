module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp40Elementary
public import OSR.Handoff.Lp40ElementaryExtra
public import OSR.Handoff.Lp41Elementary
public import OSR.Handoff.Lp43Elementary
public import OSR.Handoff.Lp47Elementary
public import OSR.Handoff.Lp47ElementaryRepairs
public import OSR.Handoff.Lp49Elementary
public import OSR.Handoff.Lp49ElementaryReal
public import OSR.Handoff.Lp50Elementary
public import OSR.Handoff.Lp50ElementaryRepairs
public import OSR.Handoff.Lp54TangentRules
public import OSR.IntegrationNum1.Tangent
public import OSR.IntegrationRec173
public import OSR.IntegrationRec174
public import OSR.IntegrationRec175
public import OSR.IntegrationRec177
public import OSR.IntegrationRec178
public import OSR.IntegrationRec190
public import OSR.IntegrationRec191
public import OSR.IntegrationRec192
public import OSR.IntegrationRec193
public import OSR.IntegrationRec194
public import OSR.IntegrationRec195
public import OSR.IntegrationRec196

@[expose] public section

/-! # RUBI §4.3: powers of `a + b tan`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. Rubi
  4.16.1 numbers. -/

namespace OSR.Rubi.Section4_3

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] IntegrationRec173.rubi4312r23
  IntegrationRec174.rubi4310r5
  IntegrationRec174.rubi4311r1
  IntegrationRec174.rubi4311r10
  IntegrationRec174.rubi4311r6
  IntegrationRec174.rubi4321r8
  IntegrationRec174.rubi4341r13
  IntegrationRec174.rubi4341r3
  IntegrationRec174.rubi4342r1
  IntegrationRec174.rubi4342r15
  IntegrationRec174.rubi4342r4
  IntegrationRec175.rubi4311r11
  IntegrationRec175.rubi4321r20
  IntegrationRec175.rubi4321r7
  IntegrationRec175.rubi4341r12
  IntegrationRec175.rubi4341r4
  IntegrationRec175.rubi4342r14
  IntegrationRec175.rubi439r1
  IntegrationRec177.rubi4342r2
  IntegrationRec177.rubi439r10
  IntegrationRec177.rubi439r2
  IntegrationRec177.rubi439r9
  IntegrationRec178.rubi4331r4
  IntegrationRec178.rubi439r15
  IntegrationRec178.rubi439r16
  IntegrationRec190.rubi4342r7
  IntegrationRec191.rubi4311r19
  IntegrationRec191.rubi4311r20
  IntegrationRec191.rubi4342r6
  IntegrationRec192.rubi4312r1
  IntegrationRec193.rubi4321r21
  IntegrationRec193.rubi4331r18
  IntegrationRec193.rubi4331r5
  IntegrationRec193.rubi4341r14
  IntegrationRec193.rubi4341r15
  IntegrationRec194.rubi4342r3
  IntegrationRec194.rubi439r13
  IntegrationRec195.rubi4312r21
  IntegrationRec195.rubi4341r2
  IntegrationRec196.rubi4341r1
  IntegrationRec196.rubi439r14
  Lp47Elementary.r4323c5
  Lp49Elementary.crossSum
  Lp49Elementary.r4331c13
  Lp50Elementary.r4321c46
  Lp50Elementary.r4321c49
  Lp50Elementary.r4321c51
  Lp50Elementary.r4331c18
  Lp50Elementary.r4342c5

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

private theorem real_neg (u p : ℝ) (h : PowerExt.real.powDefined u p) :
    PowerExt.real.pow u p ≠ 0 ∧ PowerExt.real.pow u (-p) = (PowerExt.real.pow u p)⁻¹ ∧
      PowerExt.real.powDefined u (-p) := by
  change u ^ p ≠ 0 ∧ u ^ (-p) = (u ^ p)⁻¹ ∧ _
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨(Real.rpow_pos_of_pos h p).ne', Real.rpow_neg h.le p, Or.inl h⟩
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
    exact ⟨zpow_ne_zero k h, rfl, Or.inr ⟨h, -k, rfl⟩⟩

private theorem complex_neg (u p : ℂ) (h : PowerExt.complex.powDefined u p) :
    PowerExt.complex.pow u p ≠ 0 ∧ PowerExt.complex.pow u (-p) = (PowerExt.complex.pow u p)⁻¹ ∧
      PowerExt.complex.powDefined u (-p) := by
  have hu := PowerCalc.complex.ne_zero _ _ h
  refine ⟨fun h0 => hu ((Complex.cpow_eq_zero_iff _ _).1 h0).1, Complex.cpow_neg _ _, ?_⟩
  exact h.elim Or.inl fun ⟨h1, k, hk⟩ => Or.inr ⟨h1, -k, by rw [hk]; push_cast; rfl⟩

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

private theorem defined_add_neg_three {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {u p : 𝕜} (h : P.powDefined u p) : P.powDefined u (p + -3) := by
  simpa using K.defined_add_int (-3) h

private theorem pow_add_neg_three {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {u : 𝕜} (p : 𝕜) (hu : u ≠ 0) : P.pow u (p + -3) = P.pow u p * (u ^ 3)⁻¹ := by
  have := K.pow_add_int u p (-3) hu
  simp only [Int.cast_neg, Int.cast_ofNat, zpow_neg] at this
  exact_mod_cast this

private theorem iv (z : ℂ) (k : ℤ) (h : z = k) : ∃ n, intValue? z = some n :=
  ⟨k, (intValue?_eq _ _).2 h⟩

private theorem iv_2 : ∃ n, intValue? (2 : ℂ) = some n := iv _ 2 (by norm_num)

private theorem iv_m2 : ∃ n, intValue? (-2 : ℂ) = some n := iv _ (-2) (by norm_num)

private theorem iv_4 : ∃ n, intValue? (2 * 2 : ℂ) = some n := iv _ 4 (by norm_num)

private theorem iv_m4 : ∃ n, intValue? (-(2 * 2) : ℂ) = some n := iv _ (-4) (by norm_num)

private theorem iv_nonneg : ∃ n, intValue? (2 : ℂ) = some n ∧ 0 ≤ n :=
  ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩

private theorem iv_neg : ¬∃ n, intValue? (-1 : ℂ) = some n ∧ 0 ≤ n := by
  rintro ⟨n, hn, h0⟩
  have h1 := (intValue?_eq _ _).1 hn
  have h2 : n = -1 := by exact_mod_cast h1.symm
  omega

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

private theorem real_sq (a b : ℝ) (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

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

private theorem real_tand (a b t : ℝ) (h : Interp.real.tanDefined (a + b * t)) :
    HasDerivAt (fun v => Interp.real.tan (a + b * v))
      ((1 + Interp.real.tan (a + b * t) ^ 2) * b) t := by
  refine (hasDerivAt_tan real_trig real_tri.1 a b t h).congr_deriv ?_
  rw [real_tri.1]
  have h1 := real_trig.2.2 (a + b * t)
  have h2 : Interp.real.cos (a + b * t) ≠ 0 := h
  field_simp
  linear_combination -b * h1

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

private theorem complex_tand (a b t : ℂ) (h : Interp.complex.tanDefined (a + b * t)) :
    HasDerivAt (fun v => Interp.complex.tan (a + b * v))
      ((1 + Interp.complex.tan (a + b * t) ^ 2) * b) t := by
  refine (hasDerivAt_tan complex_trig complex_tri.1 a b t h).congr_deriv ?_
  rw [complex_tri.1]
  have h1 := complex_trig.2.2 (a + b * t)
  have h2 : Interp.complex.cos (a + b * t) ≠ 0 := h
  field_simp
  linear_combination -b * h1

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

private theorem real_cotdf (z : ℝ) (h : Interp.real.fnDefined .cot z) :
    Interp.real.fnDefined .csc z := h

private theorem real_cotne (z : ℝ) (h : Interp.real.fnDefined .cot z) : Interp.real.sin z ≠ 0 := h

private theorem complex_cotdf (z : ℂ) (h : Interp.complex.fnDefined .cot z) :
    Interp.complex.fnDefined .csc z := h

private theorem complex_cotne (z : ℂ) (h : Interp.complex.fnDefined .cot z) : Interp.complex.sin z
  ≠ 0 := h

private theorem real_dbl (u p : ℝ) (h : PowerExt.real.powDefined u p) :
    PowerExt.real.pow u (2 * p) = PowerExt.real.pow u p ^ 2 := by
  change u ^ (2 * p) = (u ^ p) ^ 2
  rcases h with h | ⟨h, k, rfl⟩
  · rw [two_mul, Real.rpow_add h, pow_two]
  · rw [show (2 : ℝ) * k = ((2 * k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
      Real.rpow_intCast, two_mul, zpow_add₀ h, pow_two]

private theorem real_pinv (u p : ℝ) (k : ℤ) (h : PowerExt.real.powDefined u p) (hp : p * k = 1) :
    PowerExt.real.pow u p ^ k = u := by
  change (u ^ p) ^ k = u
  rcases h with h | ⟨h, j, rfl⟩
  · rw [← Real.rpow_intCast, ← Real.rpow_mul h.le, hp, Real.rpow_one]
  · rw [Real.rpow_intCast, ← zpow_mul, show j * k = 1 by exact_mod_cast hp, zpow_one]

private theorem real_cotd2 (a b t : ℝ) (h : Interp.real.fnDefined .cot (a + b * t)) :
    HasDerivAt (fun v => Interp.real.fn .cot (a + b * v))
      (-(1 + Interp.real.fn .cot (a + b * t) ^ 2) * b) t :=
  (real_cscd a b t h).2.congr_deriv (by rw [real_cscr _ h])

private theorem real_one_tan (z : ℝ) (h : Interp.real.tanDefined z) :
    1 + Interp.real.tan z ^ 2 ≠ 0 ∧ Interp.real.fn .sec z ^ 2 = 1 + Interp.real.tan z ^ 2 := by
  have h1 := real_trig.2.2 z
  have h2 : Interp.real.cos z ≠ 0 := h
  have h3 : Interp.real.fn .sec z ^ 2 = 1 + Interp.real.tan z ^ 2 := by
    rw [real_tri.1, real_tri.2.1]
    field_simp
    linear_combination -h1
  refine ⟨?_, h3⟩
  rw [← h3, real_tri.2.1]
  exact pow_ne_zero 2 (inv_ne_zero h2)

private theorem real_one_cot (z : ℝ) (h : Interp.real.fnDefined .cot z) :
    1 + Interp.real.fn .cot z ^ 2 ≠ 0 ∧ Interp.real.fn .csc z ^ 2 = 1 + Interp.real.fn .cot z ^ 2 := by
  have h3 := real_cscr z h
  refine ⟨?_, h3⟩
  rw [← h3, real_tri.2.2.1]
  exact pow_ne_zero 2 (inv_ne_zero h)

private theorem real_opn (c d t : ℝ) :
    (Interp.real.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, Interp.real.tanDefined (c + d * x)) ∧
      ContinuousAt (fun x => Interp.real.tan (c + d * x)) t ∧
      (∀ᶠ x in 𝓝 t, Interp.real.fnDefined .sec (c + d * x)) ∧
      ContinuousAt (fun x => Interp.real.fn .sec (c + d * x)) t) ∧
    (Interp.real.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, Interp.real.fnDefined .csc (c + d * x))
      ∧
      ContinuousAt (fun x => Interp.real.fn .csc (c + d * x)) t ∧
      (∀ᶠ x in 𝓝 t, Interp.real.fnDefined .cot (c + d * x)) ∧
      ContinuousAt (fun x => Interp.real.fn .cot (c + d * x)) t) := by
  constructor <;> intro h
  · have h1 : ∀ᶠ x in 𝓝 t, Interp.real.tanDefined (c + d * x) :=
      ContinuousAt.eventually_ne (hasDerivAt_cos real_trig c d t).continuousAt h
    exact ⟨h1, (real_tand c d t h).continuousAt, h1,
      (hasDerivAt_sec real_trig real_tri.2.1 c d t h).continuousAt⟩
  · have h1 : ∀ᶠ x in 𝓝 t, Interp.real.fnDefined .csc (c + d * x) :=
      ContinuousAt.eventually_ne (hasDerivAt_sin real_trig c d t).continuousAt h
    exact ⟨h1, (real_cscd c d t h).1.continuousAt, h1, (real_cscd c d t h).2.continuousAt⟩

private theorem complex_dbl (u p : ℂ) (h : PowerExt.complex.powDefined u p) :
    PowerExt.complex.pow u (2 * p) = PowerExt.complex.pow u p ^ 2 := by
  change u ^ (2 * p) = (u ^ p) ^ 2
  exact_mod_cast Complex.cpow_nat_mul u 2 p

private theorem complex_pinv (u p : ℂ) (k : ℤ) (h : PowerExt.complex.powDefined u p)
  (hp : p * k = 1) :
    PowerExt.complex.pow u p ^ k = u := by
  change (u ^ p) ^ k = u
  rw [← Complex.cpow_mul_int, hp, Complex.cpow_one]

private theorem complex_cotd2 (a b t : ℂ) (h : Interp.complex.fnDefined .cot (a + b * t)) :
    HasDerivAt (fun v => Interp.complex.fn .cot (a + b * v))
      (-(1 + Interp.complex.fn .cot (a + b * t) ^ 2) * b) t :=
  (complex_cscd a b t h).2.congr_deriv (by rw [complex_cscr _ h])

private theorem complex_one_tan (z : ℂ) (h : Interp.complex.tanDefined z) :
    1 + Interp.complex.tan z ^ 2 ≠ 0 ∧ Interp.complex.fn .sec z ^ 2 = 1 + Interp.complex.tan z ^ 2 := by
  have h1 := complex_trig.2.2 z
  have h2 : Interp.complex.cos z ≠ 0 := h
  have h3 : Interp.complex.fn .sec z ^ 2 = 1 + Interp.complex.tan z ^ 2 := by
    rw [complex_tri.1, complex_tri.2.1]
    field_simp
    linear_combination -h1
  refine ⟨?_, h3⟩
  rw [← h3, complex_tri.2.1]
  exact pow_ne_zero 2 (inv_ne_zero h2)

private theorem complex_one_cot (z : ℂ) (h : Interp.complex.fnDefined .cot z) :
    1 + Interp.complex.fn .cot z ^ 2 ≠ 0 ∧ Interp.complex.fn .csc z ^ 2 = 1 + Interp.complex.fn
      .cot z ^ 2 := by
  have h3 := complex_cscr z h
  refine ⟨?_, h3⟩
  rw [← h3, complex_tri.2.2.1]
  exact pow_ne_zero 2 (inv_ne_zero h)

private theorem complex_opn (c d t : ℂ) :
    (Interp.complex.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, Interp.complex.tanDefined (c + d * x)) ∧
      ContinuousAt (fun x => Interp.complex.tan (c + d * x)) t ∧
      (∀ᶠ x in 𝓝 t, Interp.complex.fnDefined .sec (c + d * x)) ∧
      ContinuousAt (fun x => Interp.complex.fn .sec (c + d * x)) t) ∧
    (Interp.complex.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, Interp.complex.fnDefined .csc
      (c + d * x)) ∧
      ContinuousAt (fun x => Interp.complex.fn .csc (c + d * x)) t ∧
      (∀ᶠ x in 𝓝 t, Interp.complex.fnDefined .cot (c + d * x)) ∧
      ContinuousAt (fun x => Interp.complex.fn .cot (c + d * x)) t) := by
  constructor <;> intro h
  · have h1 : ∀ᶠ x in 𝓝 t, Interp.complex.tanDefined (c + d * x) :=
      ContinuousAt.eventually_ne (hasDerivAt_cos complex_trig c d t).continuousAt h
    exact ⟨h1, (complex_tand c d t h).continuousAt, h1,
      (hasDerivAt_sec complex_trig complex_tri.2.1 c d t h).continuousAt⟩
  · have h1 : ∀ᶠ x in 𝓝 t, Interp.complex.fnDefined .csc (c + d * x) :=
      ContinuousAt.eventually_ne (hasDerivAt_sin complex_trig c d t).continuousAt h
    exact ⟨h1, (complex_cscd c d t h).1.continuousAt, h1, (complex_cscd c d t h).2.continuousAt⟩

omit [CharZero 𝕜] in
/-- 4.3.1.1 #1: lowering `n` by 2. -/
private theorem rubi4311r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4311r1Nondeg.conditions
      IntegrationNum1.rubi4311r1Nondeg.body
      IntegrationNum1.rubi4311r1Nondeg.result IntegrationNum1.rubi4311r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4311r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨-, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => b * I.tan (c + d * v)) hb2m.self_of_nhds
    (ht.const_mul _)).const_mul _).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : b * tn = z2 at *
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hb20
  grind

theorem rubi4311r1Nondeg_holdsF_real : IntegrationNum1.rubi4311r1Nondeg.HoldsF .real :=
  rubi4311r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4311r1Nondeg_holdsF_complex : IntegrationNum1.rubi4311r1Nondeg.HoldsF .complex :=
  rubi4311r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

/-- 4.3.1.1 #6: lowering `n` by 1. -/
private theorem rubi4311r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4311r6Nondeg.conditions
      IntegrationNum1.rubi4311r6Nondeg.body
      IntegrationNum1.rubi4311r6Nondeg.result IntegrationNum1.rubi4311r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4311r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (c + d * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hb20
  grind

theorem rubi4311r6Nondeg_holdsF_real : IntegrationNum1.rubi4311r6Nondeg.HoldsF .real :=
  rubi4311r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4311r6Nondeg_holdsF_complex : IntegrationNum1.rubi4311r6Nondeg.HoldsF .complex :=
  rubi4311r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.1.1 #10: lowering `n` by 2. -/
private theorem rubi4311r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4311r10Nondeg.conditions
      IntegrationNum1.rubi4311r10Nondeg.body
      IntegrationNum1.rubi4311r10Nondeg.result IntegrationNum1.rubi4311r10Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4311r10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (c + d * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add h1).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi4311r10Nondeg_holdsF_real : IntegrationNum1.rubi4311r10Nondeg.HoldsF .real :=
  rubi4311r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4311r10Nondeg_holdsF_complex : IntegrationNum1.rubi4311r10Nondeg.HoldsF .complex :=
  rubi4311r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.1.1 #11: raising `n` by 1. -/
private theorem rubi4311r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4311r11Nondeg.conditions
      IntegrationNum1.rubi4311r11Nondeg.body
      IntegrationNum1.rubi4311r11Nondeg.result IntegrationNum1.rubi4311r11Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4311r11Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (c + d * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi4311r11Nondeg_holdsF_real : IntegrationNum1.rubi4311r11Nondeg.HoldsF .real :=
  rubi4311r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4311r11Nondeg_holdsF_complex : IntegrationNum1.rubi4311r11Nondeg.HoldsF .complex :=
  rubi4311r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.1.2 #1: rewriting as another integral. -/
private theorem rubi4312r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4312r1Nondeg.conditions
      IntegrationNum1.rubi4312r1Nondeg.body
      IntegrationNum1.rubi4312r1Nondeg.result IntegrationNum1.rubi4312r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4312r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  refine ((((K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  generalize P.pow (d * I.fn Op1.sec (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  field_simp
  clear hn1 hn2 hb20 hb2c tri hc0
  grind

theorem rubi4312r1Nondeg_holdsF_real : IntegrationNum1.rubi4312r1Nondeg.HoldsF .real :=
  rubi4312r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri

theorem rubi4312r1Nondeg_holdsF_complex : IntegrationNum1.rubi4312r1Nondeg.HoldsF .complex :=
  rubi4312r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri

/-- 4.3.1.2 #21: rewriting as another integral. -/
private theorem rubi4312r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (one_tan : ∀ z, I.tanDefined z → 1 + I.tan z ^ 2 ≠ 0 ∧ I.fn .sec z ^ 2 = 1 + I.tan z ^ 2) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi4312r21Nondeg.conditions
      IntegrationNum1.rubi4312r21Nondeg.body
      IntegrationNum1.rubi4312r21Nondeg.result IntegrationNum1.rubi4312r21Nondeg.integrals
        IntegrationNum1.rubi4312r21Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4312r21Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨k, hk⟩, hb, hf⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  have hm : m = ((2 * k : ℤ) : 𝕜) := by
    push_cast
    rw [← hk]
    field_simp
  have hb1 : ∀ᶠ x in 𝓝 t, I.tanDefined (e + f * x) := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.tan (e + f * x)) n := by tauto
  obtain ⟨h0, hse⟩ := one_tan _ hb1.self_of_nhds
  have hd := tand e f t hb1.self_of_nhds
  have h2 : P.powDefined (a + 1 * (b * I.tan (e + f * t))) n := by simpa using hb2.self_of_nhds
  have e1 : 1 + (b * I.tan (e + f * t)) ^ 2 * (b ^ 2)⁻¹ = 1 + I.tan (e + f * t) ^ 2 := by
    field_simp
  have e2 : m * 2⁻¹ + -1 = ((k - 1 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have hc : ContinuousAt (fun x => 1 + x ^ 2 * (b ^ 2)⁻¹) (b * I.tan (e + f * t)) := by fun_prop
  refine ⟨⟨hb1, by simpa using K.defined_affine_nhds h2, Or.inl (pow_ne_zero 2 hb),
    (hc.eventually_ne (e1.symm ▸ h0)).mono fun x h => e2 ▸ K.int_defined _ _ h⟩,
    fun Φ h1 => ⟨Or.inl ⟨hb, hf⟩, ?_⟩⟩
  refine ((h1.comp t (hd.const_mul b)).const_mul _).congr_deriv ?_
  rw [e1, e2, hm, K.pow_int, K.pow_int, zpow_mul, zpow_sub_one₀ h0]
  norm_cast
  rw [hse]
  field_simp

theorem rubi4312r21Nondeg_holdsF_real : IntegrationNum1.rubi4312r21Nondeg.HoldsF .real :=
  rubi4312r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand real_one_tan

theorem rubi4312r21Nondeg_holdsF_complex : IntegrationNum1.rubi4312r21Nondeg.HoldsF .complex :=
  rubi4312r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand
    complex_one_tan

/-- 4.3.1.2 #23: rewriting as another integral. -/
private theorem rubi4312r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4312r23Nondeg.conditions
      IntegrationNum1.rubi4312r23Nondeg.body
      IntegrationNum1.rubi4312r23Nondeg.result IntegrationNum1.rubi4312r23Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4312r23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have ht := hasDerivAt_tan trig tri.1 e f t hc0
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).const_mul _).mul ((ht.const_mul _).const_add _)).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (d * I.fn Op1.sec (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2
  clear hn1 hn2 hn3 hn4 hb20 hb2c tri hc0
  grind

theorem rubi4312r23Nondeg_holdsF_real : IntegrationNum1.rubi4312r23Nondeg.HoldsF .real :=
  rubi4312r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri

theorem rubi4312r23Nondeg_holdsF_complex : IntegrationNum1.rubi4312r23Nondeg.HoldsF .complex :=
  rubi4312r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig
    complex_tri

/-- 4.3.1.3 #5: rewriting as another integral. -/
private theorem r4313c5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" Lp41Elementary.r4313c5.conditions Lp41Elementary.r4313c5.body
      Lp41Elementary.r4313c5.result Lp41Elementary.r4313c5.integrals := by
  intro env hcs t hF
  simp [Lp41Elementary.r4313c5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env
    "p" = p at *
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := hb3.mono fun x h => tri.2.2.2.2 _ h
  have e1 (z : 𝕜) (h : I.cos z ≠ 0) :
      a + b * I.tan z = (a * I.cos z + b * I.sin z) * (I.cos z)⁻¹ := by
    rw [tri.1]
    field_simp
  refine ⟨⟨⟨hb1.mono fun x h => by simpa using K.defined_add_int (-k) h, hb2⟩,
    (hb4.and hc).mono fun x h => K.int_defined _ k
      (left_ne_zero_of_mul (e1 _ h.2 ▸ K.ne_zero _ _ h.1))⟩, fun Φ h1 => ?_⟩
  refine h1.congr_deriv ?_
  have hc0 := hc.self_of_nhds
  have h3 := zpow_ne_zero k hc0
  rw [e1 _ hc0, K.pow_eq (p := m) (-k) hc0 (by push_cast; ring)]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_neg]
  ring

theorem r4313c5_holdsF_real : Lp41Elementary.r4313c5.HoldsF .real :=
  r4313c5_holdsF Interp.real PowerExt.real PowerCalc.real real_tri

theorem r4313c5_holdsF_complex : Lp41Elementary.r4313c5.HoldsF .complex :=
  r4313c5_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tri

/-- 4.3.1.3 #6: rewriting as another integral. -/
private theorem r4313c6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹)
    (cotne : ∀ z, I.fnDefined .cot z → I.sin z ≠ 0) :
    AntiderivRecHoldsF I P "x" Lp41Elementary.r4313c6.conditions Lp41Elementary.r4313c6.body
      Lp41Elementary.r4313c6.result Lp41Elementary.r4313c6.integrals := by
  intro env hcs t hF
  simp [Lp41Elementary.r4313c6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env
    "p" = p at *
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb3.mono fun x h => cotne _ h
  have e1 (z : 𝕜) (h : I.sin z ≠ 0) :
      a + b * I.fn .cot z = (a * I.sin z + b * I.cos z) * (I.sin z)⁻¹ := by
    rw [cot]
    field_simp
  refine ⟨⟨⟨hb1.mono fun x h => by simpa using K.defined_add_int (-k) h, hb2⟩,
    (hb4.and hc).mono fun x h => K.int_defined _ k
      (left_ne_zero_of_mul (e1 _ h.2 ▸ K.ne_zero _ _ h.1))⟩, fun Φ h1 => ?_⟩
  refine h1.congr_deriv ?_
  have hc0 := hc.self_of_nhds
  have h3 := zpow_ne_zero k hc0
  rw [e1 _ hc0, K.pow_eq (p := m) (-k) hc0 (by push_cast; ring)]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_neg]
  ring

theorem r4313c6_holdsF_real : Lp41Elementary.r4313c6.HoldsF .real :=
  r4313c6_holdsF Interp.real PowerExt.real PowerCalc.real real_cot real_cotne

theorem r4313c6_holdsF_complex : Lp41Elementary.r4313c6.HoldsF .complex :=
  r4313c6_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cot complex_cotne

omit [CharZero 𝕜] in
/-- 4.3.2.1 #5: raising `m` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
private theorem r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r5.conditions Lp54Tangent.r5.body
      Lp54Tangent.r5.result Lp54Tangent.r5.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r5_holdsF_real : Lp54Tangent.r5.HoldsF .real :=
  r5_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #6: rewriting as another integral; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
private theorem r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r6.conditions Lp54Tangent.r6.body
      Lp54Tangent.r6.result Lp54Tangent.r6.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r6_holdsF_real : Lp54Tangent.r6.HoldsF .real :=
  r6_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #7: lowering `m` by 1. -/
private theorem rubi4321r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4321r7Nondeg.conditions
      IntegrationNum1.rubi4321r7Nondeg.body
      IntegrationNum1.rubi4321r7Nondeg.result IntegrationNum1.rubi4321r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4321r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, -, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add h1).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi4321r7Nondeg_holdsF_real : IntegrationNum1.rubi4321r7Nondeg.HoldsF .real :=
  rubi4321r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4321r7Nondeg_holdsF_complex : IntegrationNum1.rubi4321r7Nondeg.HoldsF .complex :=
  rubi4321r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.2.1 #8: raising `m` by 1. -/
private theorem rubi4321r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4321r8Nondeg.conditions
      IntegrationNum1.rubi4321r8Nondeg.body
      IntegrationNum1.rubi4321r8Nondeg.result IntegrationNum1.rubi4321r8Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4321r8Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb20
  grind

theorem rubi4321r8Nondeg_holdsF_real : IntegrationNum1.rubi4321r8Nondeg.HoldsF .real :=
  rubi4321r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4321r8Nondeg_holdsF_complex : IntegrationNum1.rubi4321r8Nondeg.HoldsF .complex :=
  rubi4321r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.2.1 #20: raising `m` by 1. -/
private theorem rubi4321r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4321r20Nondeg.conditions
      IntegrationNum1.rubi4321r20Nondeg.body
      IntegrationNum1.rubi4321r20Nondeg.result IntegrationNum1.rubi4321r20Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4321r20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hn2, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hb20
  grind

theorem rubi4321r20Nondeg_holdsF_real : IntegrationNum1.rubi4321r20Nondeg.HoldsF .real :=
  rubi4321r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4321r20Nondeg_holdsF_complex : IntegrationNum1.rubi4321r20Nondeg.HoldsF .complex :=
  rubi4321r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.2.1 #21: rewriting as another integral. -/
private theorem rubi4321r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4321r21Nondeg.conditions
      IntegrationNum1.rubi4321r21Nondeg.body
      IntegrationNum1.rubi4321r21Nondeg.result IntegrationNum1.rubi4321r21Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4321r21Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add h1).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb20
  grind

theorem rubi4321r21Nondeg_holdsF_real : IntegrationNum1.rubi4321r21Nondeg.HoldsF .real :=
  rubi4321r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4321r21Nondeg_holdsF_complex : IntegrationNum1.rubi4321r21Nondeg.HoldsF .complex :=
  rubi4321r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.2.1 #21: raising `m` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
private theorem r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r21.conditions Lp54Tangent.r21.body
      Lp54Tangent.r21.result Lp54Tangent.r21.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r21, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r21_holdsF_real : Lp54Tangent.r21.HoldsF .real :=
  r21_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #26: lowering `m` by 1 and raising `n` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no
  case. -/
private theorem r26_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r26.conditions Lp54Tangent.r26.body
      Lp54Tangent.r26.result Lp54Tangent.r26.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r26_holdsF_real : Lp54Tangent.r26.HoldsF .real :=
  r26_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #27: raising `m` by 1 and lowering `n` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no
  case. -/
private theorem r27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r27.conditions Lp54Tangent.r27.body
      Lp54Tangent.r27.result Lp54Tangent.r27.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r27_holdsF_real : Lp54Tangent.r27.HoldsF .real :=
  r27_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #28: raising `m` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
private theorem r28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r28.conditions Lp54Tangent.r28.body
      Lp54Tangent.r28.result Lp54Tangent.r28.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r28_holdsF_real : Lp54Tangent.r28.HoldsF .real :=
  r28_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #29: raising `n` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
private theorem r29_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r29.conditions Lp54Tangent.r29.body
      Lp54Tangent.r29.result Lp54Tangent.r29.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r29_holdsF_real : Lp54Tangent.r29.HoldsF .real :=
  r29_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #30: lowering `n` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
private theorem r30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r30.conditions Lp54Tangent.r30.body
      Lp54Tangent.r30.result Lp54Tangent.r30.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r30_holdsF_real : Lp54Tangent.r30.HoldsF .real :=
  r30_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #31: lowering `n` by 2; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
private theorem r31_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r31.conditions Lp54Tangent.r31.body
      Lp54Tangent.r31.result Lp54Tangent.r31.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r31_holdsF_real : Lp54Tangent.r31.HoldsF .real :=
  r31_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #33: rewriting as another integral; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
private theorem r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r33.conditions Lp54Tangent.r33.body
      Lp54Tangent.r33.result Lp54Tangent.r33.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r33, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r33_holdsF_real : Lp54Tangent.r33.HoldsF .real :=
  r33_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #34: lowering `m` by 2 and raising `n` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no
  case. -/
private theorem r34_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r34.conditions Lp54Tangent.r34.body
      Lp54Tangent.r34.result Lp54Tangent.r34.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r34, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r34_holdsF_real : Lp54Tangent.r34.HoldsF .real :=
  r34_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #37: lowering `m` by 2; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
private theorem r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r37.conditions Lp54Tangent.r37.body
      Lp54Tangent.r37.result Lp54Tangent.r37.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r37_holdsF_real : Lp54Tangent.r37.HoldsF .real :=
  r37_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #38: raising `m` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
private theorem r38_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r38.conditions Lp54Tangent.r38.body
      Lp54Tangent.r38.result Lp54Tangent.r38.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r38, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r38_holdsF_real : Lp54Tangent.r38.HoldsF .real :=
  r38_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #39: raising `m` by 1 and lowering `n` by 2; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no
  case. -/
private theorem r39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r39.conditions Lp54Tangent.r39.body
      Lp54Tangent.r39.result Lp54Tangent.r39.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r39, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r39_holdsF_real : Lp54Tangent.r39.HoldsF .real :=
  r39_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #40: raising `m` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
private theorem r40_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r40.conditions Lp54Tangent.r40.body
      Lp54Tangent.r40.result Lp54Tangent.r40.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r40, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r40_holdsF_real : Lp54Tangent.r40.HoldsF .real :=
  r40_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #41: lowering `n` by 2; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
private theorem r41_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r41.conditions Lp54Tangent.r41.body
      Lp54Tangent.r41.result Lp54Tangent.r41.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r41_holdsF_real : Lp54Tangent.r41.HoldsF .real :=
  r41_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #42: raising `n` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
private theorem r42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp54Tangent.r42.conditions Lp54Tangent.r42.body
      Lp54Tangent.r42.result Lp54Tangent.r42.integrals := by
  intro env hcs t hF
  simp [Lp54Tangent.r42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r42_holdsF_real : Lp54Tangent.r42.HoldsF .real :=
  r42_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

/-- 4.3.2.1 #43: splitting into two integrals. -/
private theorem r4321c43_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" Lp49Elementary.r4321c43.conditions Lp49Elementary.r4321c43.body
      Lp49Elementary.r4321c43.result Lp49Elementary.r4321c43.integrals := by
  intro env hcs t hF
  simp [Lp49Elementary.r4321c43, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_of_closed_neg_one hb4.self_of_nhds
  have hg1 : ¬a * c + -(b * d) = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + d ^ 2 = w2 at *
  generalize hw3 : a * c + -(b * d) = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz4
  clear hn1 hn2 hg1 hb20 hb40
  grind

theorem r4321c43_holdsF_real : Lp49Elementary.r4321c43.HoldsF .real :=
  r4321c43_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem r4321c43_holdsF_complex : Lp49Elementary.r4321c43.HoldsF .complex :=
  r4321c43_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.2.1 #46: lowering `m` by 3 and raising `n` by 1. -/
private theorem r4321c46Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp50Elementary.r4321c46Nondeg.conditions
      Lp50Elementary.r4321c46Nondeg.body
      Lp50Elementary.r4321c46Nondeg.result Lp50Elementary.r4321c46Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp50Elementary.r4321c46Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, hl1, -, hn4, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2k := hb2.mono fun x h => defined_add_neg_three K h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2n.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => c + d * I.tan (e + f * v)) hb4p.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40, pow_add_neg_three K _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hn5 hg1 hb20 hb40 hl1
  grind

theorem r4321c46Nondeg_holdsF_real : Lp50Elementary.r4321c46Nondeg.HoldsF .real :=
  r4321c46Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand real_ord

theorem r4321c46Nondeg_holdsF_complex : Lp50Elementary.r4321c46Nondeg.HoldsF .complex :=
  r4321c46Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand complex_ord

omit [CharZero 𝕜] in
/-- 4.3.2.1 #49: raising `m` by 1 and lowering `n` by 1. -/
private theorem r4321c49Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp50Elementary.r4321c49Nondeg.conditions
      Lp50Elementary.r4321c49Nondeg.body
      Lp50Elementary.r4321c49Nondeg.result Lp50Elementary.r4321c49Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp50Elementary.r4321c49Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, hn2, hn3, hl1, -, -, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => c + d * I.tan (e + f * v)) hb4.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : m + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hg1 hb20 hb40 hl1
  grind

theorem r4321c49Nondeg_holdsF_real : Lp50Elementary.r4321c49Nondeg.HoldsF .real :=
  r4321c49Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand real_ord

theorem r4321c49Nondeg_holdsF_complex : Lp50Elementary.r4321c49Nondeg.HoldsF .complex :=
  r4321c49Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand complex_ord

omit [CharZero 𝕜] in
/-- 4.3.2.1 #51: lowering `m` by 2 and `n` by 1. -/
private theorem r4321c51Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    AntiderivRecHoldsF I P "x" Lp50Elementary.r4321c51Nondeg.conditions
      Lp50Elementary.r4321c51Nondeg.body
      Lp50Elementary.r4321c51Nondeg.result Lp50Elementary.r4321c51Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp50Elementary.r4321c51Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hx : ¬m + n + -1 = 0 := ord2.2.2.2 _ _ hcs.2.2.2.1 hcs.2.2.2.2.1
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, hn2, hn3, hl1, -, -, hn4⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m + n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => c + d * I.tan (e + f * v)) hb4.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : m + n + -1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hg1 hb20 hb40 hl1
  grind

theorem r4321c51Nondeg_holdsF_real : Lp50Elementary.r4321c51Nondeg.HoldsF .real :=
  r4321c51Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand real_ord real_ord2

theorem r4321c51Nondeg_holdsF_complex : Lp50Elementary.r4321c51Nondeg.HoldsF .complex :=
  r4321c51Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand complex_ord
    complex_ord2

omit [CharZero 𝕜] in
/-- 4.3.2.3 #5: rewriting as another integral. -/
private theorem r4323c5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    AntiderivRecHoldsF I P "x" Lp47Elementary.r4323c5Nondeg.conditions
      Lp47Elementary.r4323c5Nondeg.body
      Lp47Elementary.r4323c5Nondeg.result Lp47Elementary.r4323c5Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp47Elementary.r4323c5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨k, hk⟩, hg1, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.tan (e + f * x)) p := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.fn .cot (e + f * x)) k := by tauto
  have e1 (z : 𝕜) (h : I.tan z ≠ 0) :
      c + d * I.fn .cot z = (d + c * I.tan z) * (I.tan z)⁻¹ := by
    have e2 : I.fn .cot z = (I.tan z)⁻¹ := by
      rw [cot, tri.1, mul_inv, inv_inv, mul_comm]
    rw [e2]
    field_simp
    ring
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c * I.tan (e + f * x)) k :=
    (hb1.and hb2).mono fun x h => K.int_defined _ k (left_ne_zero_of_mul
      (e1 _ (right_ne_zero_of_mul (K.ne_zero _ _ h.1)) ▸ K.ne_zero _ _ h.2))
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.tan (e + f * x)) (p + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  refine ⟨by tauto, fun Φ h1 => ⟨hg1, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hb0 := K.ne_zero _ _ hb1.self_of_nhds
  have hg0 := left_ne_zero_of_mul hb0
  have hT0 := right_ne_zero_of_mul hb0
  rw [e1 _ hT0, K.pow_eq (p := p) (-k) hb0 (by push_cast; ring)]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_neg]
  have h3 := zpow_ne_zero k hg0
  have h4 := zpow_ne_zero k hT0
  field_simp

theorem r4323c5Nondeg_holdsF_real : Lp47Elementary.r4323c5Nondeg.HoldsF .real :=
  r4323c5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tri real_cot

theorem r4323c5Nondeg_holdsF_complex : Lp47Elementary.r4323c5Nondeg.HoldsF .complex :=
  r4323c5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tri complex_cot

omit [CharZero 𝕜] in
/-- 4.3.3.1 #4: raising `m` by 1. -/
private theorem rubi4331r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4331r4Nondeg.conditions
      IntegrationNum1.rubi4331r4Nondeg.body
      IntegrationNum1.rubi4331r4Nondeg.result IntegrationNum1.rubi4331r4Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4331r4Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hn2, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hb20
  grind

theorem rubi4331r4Nondeg_holdsF_real : IntegrationNum1.rubi4331r4Nondeg.HoldsF .real :=
  rubi4331r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4331r4Nondeg_holdsF_complex : IntegrationNum1.rubi4331r4Nondeg.HoldsF .complex :=
  rubi4331r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.3.1 #5: rewriting as another integral. -/
private theorem rubi4331r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4331r5Nondeg.conditions
      IntegrationNum1.rubi4331r5Nondeg.body
      IntegrationNum1.rubi4331r5Nondeg.result IntegrationNum1.rubi4331r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4331r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add h1).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi4331r5Nondeg_holdsF_real : IntegrationNum1.rubi4331r5Nondeg.HoldsF .real :=
  rubi4331r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4331r5Nondeg_holdsF_complex : IntegrationNum1.rubi4331r5Nondeg.HoldsF .complex :=
  rubi4331r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.3.1 #13: splitting into two integrals; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
private theorem r4331c13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" Lp49Elementary.r4331c13.conditions Lp49Elementary.r4331c13.body
      Lp49Elementary.r4331c13.result Lp49Elementary.r4331c13.integrals := by
  intro env hcs t hF
  simp [Lp49Elementary.r4331c13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem r4331c13_holdsF_real : Lp49Elementary.r4331c13.HoldsF .real :=
  r4331c13_holdsF Interp.real PowerExt.real PowerCalc.real real_sq

omit [CharZero 𝕜] in
/-- 4.3.3.1 #13: splitting into two integrals. -/
private theorem r4331c13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" Lp49Elementary.r4331c13Nondeg.conditions
      Lp49Elementary.r4331c13Nondeg.body
      Lp49Elementary.r4331c13Nondeg.result Lp49Elementary.r4331c13Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp49Elementary.r4331c13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hn1, he1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb50 := K.ne_of_closed_neg_one hb5.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz5 : c + d * tn = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : A * b + a * B = w2 at *
  generalize hw3 : b * c + a * d = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz5
  clear hn1 hn2 hn3 hb20 hb50
  grind

theorem r4331c13Nondeg_holdsF_real : Lp49Elementary.r4331c13Nondeg.HoldsF .real :=
  r4331c13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem r4331c13Nondeg_holdsF_complex : Lp49Elementary.r4331c13Nondeg.HoldsF .complex :=
  r4331c13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

/-- 4.3.3.1 #15: splitting into two integrals. -/
private theorem r4331c15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" Lp49Elementary.r4331c15.conditions Lp49Elementary.r4331c15.body
      Lp49Elementary.r4331c15.result Lp49Elementary.r4331c15.integrals := by
  intro env hcs t hF
  simp [Lp49Elementary.r4331c15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : A * b + a * B = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn1 hn2 hg1 hb20 hb40
  grind

theorem r4331c15_holdsF_real : Lp49Elementary.r4331c15.HoldsF .real :=
  r4331c15_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem r4331c15_holdsF_complex : Lp49Elementary.r4331c15.HoldsF .complex :=
  r4331c15_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.3.1 #18: lowering `m` by 2 and raising `n` by 1. -/
private theorem rubi4331r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4331r18Nondeg.conditions
      IntegrationNum1.rubi4331r18Nondeg.body
      IntegrationNum1.rubi4331r18Nondeg.result IntegrationNum1.rubi4331r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4331r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, -, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => c + d * I.tan (e + f * v)) hb4p.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40, K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb20 hb40
  grind

theorem rubi4331r18Nondeg_holdsF_real : IntegrationNum1.rubi4331r18Nondeg.HoldsF .real :=
  rubi4331r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4331r18Nondeg_holdsF_complex : IntegrationNum1.rubi4331r18Nondeg.HoldsF .complex :=
  rubi4331r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

/-- 4.3.3.1 #18: raising `n` by 1. -/
private theorem r4331c18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp50Elementary.r4331c18Nondeg.conditions
      Lp50Elementary.r4331c18Nondeg.body
      Lp50Elementary.r4331c18Nondeg.result Lp50Elementary.r4331c18Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp50Elementary.r4331c18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, hn3, hl1, hn4, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2
  clear hn1 hn2 hn3 hn4 hn5 hg1 hg2 hb20 hl1
  grind

theorem r4331c18Nondeg_holdsF_real : Lp50Elementary.r4331c18Nondeg.HoldsF .real :=
  r4331c18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand real_ord

theorem r4331c18Nondeg_holdsF_complex : Lp50Elementary.r4331c18Nondeg.HoldsF .complex :=
  r4331c18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand complex_ord

omit [CharZero 𝕜] in
/-- 4.3.3.1 #27: splitting into two integrals. -/
private theorem r4331c27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" Lp40Elementary.r4331c27.conditions Lp40Elementary.r4331c27.body
      Lp40Elementary.r4331c27.result Lp40Elementary.r4331c27.integrals := by
  intro env hcs t hF
  simp [Lp40Elementary.r4331c27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb50 := K.ne_of_closed_neg_one hb5.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hz5 : a + b * tn = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz5
  clear hn1 hn2 hn3 hb20 hb50
  grind

theorem r4331c27_holdsF_real : Lp40Elementary.r4331c27.HoldsF .real :=
  r4331c27_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem r4331c27_holdsF_complex : Lp40Elementary.r4331c27.HoldsF .complex :=
  r4331c27_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.4.1 #1: rewriting as another integral. -/
private theorem rubi4341r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi4341r1Nondeg.conditions
      IntegrationNum1.rubi4341r1Nondeg.body
      IntegrationNum1.rubi4341r1Nondeg.result IntegrationNum1.rubi4341r1Nondeg.integrals
        IntegrationNum1.rubi4341r1Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4341r1Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A, env
    "C" = C at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hb, hf⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, I.tanDefined (e + f * x) := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.tan (e + f * x)) m := by tauto
  have h2 : P.powDefined (a + 1 * (b * I.tan (e + f * t))) m := by simpa using hb2.self_of_nhds
  refine ⟨⟨hb1, by simpa using K.defined_affine_nhds h2⟩, fun Φ h1 => ⟨Or.inl ⟨hb, hf⟩, ?_⟩⟩
  refine ((h1.comp t ((tand e f t hb1.self_of_nhds).const_mul b)).const_mul _).congr_deriv ?_
  field_simp

theorem rubi4341r1Nondeg_holdsF_real : IntegrationNum1.rubi4341r1Nondeg.HoldsF .real :=
  rubi4341r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4341r1Nondeg_holdsF_complex : IntegrationNum1.rubi4341r1Nondeg.HoldsF .complex :=
  rubi4341r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.4.1 #2: rewriting as another integral. -/
private theorem rubi4341r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd2 : ∀ a b t, I.fnDefined .cot (a + b * t) →
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(1 + I.fn .cot (a + b * t) ^ 2) * b) t) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi4341r2Nondeg.conditions
      IntegrationNum1.rubi4341r2Nondeg.body
      IntegrationNum1.rubi4341r2Nondeg.result IntegrationNum1.rubi4341r2Nondeg.integrals
        IntegrationNum1.rubi4341r2Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4341r2Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A, env
    "C" = C at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hb, hf⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, I.fnDefined .cot (e + f * x) := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .cot (e + f * x)) m := by tauto
  have h2 : P.powDefined (a + 1 * (b * I.fn .cot (e + f * t))) m := by simpa using hb2.self_of_nhds
  refine ⟨⟨hb1, by simpa using K.defined_affine_nhds h2⟩, fun Φ h1 => ⟨Or.inl ⟨hb, hf⟩, ?_⟩⟩
  refine ((h1.comp t ((cotd2 e f t hb1.self_of_nhds).const_mul b)).const_mul _).neg.congr_deriv ?_
  field_simp

theorem rubi4341r2Nondeg_holdsF_real : IntegrationNum1.rubi4341r2Nondeg.HoldsF .real :=
  rubi4341r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd2

theorem rubi4341r2Nondeg_holdsF_complex : IntegrationNum1.rubi4341r2Nondeg.HoldsF .complex :=
  rubi4341r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd2

/-- 4.3.4.1 #3: raising `m` by 1. -/
private theorem rubi4341r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4341r3Nondeg.conditions
      IntegrationNum1.rubi4341r3Nondeg.body
      IntegrationNum1.rubi4341r3Nondeg.result IntegrationNum1.rubi4341r3Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4341r3Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  field_simp
  subst hz2
  clear hn1 hg1 hb20
  grind

theorem rubi4341r3Nondeg_holdsF_real : IntegrationNum1.rubi4341r3Nondeg.HoldsF .real :=
  rubi4341r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4341r3Nondeg_holdsF_complex : IntegrationNum1.rubi4341r3Nondeg.HoldsF .complex :=
  rubi4341r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

/-- 4.3.4.1 #4: raising `m` by 1. -/
private theorem rubi4341r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4341r4Nondeg.conditions
      IntegrationNum1.rubi4341r4Nondeg.body
      IntegrationNum1.rubi4341r4Nondeg.result IntegrationNum1.rubi4341r4Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4341r4Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  field_simp
  subst hz2
  clear hn1 hg1 hb20
  grind

theorem rubi4341r4Nondeg_holdsF_real : IntegrationNum1.rubi4341r4Nondeg.HoldsF .real :=
  rubi4341r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4341r4Nondeg_holdsF_complex : IntegrationNum1.rubi4341r4Nondeg.HoldsF .complex :=
  rubi4341r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.4.1 #12: raising `m` by 1. -/
private theorem rubi4341r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4341r12Nondeg.conditions
      IntegrationNum1.rubi4341r12Nondeg.body
      IntegrationNum1.rubi4341r12Nondeg.result IntegrationNum1.rubi4341r12Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4341r12Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hn2, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : A * b ^ 2 + -(a * b * B) + a ^ 2 * C = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hb20
  grind

theorem rubi4341r12Nondeg_holdsF_real : IntegrationNum1.rubi4341r12Nondeg.HoldsF .real :=
  rubi4341r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4341r12Nondeg_holdsF_complex : IntegrationNum1.rubi4341r12Nondeg.HoldsF .complex :=
  rubi4341r12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.4.1 #13: raising `m` by 1. -/
private theorem rubi4341r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4341r13Nondeg.conditions
      IntegrationNum1.rubi4341r13Nondeg.body
      IntegrationNum1.rubi4341r13Nondeg.result IntegrationNum1.rubi4341r13Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4341r13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hn2, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : A * b ^ 2 + a ^ 2 * C = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hb20
  grind

theorem rubi4341r13Nondeg_holdsF_real : IntegrationNum1.rubi4341r13Nondeg.HoldsF .real :=
  rubi4341r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4341r13Nondeg_holdsF_complex : IntegrationNum1.rubi4341r13Nondeg.HoldsF .complex :=
  rubi4341r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.4.1 #14: rewriting as another integral. -/
private theorem rubi4341r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4341r14Nondeg.conditions
      IntegrationNum1.rubi4341r14Nondeg.body
      IntegrationNum1.rubi4341r14Nondeg.result IntegrationNum1.rubi4341r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4341r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add h1).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : A * b ^ 2 + -(a * b * B) + a ^ 2 * C = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi4341r14Nondeg_holdsF_real : IntegrationNum1.rubi4341r14Nondeg.HoldsF .real :=
  rubi4341r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4341r14Nondeg_holdsF_complex : IntegrationNum1.rubi4341r14Nondeg.HoldsF .complex :=
  rubi4341r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.4.1 #15: rewriting as another integral. -/
private theorem rubi4341r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4341r15Nondeg.conditions
      IntegrationNum1.rubi4341r15Nondeg.body
      IntegrationNum1.rubi4341r15Nondeg.result IntegrationNum1.rubi4341r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4341r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : A * b ^ 2 + a ^ 2 * C = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi4341r15Nondeg_holdsF_real : IntegrationNum1.rubi4341r15Nondeg.HoldsF .real :=
  rubi4341r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4341r15Nondeg_holdsF_complex : IntegrationNum1.rubi4341r15Nondeg.HoldsF .complex :=
  rubi4341r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

/-- 4.3.4.2 #1: raising `m` by 1. -/
private theorem rubi4342r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4342r1Nondeg.conditions
      IntegrationNum1.rubi4342r1Nondeg.body
      IntegrationNum1.rubi4342r1Nondeg.result IntegrationNum1.rubi4342r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4342r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hg1 hb20 hb40
  grind

theorem rubi4342r1Nondeg_holdsF_real : IntegrationNum1.rubi4342r1Nondeg.HoldsF .real :=
  rubi4342r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4342r1Nondeg_holdsF_complex : IntegrationNum1.rubi4342r1Nondeg.HoldsF .complex :=
  rubi4342r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

/-- 4.3.4.2 #2: raising `m` by 1. -/
private theorem rubi4342r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4342r2Nondeg.conditions
      IntegrationNum1.rubi4342r2Nondeg.body
      IntegrationNum1.rubi4342r2Nondeg.result IntegrationNum1.rubi4342r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4342r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hg1 hb20 hb40
  grind

theorem rubi4342r2Nondeg_holdsF_real : IntegrationNum1.rubi4342r2Nondeg.HoldsF .real :=
  rubi4342r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4342r2Nondeg_holdsF_complex : IntegrationNum1.rubi4342r2Nondeg.HoldsF .complex :=
  rubi4342r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.4.2 #3: rewriting as another integral. -/
private theorem rubi4342r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi4342r3Nondeg.conditions
      IntegrationNum1.rubi4342r3Nondeg.body
      IntegrationNum1.rubi4342r3Nondeg.result IntegrationNum1.rubi4342r3Nondeg.integrals
        IntegrationNum1.rubi4342r3Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4342r3Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "A" = A, env "C" = C at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hf⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, I.tanDefined (e + f * x) := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.tan (e + f * x)) m := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.tan (e + f * x)) n := by tauto
  refine ⟨⟨hb1, K.defined_affine_nhds hb2.self_of_nhds, K.defined_affine_nhds hb3.self_of_nhds⟩,
    fun Φ h1 => ⟨Or.inl hf, ?_⟩⟩
  refine ((h1.comp t (tand e f t hb1.self_of_nhds)).const_mul _).congr_deriv ?_
  field_simp

theorem rubi4342r3Nondeg_holdsF_real : IntegrationNum1.rubi4342r3Nondeg.HoldsF .real :=
  rubi4342r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4342r3Nondeg_holdsF_complex : IntegrationNum1.rubi4342r3Nondeg.HoldsF .complex :=
  rubi4342r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

/-- 4.3.4.2 #4: raising `n` by 1. -/
private theorem rubi4342r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4342r4Nondeg.conditions
      IntegrationNum1.rubi4342r4Nondeg.body
      IntegrationNum1.rubi4342r4Nondeg.result IntegrationNum1.rubi4342r4Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4342r4Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb20
  grind

theorem rubi4342r4Nondeg_holdsF_real : IntegrationNum1.rubi4342r4Nondeg.HoldsF .real :=
  rubi4342r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4342r4Nondeg_holdsF_complex : IntegrationNum1.rubi4342r4Nondeg.HoldsF .complex :=
  rubi4342r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

/-- 4.3.4.2 #5: raising `n` by 1. -/
private theorem r4342c5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp50Elementary.r4342c5Nondeg.conditions
      Lp50Elementary.r4342c5Nondeg.body
      Lp50Elementary.r4342c5Nondeg.result Lp50Elementary.r4342c5Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp50Elementary.r4342c5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, hl1, hn3, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hg1 hg2 hb20 hl1
  grind

theorem r4342c5Nondeg_holdsF_real : Lp50Elementary.r4342c5Nondeg.HoldsF .real :=
  r4342c5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand real_ord

theorem r4342c5Nondeg_holdsF_complex : Lp50Elementary.r4342c5Nondeg.HoldsF .complex :=
  r4342c5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand complex_ord

omit [CharZero 𝕜] in
/-- 4.3.4.2 #6: rewriting as another integral. -/
private theorem rubi4342r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4342r6Nondeg.conditions
      IntegrationNum1.rubi4342r6Nondeg.body
      IntegrationNum1.rubi4342r6Nondeg.result IntegrationNum1.rubi4342r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4342r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((ht.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => c + d * I.tan (e + f * v))
    hb2p.self_of_nhds ((ht.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + d ^ 2 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb20
  grind

theorem rubi4342r6Nondeg_holdsF_real : IntegrationNum1.rubi4342r6Nondeg.HoldsF .real :=
  rubi4342r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4342r6Nondeg_holdsF_complex : IntegrationNum1.rubi4342r6Nondeg.HoldsF .complex :=
  rubi4342r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.4.2 #7: rewriting as another integral. -/
private theorem rubi4342r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4342r7Nondeg.conditions
      IntegrationNum1.rubi4342r7Nondeg.body
      IntegrationNum1.rubi4342r7Nondeg.result IntegrationNum1.rubi4342r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4342r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((ht.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => c + d * I.tan (e + f * v))
    hb2p.self_of_nhds ((ht.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + d ^ 2 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb20
  grind

theorem rubi4342r7Nondeg_holdsF_real : IntegrationNum1.rubi4342r7Nondeg.HoldsF .real :=
  rubi4342r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4342r7Nondeg_holdsF_complex : IntegrationNum1.rubi4342r7Nondeg.HoldsF .complex :=
  rubi4342r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.4.2 #14: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi4342r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4342r14Nondeg.conditions
      IntegrationNum1.rubi4342r14Nondeg.body
      IntegrationNum1.rubi4342r14Nondeg.result IntegrationNum1.rubi4342r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4342r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => c + d * I.tan (e + f * v)) hb4p.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40, K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb20 hb40
  grind

theorem rubi4342r14Nondeg_holdsF_real : IntegrationNum1.rubi4342r14Nondeg.HoldsF .real :=
  rubi4342r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4342r14Nondeg_holdsF_complex : IntegrationNum1.rubi4342r14Nondeg.HoldsF .complex :=
  rubi4342r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.4.2 #15: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi4342r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4342r15Nondeg.conditions
      IntegrationNum1.rubi4342r15Nondeg.body
      IntegrationNum1.rubi4342r15Nondeg.result IntegrationNum1.rubi4342r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4342r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => c + d * I.tan (e + f * v)) hb4p.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40, K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb20 hb40
  grind

theorem rubi4342r15Nondeg_holdsF_real : IntegrationNum1.rubi4342r15Nondeg.HoldsF .real :=
  rubi4342r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4342r15Nondeg_holdsF_complex : IntegrationNum1.rubi4342r15Nondeg.HoldsF .complex :=
  rubi4342r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.4.2 #22: splitting into two integrals. -/
private theorem r4342c22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" Lp40Elementary.r4342c22.conditions Lp40Elementary.r4342c22.body
      Lp40Elementary.r4342c22.result Lp40Elementary.r4342c22.integrals := by
  intro env hcs t hF
  simp [Lp40Elementary.r4342c22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb50 := K.ne_of_closed_neg_one hb5.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hz5 : a + b * tn = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz5
  clear hn1 hn2 hn3 hb20 hb50
  grind

theorem r4342c22_holdsF_real : Lp40Elementary.r4342c22.HoldsF .real :=
  r4342c22_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem r4342c22_holdsF_complex : Lp40Elementary.r4342c22.HoldsF .complex :=
  r4342c22_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.4.2 #23: splitting into two integrals. -/
private theorem r4342c23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" Lp40Elementary.r4342c23.conditions Lp40Elementary.r4342c23.body
      Lp40Elementary.r4342c23.result Lp40Elementary.r4342c23.integrals := by
  intro env hcs t hF
  simp [Lp40Elementary.r4342c23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb50 := K.ne_of_closed_neg_one hb5.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hz5 : a + b * tn = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz5
  clear hn1 hn2 hn3 hb20 hb50
  grind

theorem r4342c23_holdsF_real : Lp40Elementary.r4342c23.HoldsF .real :=
  r4342c23_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem r4342c23_holdsF_complex : Lp40Elementary.r4342c23.HoldsF .complex :=
  r4342c23_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

/-- 4.3.9 #1: rewriting as another integral. -/
private theorem rubi439r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi439r1Nondeg.conditions
      IntegrationNum1.rubi439r1Nondeg.body
      IntegrationNum1.rubi439r1Nondeg.result IntegrationNum1.rubi439r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi439r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.tan (d + e * x)) n +
      c * P.pow (I.tan (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.tan (d + e * x)) n ≠ 0 := (hb1.and hb2).mono fun x h
    h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.tan (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi439r1Nondeg_holdsF_real : IntegrationNum1.rubi439r1Nondeg.HoldsF .real :=
  rubi439r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_dbl

theorem rubi439r1Nondeg_holdsF_complex : IntegrationNum1.rubi439r1Nondeg.HoldsF .complex :=
  rubi439r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_dbl

/-- 4.3.9 #2: rewriting as another integral. -/
private theorem rubi439r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi439r2Nondeg.conditions
      IntegrationNum1.rubi439r2Nondeg.body
      IntegrationNum1.rubi439r2Nondeg.result IntegrationNum1.rubi439r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi439r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .cot (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .cot (d + e * x)) n +
      c * P.pow (I.fn .cot (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .cot (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .cot (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi439r2Nondeg_holdsF_real : IntegrationNum1.rubi439r2Nondeg.HoldsF .real :=
  rubi439r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_dbl

theorem rubi439r2Nondeg_holdsF_complex : IntegrationNum1.rubi439r2Nondeg.HoldsF .complex :=
  rubi439r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_dbl

/-- 4.3.9 #9: rewriting as another integral. -/
private theorem rubi439r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi439r9Nondeg.conditions
      IntegrationNum1.rubi439r9Nondeg.body
      IntegrationNum1.rubi439r9Nondeg.result IntegrationNum1.rubi439r9Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi439r9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.tan (d + e * x)) n +
      c * P.pow (I.tan (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.tan (d + e * x)) n ≠ 0 := (hb1.and hb2).mono fun x h
    h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.tan (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi439r9Nondeg_holdsF_real : IntegrationNum1.rubi439r9Nondeg.HoldsF .real :=
  rubi439r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_dbl

theorem rubi439r9Nondeg_holdsF_complex : IntegrationNum1.rubi439r9Nondeg.HoldsF .complex :=
  rubi439r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_dbl

/-- 4.3.9 #10: rewriting as another integral. -/
private theorem rubi439r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi439r10Nondeg.conditions
      IntegrationNum1.rubi439r10Nondeg.body
      IntegrationNum1.rubi439r10Nondeg.result IntegrationNum1.rubi439r10Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi439r10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .cot (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .cot (d + e * x)) n +
      c * P.pow (I.fn .cot (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .cot (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .cot (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi439r10Nondeg_holdsF_real : IntegrationNum1.rubi439r10Nondeg.HoldsF .real :=
  rubi439r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_dbl

theorem rubi439r10Nondeg_holdsF_complex : IntegrationNum1.rubi439r10Nondeg.HoldsF .complex :=
  rubi439r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_dbl

omit [CharZero 𝕜] in
/-- 4.3.9 #13: rewriting as another integral. -/
private theorem rubi439r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (one_tan : ∀ z, I.tanDefined z → 1 + I.tan z ^ 2 ≠ 0 ∧ I.fn .sec z ^ 2 = 1 + I.tan z ^ 2) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi439r13Nondeg.conditions
      IntegrationNum1.rubi439r13Nondeg.body
      IntegrationNum1.rubi439r13Nondeg.result IntegrationNum1.rubi439r13Nondeg.integrals
        IntegrationNum1.rubi439r13Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi439r13Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, he, hf⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, I.tanDefined (d + e * x) := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (d + e * x)) m := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.tan (d + e * x)) n := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.tan (d + e * x)) (2 * n) := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (f * I.tan (d + e * x)) n +
      c * P.pow (f * I.tan (d + e * x)) (2 * n)) p := by tauto
  have hd := tand d e t hb1.self_of_nhds
  have h0 := (one_tan _ hb1.self_of_nhds).1
  have h2 := hb2.self_of_nhds
  have h3 := hb3.self_of_nhds
  have h4 := hb4.self_of_nhds
  have h5 := hb5.self_of_nhds
  generalize hT : I.tan (d + e * t) = T at *
  have e1 : f * T * f⁻¹ = T := by field_simp
  have h6 : f ^ 2 + (f * T) ^ 2 ≠ 0 := by
    rw [show f ^ 2 + (f * T) ^ 2 = f ^ 2 * (1 + T ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hf) h0
  have hc : ContinuousAt (fun x => a + b * P.pow x n + c * P.pow x (2 * n)) (f * T) :=
    (continuousAt_const.add (continuousAt_const.mul (K.deriv _ _ h3).continuousAt)).add
      (continuousAt_const.mul (K.deriv _ _ h4).continuousAt)
  refine ⟨⟨hb1, ⟨⟨⟨Or.inl hf, ?_⟩, ⟨K.defined_nhds _ _ h3, K.defined_nhds _ _ h4⟩,
    hc.eventually (K.defined_nhds _ _ h5)⟩, ?_⟩⟩, fun Φ h1 => ⟨Or.inl he, ?_⟩⟩
  · have h7 : ContinuousAt (fun x => x * f⁻¹) (f * T) := by fun_prop
    exact h7.eventually (K.defined_nhds _ _
      (show P.powDefined (f * T * f⁻¹) m by rw [e1]; exact h2))
  · have h7 : ContinuousAt (fun x => f ^ 2 + x ^ 2) (f * T) := by fun_prop
    exact (h7.eventually_ne h6).mono fun x h => Or.inl h
  refine ((h1.comp_of_eq t (hd.const_mul f) (by simp only [hT])).const_mul _).congr_deriv ?_
  rw [e1]
  field_simp

theorem rubi439r13Nondeg_holdsF_real : IntegrationNum1.rubi439r13Nondeg.HoldsF .real :=
  rubi439r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand real_one_tan

theorem rubi439r13Nondeg_holdsF_complex : IntegrationNum1.rubi439r13Nondeg.HoldsF .complex :=
  rubi439r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand
    complex_one_tan

omit [CharZero 𝕜] in
/-- 4.3.9 #14: rewriting as another integral. -/
private theorem rubi439r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd2 : ∀ a b t, I.fnDefined .cot (a + b * t) →
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(1 + I.fn .cot (a + b * t) ^ 2) * b) t)
    (one_cot : ∀ z, I.fnDefined .cot z →
      1 + I.fn .cot z ^ 2 ≠ 0 ∧ I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi439r14Nondeg.conditions
      IntegrationNum1.rubi439r14Nondeg.body
      IntegrationNum1.rubi439r14Nondeg.result IntegrationNum1.rubi439r14Nondeg.integrals
        IntegrationNum1.rubi439r14Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi439r14Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, he, hf⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, I.fnDefined .cot (d + e * x) := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .cot (d + e * x)) m := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.fn .cot (d + e * x)) n := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.fn .cot (d + e * x)) (2 * n) := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (f * I.fn .cot (d + e * x)) n +
      c * P.pow (f * I.fn .cot (d + e * x)) (2 * n)) p := by tauto
  have hd := cotd2 d e t hb1.self_of_nhds
  have h0 := (one_cot _ hb1.self_of_nhds).1
  have h2 := hb2.self_of_nhds
  have h3 := hb3.self_of_nhds
  have h4 := hb4.self_of_nhds
  have h5 := hb5.self_of_nhds
  generalize hT : I.fn .cot (d + e * t) = T at *
  have e1 : f * T * f⁻¹ = T := by field_simp
  have h6 : f ^ 2 + (f * T) ^ 2 ≠ 0 := by
    rw [show f ^ 2 + (f * T) ^ 2 = f ^ 2 * (1 + T ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hf) h0
  have hc : ContinuousAt (fun x => a + b * P.pow x n + c * P.pow x (2 * n)) (f * T) :=
    (continuousAt_const.add (continuousAt_const.mul (K.deriv _ _ h3).continuousAt)).add
      (continuousAt_const.mul (K.deriv _ _ h4).continuousAt)
  refine ⟨⟨hb1, ⟨⟨⟨Or.inl hf, ?_⟩, ⟨K.defined_nhds _ _ h3, K.defined_nhds _ _ h4⟩,
    hc.eventually (K.defined_nhds _ _ h5)⟩, ?_⟩⟩, fun Φ h1 => ⟨Or.inl he, ?_⟩⟩
  · have h7 : ContinuousAt (fun x => x * f⁻¹) (f * T) := by fun_prop
    exact h7.eventually (K.defined_nhds _ _
      (show P.powDefined (f * T * f⁻¹) m by rw [e1]; exact h2))
  · have h7 : ContinuousAt (fun x => f ^ 2 + x ^ 2) (f * T) := by fun_prop
    exact (h7.eventually_ne h6).mono fun x h => Or.inl h
  refine ((h1.comp_of_eq t (hd.const_mul f) (by simp only [hT])).const_mul _).neg.congr_deriv ?_
  rw [e1]
  field_simp

theorem rubi439r14Nondeg_holdsF_real : IntegrationNum1.rubi439r14Nondeg.HoldsF .real :=
  rubi439r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd2 real_one_cot

theorem rubi439r14Nondeg_holdsF_complex : IntegrationNum1.rubi439r14Nondeg.HoldsF .complex :=
  rubi439r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd2
    complex_one_cot

/-- 4.3.9 #15: rewriting as another integral. -/
private theorem rubi439r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi439r15Nondeg.conditions
      IntegrationNum1.rubi439r15Nondeg.body
      IntegrationNum1.rubi439r15Nondeg.result IntegrationNum1.rubi439r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi439r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.tan (d + e * x)) n +
      c * P.pow (I.tan (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.tan (d + e * x)) n ≠ 0 := (hb1.and hb2).mono fun x h
    h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.tan (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi439r15Nondeg_holdsF_real : IntegrationNum1.rubi439r15Nondeg.HoldsF .real :=
  rubi439r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_dbl

theorem rubi439r15Nondeg_holdsF_complex : IntegrationNum1.rubi439r15Nondeg.HoldsF .complex :=
  rubi439r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_dbl

/-- 4.3.9 #16: rewriting as another integral. -/
private theorem rubi439r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi439r16Nondeg.conditions
      IntegrationNum1.rubi439r16Nondeg.body
      IntegrationNum1.rubi439r16Nondeg.result IntegrationNum1.rubi439r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi439r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .cot (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .cot (d + e * x)) n +
      c * P.pow (I.fn .cot (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .cot (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .cot (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi439r16Nondeg_holdsF_real : IntegrationNum1.rubi439r16Nondeg.HoldsF .real :=
  rubi439r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_dbl

theorem rubi439r16Nondeg_holdsF_complex : IntegrationNum1.rubi439r16Nondeg.HoldsF .complex :=
  rubi439r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_dbl

omit [CharZero 𝕜] in
/-- 4.3.10 #5: splitting into two integrals. -/
private theorem rubi4310r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4310r5Nondeg.conditions
      IntegrationNum1.rubi4310r5Nondeg.body
      IntegrationNum1.rubi4310r5Nondeg.result IntegrationNum1.rubi4310r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4310r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨-, -, hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb3m := hb3.mono fun x h => K.defined_add_neg_one h
  have hb3n := hb3.mono fun x h => K.defined_add_neg_two h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb2.self_of_nhds
  refine ((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v)) hb3m.self_of_nhds
    (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).add
    ((h2.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb30, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb30]
  generalize P.pow (b * I.tan (e + f * t)) n = W
  generalize P.pow (c + d * t) m = U
  generalize I.tan (e + f * t) = tn at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : b * tn = z3 at *
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  clear hn1 hn2 hb10 hb30
  grind

theorem rubi4310r5Nondeg_holdsF_real : IntegrationNum1.rubi4310r5Nondeg.HoldsF .real :=
  rubi4310r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand

theorem rubi4310r5Nondeg_holdsF_complex : IntegrationNum1.rubi4310r5Nondeg.HoldsF .complex :=
  rubi4310r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand

omit [CharZero 𝕜] in
/-- 4.3.11 #1: rewriting as another integral. -/
private theorem r4311c1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (pinv : ∀ u p (k : ℤ), P.powDefined u p → p * k = 1 → P.pow u p ^ k = u)
    (neg : ∀ u p, P.powDefined u p →
      P.pow u p ≠ 0 ∧ P.pow u (-p) = (P.pow u p)⁻¹ ∧ P.powDefined u (-p))
    (opn : ∀ c d t,
      (I.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, I.tanDefined (c + d * x)) ∧
        ContinuousAt (fun x => I.tan (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .sec (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .sec (c + d * x)) t) ∧
      (I.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .csc (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .cot (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .cot (c + d * x)) t)) :
    AntiderivSubstHoldsF I P "x" Lp43Elementary.r4311c1.conditions Lp43Elementary.r4311c1.body
      Lp43Elementary.r4311c1.result Lp43Elementary.r4311c1.integrals Lp43Elementary.r4311c1.substs := by
  intro env hcs t hF
  simp [Lp43Elementary.r4311c1, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hn, k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have hn0 : n ≠ 0 := hn.elim id (K.ne_zero _ _)
  have hN := (neg _ _ hb1.self_of_nhds).1
  have e1 : n⁻¹ + -1 = ((k - 1 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have e2 := pinv t n k hb1.self_of_nhds (by rw [← hk]; exact mul_inv_cancel₀ hn0)
  have hd := hb2.self_of_nhds
  have ho := (opn c d (P.pow t n)).1 (hd)
  refine ⟨⟨hb1, ⟨hn, e1 ▸ K.int_defined_nhds hN _⟩, ho.1,
    (continuousAt_const.add (continuousAt_const.mul ho.2.1)).eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)⟩, fun Φ h1 => ⟨hn, ?_⟩⟩
  refine ((h1.comp t (K.hasDerivAt_var hb1.self_of_nhds)).const_mul _).congr_deriv ?_
  rw [e1, K.pow_int, zpow_sub_one₀ hN, e2]
  field_simp

theorem r4311c1_holdsF_real : Lp43Elementary.r4311c1.HoldsF .real :=
  r4311c1_holdsF Interp.real PowerExt.real PowerCalc.real real_pinv real_neg real_opn

theorem r4311c1_holdsF_complex : Lp43Elementary.r4311c1.HoldsF .complex :=
  r4311c1_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_pinv complex_neg
    complex_opn

omit [CharZero 𝕜] in
/-- 4.3.11 #2: rewriting as another integral. -/
private theorem r4311c2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (pinv : ∀ u p (k : ℤ), P.powDefined u p → p * k = 1 → P.pow u p ^ k = u)
    (neg : ∀ u p, P.powDefined u p →
      P.pow u p ≠ 0 ∧ P.pow u (-p) = (P.pow u p)⁻¹ ∧ P.powDefined u (-p))
    (opn : ∀ c d t,
      (I.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, I.tanDefined (c + d * x)) ∧
        ContinuousAt (fun x => I.tan (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .sec (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .sec (c + d * x)) t) ∧
      (I.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .csc (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .cot (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .cot (c + d * x)) t))
    (cotdf : ∀ z, I.fnDefined .cot z → I.fnDefined .csc z) :
    AntiderivSubstHoldsF I P "x" Lp43Elementary.r4311c2.conditions Lp43Elementary.r4311c2.body
      Lp43Elementary.r4311c2.result Lp43Elementary.r4311c2.integrals Lp43Elementary.r4311c2.substs := by
  intro env hcs t hF
  simp [Lp43Elementary.r4311c2, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hn, k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have hn0 : n ≠ 0 := hn.elim id (K.ne_zero _ _)
  have hN := (neg _ _ hb1.self_of_nhds).1
  have e1 : n⁻¹ + -1 = ((k - 1 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have e2 := pinv t n k hb1.self_of_nhds (by rw [← hk]; exact mul_inv_cancel₀ hn0)
  have hd := hb2.self_of_nhds
  have ho := (opn c d (P.pow t n)).2 (cotdf _ hd)
  refine ⟨⟨hb1, ⟨hn, e1 ▸ K.int_defined_nhds hN _⟩, ho.2.2.1,
    (continuousAt_const.add (continuousAt_const.mul ho.2.2.2)).eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)⟩, fun Φ h1 => ⟨hn, ?_⟩⟩
  refine ((h1.comp t (K.hasDerivAt_var hb1.self_of_nhds)).const_mul _).congr_deriv ?_
  rw [e1, K.pow_int, zpow_sub_one₀ hN, e2]
  field_simp

theorem r4311c2_holdsF_real : Lp43Elementary.r4311c2.HoldsF .real :=
  r4311c2_holdsF Interp.real PowerExt.real PowerCalc.real real_pinv real_neg real_opn real_cotdf

theorem r4311c2_holdsF_complex : Lp43Elementary.r4311c2.HoldsF .complex :=
  r4311c2_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_pinv complex_neg
    complex_opn complex_cotdf

omit [CharZero 𝕜] in
/-- 4.3.11 #19: rewriting as another integral. -/
private theorem rubi4311r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4311r19Nondeg.conditions
      IntegrationNum1.rubi4311r19Nondeg.body
      IntegrationNum1.rubi4311r19Nondeg.result IntegrationNum1.rubi4311r19Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4311r19Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, rfl, ⟨hb, hn⟩, hp⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .sec (a + b * P.pow x k) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sec (a + b * P.pow x k)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k + 1) := hb5.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.cos (a + b * P.pow t k) ≠ 0 := fun h => h40 (by simp [tri.2.1, h])
  have hd := (hasDerivAt_sec trig tri.2.1 a b (P.pow t k) h0).comp t
    (K.hasDerivAt_var hb2.self_of_nhds)
  refine ((((K.hasDerivAt_var hb6.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => I.fn .sec (a + b * P.pow v k)) hb4.self_of_nhds hd)).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ ht, K.pow_eq (p := m) (-k) ht (by push_cast; ring)]
  generalize P.pow (I.fn .sec (a + b * P.pow t k)) p = W
  have h3 := zpow_ne_zero k ht
  simp only [K.pow_int, K.pow_one, tri.1, tri.2.1, tri.2.2.1, cot, zpow_neg] at *
  generalize t ^ k = T at *
  generalize hz : a + b * T = z at *
  field_simp
  ring

theorem rubi4311r19Nondeg_holdsF_real : IntegrationNum1.rubi4311r19Nondeg.HoldsF .real :=
  rubi4311r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_csc
    real_cot

theorem rubi4311r19Nondeg_holdsF_complex : IntegrationNum1.rubi4311r19Nondeg.HoldsF .complex :=
  rubi4311r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig
    complex_tri complex_csc complex_cot

omit [CharZero 𝕜] in
/-- 4.3.11 #20: rewriting as another integral. -/
private theorem rubi4311r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4311r20Nondeg.conditions
      IntegrationNum1.rubi4311r20Nondeg.body
      IntegrationNum1.rubi4311r20Nondeg.result IntegrationNum1.rubi4311r20Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4311r20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, rfl, ⟨hb, hn⟩, hp⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (a + b * P.pow x k) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csc (a + b * P.pow x k)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k + 1) := hb5.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.sin (a + b * P.pow t k) ≠ 0 := fun h => h40 (by simp [tri.2.2.1, h])
  have hd := (hasDerivAt_csc trig tri.2.2.1 a b (P.pow t k) h0).comp t
    (K.hasDerivAt_var hb2.self_of_nhds)
  refine ((((K.hasDerivAt_var hb6.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => I.fn .csc (a + b * P.pow v k)) hb4.self_of_nhds hd)).mul_const _).neg.add
      (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ ht, K.pow_eq (p := m) (-k) ht (by push_cast; ring)]
  generalize P.pow (I.fn .csc (a + b * P.pow t k)) p = W
  have h3 := zpow_ne_zero k ht
  simp only [K.pow_int, K.pow_one, tri.1, tri.2.1, tri.2.2.1, cot, zpow_neg] at *
  generalize t ^ k = T at *
  generalize hz : a + b * T = z at *
  field_simp
  ring

theorem rubi4311r20Nondeg_holdsF_real : IntegrationNum1.rubi4311r20Nondeg.HoldsF .real :=
  rubi4311r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_csc
    real_cot

theorem rubi4311r20Nondeg_holdsF_complex : IntegrationNum1.rubi4311r20Nondeg.HoldsF .complex :=
  rubi4311r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig
    complex_tri complex_csc complex_cot

/-- 4.3.2.1 #5 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r5_counterexample_holdsF_complex :
    ¬Lp54Tangent.r5.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r5.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r5, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r5.body := by
    simp [Lp54Tangent.r5, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r5.integrals.lookup s).getD Lp54Tangent.r5.body) *
        v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r5.integrals.lookup i.1).getD Lp54Tangent.r5.body) = i.2 := by
        simp [Lp54Tangent.r5] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r5, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_neg] at hG

/-- 4.3.2.1 #6 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r6_counterexample_holdsF_complex :
    ¬Lp54Tangent.r6.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r6.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r6, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r6.body := by
    simp [Lp54Tangent.r6, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r6.integrals.lookup s).getD Lp54Tangent.r6.body) *
        v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r6.integrals.lookup i.1).getD Lp54Tangent.r6.body) = i.2 := by
        simp [Lp54Tangent.r6] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r6, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_neg] at hG

/-- 4.3.2.1 #21 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r21_counterexample_holdsF_complex :
    ¬Lp54Tangent.r21.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -2 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r21.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r21, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r21.body := by
    simp [Lp54Tangent.r21, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r21.integrals.lookup s).getD Lp54Tangent.r21.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r21.integrals.lookup i.1).getD Lp54Tangent.r21.body) = i.2 := by
        simp [Lp54Tangent.r21] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r21, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_2, iv_m2, iv_neg] at hG

/-- 4.3.2.1 #26 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r26_counterexample_holdsF_complex :
    ¬Lp54Tangent.r26.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then -1 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r26.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r26, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2, iv_nonneg]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r26.body := by
    simp [Lp54Tangent.r26, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r26.integrals.lookup s).getD Lp54Tangent.r26.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r26.integrals.lookup i.1).getD Lp54Tangent.r26.body) = i.2 := by
        simp [Lp54Tangent.r26] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r26, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_2, iv_neg] at hG

/-- 4.3.2.1 #27 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r27_counterexample_holdsF_complex :
    ¬Lp54Tangent.r27.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else if s = "n" then 1 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r27.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r27, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2, iv_nonneg]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r27.body := by
    simp [Lp54Tangent.r27, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r27.integrals.lookup s).getD Lp54Tangent.r27.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r27.integrals.lookup i.1).getD Lp54Tangent.r27.body) = i.2 := by
        simp [Lp54Tangent.r27] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r27, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_2, iv_neg] at hG

/-- 4.3.2.1 #28 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r28_counterexample_holdsF_complex :
    ¬Lp54Tangent.r28.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -2 else if s = "n" then 1 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r28.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r28, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2, iv_nonneg]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r28.body := by
    simp [Lp54Tangent.r28, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r28.integrals.lookup s).getD Lp54Tangent.r28.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r28.integrals.lookup i.1).getD Lp54Tangent.r28.body) = i.2 := by
        simp [Lp54Tangent.r28] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r28, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_m2, iv_neg] at hG

/-- 4.3.2.1 #29 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r29_counterexample_holdsF_complex :
    ¬Lp54Tangent.r29.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then -2 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r29.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r29, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2, iv_nonneg]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r29.body := by
    simp [Lp54Tangent.r29, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r29.integrals.lookup s).getD Lp54Tangent.r29.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r29.integrals.lookup i.1).getD Lp54Tangent.r29.body) = i.2 := by
        simp [Lp54Tangent.r29] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r29, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_2, iv_nonneg, iv_neg] at hG

/-- 4.3.2.1 #30 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r30_counterexample_holdsF_complex :
    ¬Lp54Tangent.r30.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "n" then 2⁻¹ else 0
  have hcs : ∀ c ∈ Lp54Tangent.r30.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r30, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2, iv_nonneg]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r30.body := by
    simp [Lp54Tangent.r30, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r30.integrals.lookup s).getD Lp54Tangent.r30.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r30.integrals.lookup i.1).getD Lp54Tangent.r30.body) = i.2 := by
        simp [Lp54Tangent.r30] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r30, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_neg] at hG

/-- 4.3.2.1 #31 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r31_counterexample_holdsF_complex :
    ¬Lp54Tangent.r31.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "n" then 2 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r31.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r31, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r31.body := by
    simp [Lp54Tangent.r31, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r31.integrals.lookup s).getD Lp54Tangent.r31.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r31.integrals.lookup i.1).getD Lp54Tangent.r31.body) = i.2 := by
        simp [Lp54Tangent.r31] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r31, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_2, iv_neg] at hG

/-- 4.3.2.1 #33 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r33_counterexample_holdsF_complex :
    ¬Lp54Tangent.r33.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "n" then -1 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r33.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r33, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r33.body := by
    simp [Lp54Tangent.r33, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r33.integrals.lookup s).getD Lp54Tangent.r33.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r33.integrals.lookup i.1).getD Lp54Tangent.r33.body) = i.2 := by
        simp [Lp54Tangent.r33] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r33, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_neg] at hG

/-- 4.3.2.1 #34 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r34_counterexample_holdsF_complex :
    ¬Lp54Tangent.r34.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 2 else if s = "n" then -2 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r34.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r34, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2, iv_4, iv_m4, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r34.body := by
    simp [Lp54Tangent.r34, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r34.integrals.lookup s).getD Lp54Tangent.r34.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r34.integrals.lookup i.1).getD Lp54Tangent.r34.body) = i.2 := by
        simp [Lp54Tangent.r34] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r34, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_2, iv_neg] at hG

/-- 4.3.2.1 #37 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r37_counterexample_holdsF_complex :
    ¬Lp54Tangent.r37.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 2 else if s = "n" then 1 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r37.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r37, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2, iv_4, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r37.body := by
    simp [Lp54Tangent.r37, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r37.integrals.lookup s).getD Lp54Tangent.r37.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r37.integrals.lookup i.1).getD Lp54Tangent.r37.body) = i.2 := by
        simp [Lp54Tangent.r37] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r37, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_2, iv_neg] at hG

/-- 4.3.2.1 #38 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r38_counterexample_holdsF_complex :
    ¬Lp54Tangent.r38.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r38.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r38, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2, iv_m2, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r38.body := by
    simp [Lp54Tangent.r38, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
    exact (intValue?_eq _ _).2 (by norm_num)
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r38.integrals.lookup s).getD Lp54Tangent.r38.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r38.integrals.lookup i.1).getD Lp54Tangent.r38.body) = i.2 := by
        simp [Lp54Tangent.r38] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r38, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_2, iv_neg] at hG

/-- 4.3.2.1 #39 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r39_counterexample_holdsF_complex :
    ¬Lp54Tangent.r39.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else if s = "n" then 2 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r39.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r39, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2, iv_m2, iv_4, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r39.body := by
    simp [Lp54Tangent.r39, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r39.integrals.lookup s).getD Lp54Tangent.r39.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r39.integrals.lookup i.1).getD Lp54Tangent.r39.body) = i.2 := by
        simp [Lp54Tangent.r39] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r39, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_2, iv_neg] at hG

/-- 4.3.2.1 #40 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r40_counterexample_holdsF_complex :
    ¬Lp54Tangent.r40.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else if s = "n" then 1 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r40.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r40, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2, iv_m2, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r40.body := by
    simp [Lp54Tangent.r40, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r40.integrals.lookup s).getD Lp54Tangent.r40.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r40.integrals.lookup i.1).getD Lp54Tangent.r40.body) = i.2 := by
        simp [Lp54Tangent.r40] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r40, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_neg] at hG

/-- 4.3.2.1 #41 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r41_counterexample_holdsF_complex :
    ¬Lp54Tangent.r41.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then 2 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r41.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r41, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2, iv_4, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r41.body := by
    simp [Lp54Tangent.r41, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r41.integrals.lookup s).getD Lp54Tangent.r41.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r41.integrals.lookup i.1).getD Lp54Tangent.r41.body) = i.2 := by
        simp [Lp54Tangent.r41] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r41, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_neg] at hG

/-- 4.3.2.1 #42 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem r42_counterexample_holdsF_complex :
    ¬Lp54Tangent.r42.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then -2 else 0
  have hcs : ∀ c ∈ Lp54Tangent.r42.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp54Tangent.r42, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2, iv_m2, iv_m4, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp54Tangent.r42.body := by
    simp [Lp54Tangent.r42, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp54Tangent.r42.integrals.lookup s).getD Lp54Tangent.r42.body)
        * v)
    (fun i hi => by
      have hJ : ((Lp54Tangent.r42.integrals.lookup i.1).getD Lp54Tangent.r42.body) = i.2 := by
        simp [Lp54Tangent.r42] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp54Tangent.r42, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_2, iv_nonneg, iv_neg] at hG

/-- 4.3.3.1 #13 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = -i`, the result divides by `b c + a d
  = 0`. -/
theorem r4331c13_counterexample_holdsF_complex :
    ¬Lp49Elementary.r4331c13.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "A" then 1 else if s = "B" then 0 else if s = "d"
    then -Complex.I else 0
  have hcs : ∀ c ∈ Lp49Elementary.r4331c13.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp49Elementary.r4331c13, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      iv_2]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp49Elementary.r4331c13.body := by
    simp [Lp49Elementary.r4331c13, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((Lp49Elementary.r4331c13.integrals.lookup s).getD
        Lp49Elementary.r4331c13.body) * v)
    (fun i hi => by
      have hJ : ((Lp49Elementary.r4331c13.integrals.lookup i.1).getD Lp49Elementary.r4331c13.body)
        = i.2 := by
        simp [Lp49Elementary.r4331c13] at hi
        rcases hi with rfl | rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp49Elementary.r4331c13, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_neg] at hG

end OSR.Rubi.Section4_3
