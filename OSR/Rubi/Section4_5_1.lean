module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp40Elementary
public import OSR.Handoff.Lp41Elementary
public import OSR.Handoff.Lp43Elementary
public import OSR.Handoff.Lp46Elementary
public import OSR.Handoff.Lp46ElementaryRepairs
public import OSR.Handoff.Lp47Elementary
public import OSR.Handoff.Lp47ElementaryPole
public import OSR.Handoff.Lp50Elementary
public import OSR.Handoff.Lp50ElementaryRepairs
public import OSR.Handoff.Lp52Elementary
public import OSR.Handoff.Lp52ElementaryRepairs
public import OSR.IntegrationNum1.Secant
public import OSR.IntegrationRec176
public import OSR.IntegrationRec177
public import OSR.IntegrationRec178
public import OSR.IntegrationRec190
public import OSR.IntegrationRec191
public import OSR.IntegrationRec193
public import OSR.IntegrationRec194

@[expose] public section

/-! # RUBI §4.5.1: powers of secants and of `a + b sec`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. Rubi
  4.16.1 numbers. -/

namespace OSR.Rubi.Section4_5_1

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] IntegrationRec176.rubi4510r8
  IntegrationRec176.rubi4512r49
  IntegrationRec177.rubi4510r5
  IntegrationRec177.rubi4510r7
  IntegrationRec177.rubi4510r9
  IntegrationRec177.rubi4512r2
  IntegrationRec177.rubi4512r23
  IntegrationRec177.rubi4512r50
  IntegrationRec177.rubi4512r53
  IntegrationRec177.rubi4514r3
  IntegrationRec178.rubi4510r6
  IntegrationRec178.rubi4512r1
  IntegrationRec178.rubi4512r52
  IntegrationRec178.rubi4512r7
  IntegrationRec190.rubi4511r17x
  IntegrationRec190.rubi4511r18
  IntegrationRec190.rubi4512r26
  IntegrationRec191.rubi4512r54
  IntegrationRec193.rubi4512r55
  IntegrationRec194.rubi4513r3
  Lp46Elementary.r4511c10
  Lp46Elementary.r4511c12
  Lp46Elementary.r4511c17
  Lp46Elementary.r4511c20
  Lp47Elementary.r4513c5
  Lp50Elementary.r4514c10
  Lp52Elementary.r4512c36
  Lp52Elementary.r4512c37
  Lp52Elementary.r4512c75
  Lp52Elementary.r4512c78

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

private theorem real_root (u : ℝ) (_ : Interp.real.rootDefined u 2)
    (h0 : Interp.real.root u 2 ≠ 0) : Interp.real.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => Interp.real.root w 2) ((2 * Interp.real.root u 2)⁻¹) u := by
  have hu : 0 < u := by
    by_contra hn; exact h0 (Real.sqrt_eq_zero_of_nonpos (not_lt.1 hn))
  exact ⟨Real.sq_sqrt hu.le, by simpa [Interp.real] using Real.hasDerivAt_sqrt hu.ne'⟩

private theorem complex_root (u : ℂ) (h : Interp.complex.rootDefined u 2)
    (h0 : Interp.complex.root u 2 ≠ 0) : Interp.complex.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => Interp.complex.root w 2) ((2 * Interp.complex.root u 2)⁻¹) u := by
  have e2 (z : ℂ) : (z ^ ((2 : ℂ)⁻¹)) ^ 2 = z := by
    rw [← Complex.cpow_nat_mul]; simp
  have e (z : ℂ) : Interp.complex.root z 2 = z ^ ((2 : ℂ)⁻¹) := by
    simp [Interp.complex, FnC.sqrt]
  simp only [e] at h0 ⊢
  have hu0 : u ≠ 0 := fun h' => h0 (by simp [h'])
  have hu : u ∈ Complex.slitPlane := h.2.resolve_right hu0
  refine ⟨e2 u, (((hasDerivAt_id u).cpow_const hu)).congr_deriv ?_⟩
  simp only [id]
  rw [Complex.cpow_sub _ _ hu0]
  have h2 := e2 u
  simp only [Complex.cpow_one]
  generalize u ^ ((2 : ℂ)⁻¹) = r at *
  field_simp
  rw [h2]

private theorem half_real (k : ℤ) (h : (2 : ℝ)⁻¹ = k) : False := by
  have h2 : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; rw [← h]; norm_num
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

private theorem half_complex (k : ℤ) (h : (2 : ℂ)⁻¹ = k) : False :=
  half_real k (by have := congrArg Complex.re h; simpa using this)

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

private theorem real_tand (a b t : ℝ) (h : Interp.real.tanDefined (a + b * t)) :
    HasDerivAt (fun v => Interp.real.tan (a + b * v))
      ((1 + Interp.real.tan (a + b * t) ^ 2) * b) t := by
  refine (hasDerivAt_tan real_trig real_tri.1 a b t h).congr_deriv ?_
  rw [real_tri.1]
  have h1 := real_trig.2.2 (a + b * t)
  have h2 : Interp.real.cos (a + b * t) ≠ 0 := h
  field_simp
  linear_combination -b * h1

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

private theorem complex_tand (a b t : ℂ) (h : Interp.complex.tanDefined (a + b * t)) :
    HasDerivAt (fun v => Interp.complex.tan (a + b * v))
      ((1 + Interp.complex.tan (a + b * t) ^ 2) * b) t := by
  refine (hasDerivAt_tan complex_trig complex_tri.1 a b t h).congr_deriv ?_
  rw [complex_tri.1]
  have h1 := complex_trig.2.2 (a + b * t)
  have h2 : Interp.complex.cos (a + b * t) ≠ 0 := h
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

private theorem real_tandf (z : ℝ) (h : Interp.real.cos z ≠ 0) : Interp.real.tanDefined z := h

private theorem complex_tandf (z : ℂ) (h : Interp.complex.cos z ≠ 0) : Interp.complex.tanDefined z
  := h

private theorem real_ord3 (a : ℝ) (h : Interp.real.lt a 0) : ¬a = 0 := by
  rintro rfl
  simp [Interp.real] at h

private theorem complex_ord3 (a : ℂ) (h : Interp.complex.lt a 0) : ¬a = 0 := by
  rintro rfl
  simp [Interp.complex] at h

private theorem real_secdf (z : ℝ) (h : Interp.real.fnDefined .sec z) : Interp.real.tanDefined z :=
  h

private theorem complex_secdf (z : ℂ) (h : Interp.complex.fnDefined .sec z) :
  Interp.complex.tanDefined z := h

private theorem real_pinv (u p : ℝ) (k : ℤ) (h : PowerExt.real.powDefined u p) (hp : p * k = 1) :
    PowerExt.real.pow u p ^ k = u := by
  change (u ^ p) ^ k = u
  rcases h with h | ⟨h, j, rfl⟩
  · rw [← Real.rpow_intCast, ← Real.rpow_mul h.le, hp, Real.rpow_one]
  · rw [Real.rpow_intCast, ← zpow_mul, show j * k = 1 by exact_mod_cast hp, zpow_one]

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

private theorem complex_pinv (u p : ℂ) (k : ℤ) (h : PowerExt.complex.powDefined u p)
  (hp : p * k = 1) :
    PowerExt.complex.pow u p ^ k = u := by
  change (u ^ p) ^ k = u
  rw [← Complex.cpow_mul_int, hp, Complex.cpow_one]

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

/-- 4.5.1.1 #10: lowering `n` by 2. -/
private theorem r4511c10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp46Elementary.r4511c10Nondeg.conditions
      Lp46Elementary.r4511c10Nondeg.body
      Lp46Elementary.r4511c10Nondeg.result Lp46Elementary.r4511c10Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp46Elementary.r4511c10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hl1, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (c + d * v)) hb2n.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (c + d * t)) n = V
  have hsc := cscr (c + d * t) hb1.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : n + -1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hb20 hl1
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hb20 hl1
    grind

theorem r4511c10Nondeg_holdsF_real : Lp46Elementary.r4511c10Nondeg.HoldsF .real :=
  r4511c10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_ord

theorem r4511c10Nondeg_holdsF_complex : Lp46Elementary.r4511c10Nondeg.HoldsF .complex :=
  r4511c10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_ord

/-- 4.5.1.1 #12: raising `n` by 1. -/
private theorem r4511c12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    AntiderivRecHoldsF I P "x" Lp46Elementary.r4511c12Nondeg.conditions
      Lp46Elementary.r4511c12Nondeg.body
      Lp46Elementary.r4511c12Nondeg.result Lp46Elementary.r4511c12Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp46Elementary.r4511c12Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hx : ¬2 * n + 1 = 0 := ord2.1 _ hcs.2.1
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, -, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬2 * n + 1 = 0 := by grind
  have hg2 : ¬a ^ 2 = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb1.self_of_nhds
  refine ((((hco.mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (c + d * v))
    hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (c + d * t)) n = V
  have hsc := cscr (c + d * t) hb1.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : 2 * n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind

theorem r4511c12Nondeg_holdsF_real : Lp46Elementary.r4511c12Nondeg.HoldsF .real :=
  r4511c12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_ord real_ord2

theorem r4511c12Nondeg_holdsF_complex : Lp46Elementary.r4511c12Nondeg.HoldsF .complex :=
  r4511c12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_ord complex_ord2

/-- 4.5.1.1 #17: lowering `n` by 3. -/
private theorem r4511c17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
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
    AntiderivRecHoldsF I P "x" Lp46Elementary.r4511c17Nondeg.conditions
      Lp46Elementary.r4511c17Nondeg.body
      Lp46Elementary.r4511c17Nondeg.result Lp46Elementary.r4511c17Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp46Elementary.r4511c17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have hx : ¬n + -1 = 0 := (ord2.2.1 _ hcs.2.1).1
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2k := hb2.mono fun x h => defined_add_neg_three K h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (c + d * v)) hb2n.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, pow_add_neg_three K _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (c + d * t)) n = V
  have hsc := cscr (c + d * t) hb1.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : n + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hg1 hb20
  grind

theorem r4511c17Nondeg_holdsF_real : Lp46Elementary.r4511c17Nondeg.HoldsF .real :=
  r4511c17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_ord2

theorem r4511c17Nondeg_holdsF_complex : Lp46Elementary.r4511c17Nondeg.HoldsF .complex :=
  r4511c17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_ord2

/-- 4.5.1.1 #20: raising `n` by 1. -/
private theorem r4511c20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp46Elementary.r4511c20Nondeg.conditions
      Lp46Elementary.r4511c20Nondeg.body
      Lp46Elementary.r4511c20Nondeg.result Lp46Elementary.r4511c20Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp46Elementary.r4511c20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, -, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (c + d * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (c + d * t)) n = V
  have hsc := cscr (c + d * t) hb1.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hg1 hb20 hl1
  grind

theorem r4511c20Nondeg_holdsF_real : Lp46Elementary.r4511c20Nondeg.HoldsF .real :=
  r4511c20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_ord

theorem r4511c20Nondeg_holdsF_complex : Lp46Elementary.r4511c20Nondeg.HoldsF .complex :=
  r4511c20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_ord

omit [CharZero 𝕜] in
/-- 4.5.1.2 #1: splitting into two integrals. -/
private theorem rubi4512r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4512r1Nondeg.conditions
      IntegrationNum1.rubi4512r1Nondeg.body
      IntegrationNum1.rubi4512r1Nondeg.result IntegrationNum1.rubi4512r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4512r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn1 := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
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
  field_simp
  subst hz2
  clear hn1 hb20
  grind

theorem rubi4512r1Nondeg_holdsF_real : IntegrationNum1.rubi4512r1Nondeg.HoldsF .real :=
  rubi4512r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4512r1Nondeg_holdsF_complex : IntegrationNum1.rubi4512r1Nondeg.HoldsF .complex :=
  rubi4512r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

omit [CharZero 𝕜] in
/-- 4.5.1.2 #2: splitting into two integrals. -/
private theorem rubi4512r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4512r2Nondeg.conditions
      IntegrationNum1.rubi4512r2Nondeg.body
      IntegrationNum1.rubi4512r2Nondeg.result IntegrationNum1.rubi4512r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4512r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn1 := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add h2).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hb20
  grind

theorem rubi4512r2Nondeg_holdsF_real : IntegrationNum1.rubi4512r2Nondeg.HoldsF .real :=
  rubi4512r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4512r2Nondeg_holdsF_complex : IntegrationNum1.rubi4512r2Nondeg.HoldsF .complex :=
  rubi4512r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.1.2 #7: lowering `m` by 1. -/
private theorem rubi4512r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4512r7Nondeg.conditions
      IntegrationNum1.rubi4512r7Nondeg.body
      IntegrationNum1.rubi4512r7Nondeg.result IntegrationNum1.rubi4512r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4512r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, -, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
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
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz2
    clear hn1 hn2 hb20
    grind
  · field_simp
    subst hz2
    clear hn1 hn2 hb20
    grind

theorem rubi4512r7Nondeg_holdsF_real : IntegrationNum1.rubi4512r7Nondeg.HoldsF .real :=
  rubi4512r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4512r7Nondeg_holdsF_complex : IntegrationNum1.rubi4512r7Nondeg.HoldsF .complex :=
  rubi4512r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.1.2 #23: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi4512r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4512r23Nondeg.conditions
      IntegrationNum1.rubi4512r23Nondeg.body
      IntegrationNum1.rubi4512r23Nondeg.result IntegrationNum1.rubi4512r23Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4512r23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨he1, he2, -, -, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hb2m.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40]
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
    clear hn1 hn2 hg1 hb20 hb40
    grind
  · field_simp
    subst hz2 hz4
    clear hn1 hn2 hg1 hb20 hb40
    grind

theorem rubi4512r23Nondeg_holdsF_real : IntegrationNum1.rubi4512r23Nondeg.HoldsF .real :=
  rubi4512r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4512r23Nondeg_holdsF_complex : IntegrationNum1.rubi4512r23Nondeg.HoldsF .complex :=
  rubi4512r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.1.2 #26: raising `n` by 1. -/
private theorem rubi4512r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4512r26Nondeg.conditions
      IntegrationNum1.rubi4512r26Nondeg.body
      IntegrationNum1.rubi4512r26Nondeg.result IntegrationNum1.rubi4512r26Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4512r26Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨he1, he2, -, ⟨hn1, hn2⟩, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v))
    hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
    grind
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
    grind

theorem rubi4512r26Nondeg_holdsF_real : IntegrationNum1.rubi4512r26Nondeg.HoldsF .real :=
  rubi4512r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4512r26Nondeg_holdsF_complex : IntegrationNum1.rubi4512r26Nondeg.HoldsF .complex :=
  rubi4512r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.1.2 #36: lowering `n` by 2. -/
private theorem r4512c36Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    AntiderivRecHoldsF I P "x" Lp52Elementary.r4512c36Nondeg.conditions
      Lp52Elementary.r4512c36Nondeg.body
      Lp52Elementary.r4512c36Nondeg.result Lp52Elementary.r4512c36Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp52Elementary.r4512c36Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hz, hl, -, hf⟩ := hcs
  have hn := (ord2.2.1 _ hl).2
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn .csc (e + f * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by tauto
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 := by
    have h : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
        P.powDefined (I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) := by tauto
    exact h.mono fun x h => K.ne_of_closed_neg_one h
  have hb3 := hb2.mono fun x h => cotd _ h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd0 := left_ne_zero_of_mul hb10
  have hu0 := right_ne_zero_of_mul hb10
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1k := hb1.mono fun x h => defined_add_neg_three K h
  have hb : ¬b = 0 := by
    rintro rfl
    have ha : a = 0 := by simpa using hz
    exact pow_ne_zero 2 hR0 (by rw [hR]; simp [ha])
  have hg : ∀ᶠ x in 𝓝 t, (¬f = 0 ∧ ¬2 * n + -3 = 0) ∧ ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0
    ∨
      P.powDefined (f * (2 * n + -3) * I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  have hden : f * (2 * n + -3) * I.root (a + b * I.fn .csc (e + f * t)) 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hf hn) hR0
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => d * I.fn .csc (e + f * v))
    hb1n.self_of_nhds (hcs'.const_mul _))).mul
      ((hRt.const_mul _).fun_inv hden)).neg.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_neg_two _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  generalize I.root (a + b * I.fn .csc (e + f * t)) 2 = R at *
  generalize I.fn .csc (e + f * t) = u at *
  generalize I.fn .cot (e + f * t) = C at *
  clear hRd hRt hcs' hco hden hg hb1 hb2 hb3 hr hr1
  generalize hw : 2 * n + -3 = w at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hz)
  · field_simp
    subst hw
    grind
  · field_simp
    subst hw
    grind

theorem r4512c36Nondeg_holdsF_real : Lp52Elementary.r4512c36Nondeg.HoldsF .real :=
  r4512c36Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_root real_ord2

theorem r4512c36Nondeg_holdsF_complex : Lp52Elementary.r4512c36Nondeg.HoldsF .complex :=
  r4512c36Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_root complex_ord2

/-- 4.5.1.2 #37: raising `n` by 1. -/
private theorem r4512c37Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u)
    (ord3 : ∀ a, I.lt a 0 → ¬a = 0) :
    AntiderivRecHoldsF I P "x" Lp52Elementary.r4512c37Nondeg.conditions
      Lp52Elementary.r4512c37Nondeg.body
      Lp52Elementary.r4512c37Nondeg.result Lp52Elementary.r4512c37Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp52Elementary.r4512c37Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hz, hl, -, hf⟩ := hcs
  have hn := ord3 _ hl
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn .csc (e + f * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by tauto
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 := by
    have h : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
        P.powDefined (I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) := by tauto
    exact h.mono fun x h => K.ne_of_closed_neg_one h
  have hb3 := hb2.mono fun x h => cotd _ h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd0 := left_ne_zero_of_mul hb10
  have hu0 := right_ne_zero_of_mul hb10
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb : ¬b = 0 := by
    rintro rfl
    have ha : a = 0 := by simpa using hz
    exact pow_ne_zero 2 hR0 (by rw [hR]; simp [ha])
  have hg : ∀ᶠ x in 𝓝 t, (¬f = 0 ∧ ¬n = 0) ∧ ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
      P.powDefined (f * n * I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  have hden : f * n * I.root (a + b * I.fn .csc (e + f * t)) 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hf hn) hR0
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine (((hco.mul (K.hasDerivAt_comp' (f := fun v => d * I.fn .csc (e + f * v))
    hb1.self_of_nhds (hcs'.const_mul _))).mul
      ((hRt.const_mul _).fun_inv hden)).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  generalize I.root (a + b * I.fn .csc (e + f * t)) 2 = R at *
  generalize I.fn .csc (e + f * t) = u at *
  generalize I.fn .cot (e + f * t) = C at *
  clear hRd hRt hcs' hco hden hg hb1 hb2 hb3 hr hr1
  generalize hw : 2 * n + 1 = w at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hz)
  · field_simp
    subst hw
    grind
  · field_simp
    subst hw
    grind

theorem r4512c37Nondeg_holdsF_real : Lp52Elementary.r4512c37Nondeg.HoldsF .real :=
  r4512c37Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_root real_ord3

theorem r4512c37Nondeg_holdsF_complex : Lp52Elementary.r4512c37Nondeg.HoldsF .complex :=
  r4512c37Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_root complex_ord3

/-- 4.5.1.2 #49: lowering `m` by 1. -/
private theorem rubi4512r49Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4512r49Nondeg.conditions
      IntegrationNum1.rubi4512r49Nondeg.body
      IntegrationNum1.rubi4512r49Nondeg.result IntegrationNum1.rubi4512r49Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4512r49Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v))
    hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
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

theorem rubi4512r49Nondeg_holdsF_real : IntegrationNum1.rubi4512r49Nondeg.HoldsF .real :=
  rubi4512r49Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4512r49Nondeg_holdsF_complex : IntegrationNum1.rubi4512r49Nondeg.HoldsF .complex :=
  rubi4512r49Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.1.2 #50: raising `m` by 1. -/
private theorem rubi4512r50Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4512r50Nondeg.conditions
      IntegrationNum1.rubi4512r50Nondeg.body
      IntegrationNum1.rubi4512r50Nondeg.result IntegrationNum1.rubi4512r50Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4512r50Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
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
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi4512r50Nondeg_holdsF_real : IntegrationNum1.rubi4512r50Nondeg.HoldsF .real :=
  rubi4512r50Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4512r50Nondeg_holdsF_complex : IntegrationNum1.rubi4512r50Nondeg.HoldsF .complex :=
  rubi4512r50Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

omit [CharZero 𝕜] in
/-- 4.5.1.2 #52: splitting into two integrals. -/
private theorem rubi4512r52Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4512r52Nondeg.conditions
      IntegrationNum1.rubi4512r52Nondeg.body
      IntegrationNum1.rubi4512r52Nondeg.result IntegrationNum1.rubi4512r52Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4512r52Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).neg).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hb20
  grind

theorem rubi4512r52Nondeg_holdsF_real : IntegrationNum1.rubi4512r52Nondeg.HoldsF .real :=
  rubi4512r52Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4512r52Nondeg_holdsF_complex : IntegrationNum1.rubi4512r52Nondeg.HoldsF .complex :=
  rubi4512r52Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.1.2 #53: raising `m` by 1. -/
private theorem rubi4512r53Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4512r53Nondeg.conditions
      IntegrationNum1.rubi4512r53Nondeg.body
      IntegrationNum1.rubi4512r53Nondeg.result IntegrationNum1.rubi4512r53Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4512r53Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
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
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb20
  grind

theorem rubi4512r53Nondeg_holdsF_real : IntegrationNum1.rubi4512r53Nondeg.HoldsF .real :=
  rubi4512r53Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4512r53Nondeg_holdsF_complex : IntegrationNum1.rubi4512r53Nondeg.HoldsF .complex :=
  rubi4512r53Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.1.2 #54: rewriting as another integral. -/
private theorem rubi4512r54Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4512r54Nondeg.conditions
      IntegrationNum1.rubi4512r54Nondeg.body
      IntegrationNum1.rubi4512r54Nondeg.result IntegrationNum1.rubi4512r54Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4512r54Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v))
    hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi4512r54Nondeg_holdsF_real : IntegrationNum1.rubi4512r54Nondeg.HoldsF .real :=
  rubi4512r54Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4512r54Nondeg_holdsF_complex : IntegrationNum1.rubi4512r54Nondeg.HoldsF .complex :=
  rubi4512r54Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.1.2 #55: lowering `m` by 3 and raising `n` by 1. -/
private theorem rubi4512r55Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4512r55Nondeg.conditions
      IntegrationNum1.rubi4512r55Nondeg.body
      IntegrationNum1.rubi4512r55Nondeg.result IntegrationNum1.rubi4512r55Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4512r55Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, -, -, -, -, -, -, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2k := hb2.mono fun x h => defined_add_neg_three K h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2n.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, pow_add_neg_three K _ hb20, K.pow_add_one _ hb40]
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

theorem rubi4512r55Nondeg_holdsF_real : IntegrationNum1.rubi4512r55Nondeg.HoldsF .real :=
  rubi4512r55Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4512r55Nondeg_holdsF_complex : IntegrationNum1.rubi4512r55Nondeg.HoldsF .complex :=
  rubi4512r55Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.1.2 #75: lowering `n` by 3. -/
private theorem r4512c75Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    AntiderivRecHoldsF I P "x" Lp52Elementary.r4512c75Nondeg.conditions
      Lp52Elementary.r4512c75Nondeg.body
      Lp52Elementary.r4512c75Nondeg.result Lp52Elementary.r4512c75Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp52Elementary.r4512c75Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hl, -, hf, hb⟩ := hcs
  have hn := (ord2.2.1 _ hl).2
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn .csc (e + f * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by tauto
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 := by
    have h : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
        P.powDefined (I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) := by tauto
    exact h.mono fun x h => K.ne_of_closed_neg_one h
  have hb3 := hb2.mono fun x h => cotd _ h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd0 := left_ne_zero_of_mul hb10
  have hu0 := right_ne_zero_of_mul hb10
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1k := hb1.mono fun x h => defined_add_neg_three K h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine (((((hasDerivAt_cos trig e f t).const_mul _).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn .csc (e + f * v))
    hb1n.self_of_nhds (hcs'.const_mul _))).mul
      hRt).mul_const _ |>.neg.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_neg_two _ hb10, pow_add_neg_three K _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  have hs0 := cscne _ hb2.self_of_nhds
  have hsq := trig.2.2 (e + f * t)
  simp only [cot, tri.2.2.1] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = R at *
  generalize I.sin (e + f * t) = s at *
  generalize I.cos (e + f * t) = c at *
  obtain rfl : a = R ^ 2 - b * s⁻¹ := by
    rw [hR]
    ring
  clear hR hRd hRt hb1 hb2 hb3 hr hr1 hcs' hco
  generalize hw : 2 * n + -3 = w at *
  field_simp
  subst hw
  have h3 : P.pow d 3 = d ^ 3 := by simpa using K.pow_int d 3
  rw [h3]
  linear_combination V * d ^ 3 * (2 * s * (n + -2) * R ^ 2 + b) * hsq

theorem r4512c75Nondeg_holdsF_real : Lp52Elementary.r4512c75Nondeg.HoldsF .real :=
  r4512c75Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_root real_ord2 real_csc real_trig real_tri real_cot

theorem r4512c75Nondeg_holdsF_complex : Lp52Elementary.r4512c75Nondeg.HoldsF .complex :=
  r4512c75Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_root complex_ord2 complex_csc complex_trig complex_tri complex_cot

/-- 4.5.1.2 #78: raising `n` by 1. -/
private theorem r4512c78Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    AntiderivRecHoldsF I P "x" Lp52Elementary.r4512c78Nondeg.conditions
      Lp52Elementary.r4512c78Nondeg.body
      Lp52Elementary.r4512c78Nondeg.result Lp52Elementary.r4512c78Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp52Elementary.r4512c78Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hl, -, hf, ha⟩ := hcs
  have hn := (ord.2 _ hl).1
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn .csc (e + f * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by tauto
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 := by
    have h : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
        P.powDefined (I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) := by tauto
    exact h.mono fun x h => K.ne_of_closed_neg_one h
  have hb3 := hb2.mono fun x h => cotd _ h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd0 := left_ne_zero_of_mul hb10
  have hu0 := right_ne_zero_of_mul hb10
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine ((((hasDerivAt_cos trig e f t).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn .csc (e + f * v))
    hb1p.self_of_nhds (hcs'.const_mul _))).mul
      hRt).mul_const _ |>.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  have hs0 := cscne _ hb2.self_of_nhds
  have hsc := trig.2.2 (e + f * t)
  simp only [cot, tri.2.2.1] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = R at *
  generalize I.sin (e + f * t) = s at *
  generalize I.cos (e + f * t) = c at *
  have hR2 : b = (R ^ 2 - a) * s := by
    rw [hR]
    field_simp
    ring
  clear hR hRd hRt hb1 hb2 hb3 hr hr1 hcs' hco
  generalize hw : 2 * n + 3 = w at *
  field_simp
  subst hw
  grind

theorem r4512c78Nondeg_holdsF_real : Lp52Elementary.r4512c78Nondeg.HoldsF .real :=
  r4512c78Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_root real_ord real_csc real_trig real_tri real_cot

theorem r4512c78Nondeg_holdsF_complex : Lp52Elementary.r4512c78Nondeg.HoldsF .complex :=
  r4512c78Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd complex_root complex_ord complex_csc complex_trig complex_tri complex_cot

/-- 4.5.1.3 #2: rewriting as another integral. -/
private theorem r4513c2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0) :
    AntiderivRecHoldsF I P "x" Lp41Elementary.r4513c2.conditions Lp41Elementary.r4513c2.body
      Lp41Elementary.r4513c2.result Lp41Elementary.r4513c2.integrals := by
  intro env hcs t hF
  simp [Lp41Elementary.r4513c2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb2.mono fun x h => cscne _ h
  have e1 (a b z : 𝕜) (h : I.sin z ≠ 0) :
      a + b * I.fn .csc z = (b + a * I.sin z) * (I.sin z)⁻¹ := by
    rw [tri.2.2.1]
    field_simp
    ring
  refine ⟨⟨⟨hb1, (hb3.and hs).mono fun x h => K.int_defined _ k
      (left_ne_zero_of_mul (e1 _ _ _ h.2 ▸ K.ne_zero _ _ h.1))⟩, hs.mono fun x h => K.int_defined _
        k h,
    hs.mono fun x h => Or.inl (by rw [K.pow_int]; exact zpow_ne_zero k h)⟩, fun Φ h1 => ?_⟩
  refine h1.congr_deriv ?_
  rw [e1 _ _ _ hs.self_of_nhds]
  simp only [K.pow_int, mul_zpow, inv_zpow]
  ring

theorem r4513c2_holdsF_real : Lp41Elementary.r4513c2.HoldsF .real :=
  r4513c2_holdsF Interp.real PowerExt.real PowerCalc.real real_tri real_csc

theorem r4513c2_holdsF_complex : Lp41Elementary.r4513c2.HoldsF .complex :=
  r4513c2_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tri complex_csc

/-- 4.5.1.3 #3: rewriting as another integral. -/
private theorem rubi4513r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (opn : ∀ c d t,
      (I.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, I.tanDefined (c + d * x)) ∧
        ContinuousAt (fun x => I.tan (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .sec (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .sec (c + d * x)) t) ∧
      (I.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .csc (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .cot (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .cot (c + d * x)) t)) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi4513r3Nondeg.conditions
      IntegrationNum1.rubi4513r3Nondeg.body
      IntegrationNum1.rubi4513r3Nondeg.result IntegrationNum1.rubi4513r3Nondeg.integrals
        IntegrationNum1.rubi4513r3Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4513r3Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, hf⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (e + f * x)) p := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .csc (e + f * x)) m := by tauto
  have e1 : p = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    rw [← hk]
    field_simp
    ring
  have e2 : p + 1 = ((2 * k + 2 : ℤ) : 𝕜) := by rw [e1]; push_cast; ring
  have hc0 := K.ne_zero _ _ hb1.self_of_nhds
  have hs0 := cscne _ hb2.self_of_nhds
  have hu0 : I.fn .csc (e + f * t) ≠ 0 := by rw [tri.2.2.1]; exact inv_ne_zero hs0
  have e3 : (-1 + I.fn .csc (e + f * t)) * (1 + I.fn .csc (e + f * t)) =
      (I.cos (e + f * t) * (I.sin (e + f * t))⁻¹) ^ 2 := by
    rw [← cot]
    linear_combination cscr _ hb2.self_of_nhds
  have h0 : (-1 + I.fn .csc (e + f * t)) * (1 + I.fn .csc (e + f * t)) ≠ 0 := by
    rw [e3]
    exact pow_ne_zero 2 (mul_ne_zero hc0 (inv_ne_zero hs0))
  have hc1 : ContinuousAt (fun x : 𝕜 => -1 + x) (I.fn .csc (e + f * t)) := by fun_prop
  have hc2 : ContinuousAt (fun x : 𝕜 => 1 + x) (I.fn .csc (e + f * t)) := by fun_prop
  rw [hk, e2, e1]
  refine ⟨⟨hb2, ⟨⟨(hc1.eventually_ne (left_ne_zero_of_mul h0)).mono fun x h => K.int_defined _ _ h,
    (hc2.eventually_ne (right_ne_zero_of_mul h0)).mono fun x h => K.int_defined _ _ h⟩,
    K.defined_affine_nhds hb3.self_of_nhds⟩, K.int_defined_nhds hu0 _,
    (continuousAt_id.eventually_ne hu0).mono fun x h => Or.inl (by
      rw [K.pow_int]; exact zpow_ne_zero _ h)⟩, fun Φ h1 => ⟨Or.inl hf, ?_⟩⟩
  refine ((h1.comp t (cscd e f t hb2.self_of_nhds).1).const_mul _).neg.congr_deriv ?_
  simp only [K.pow_int]
  rw [← mul_zpow, e3, cot, tri.2.2.1]
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W
  generalize I.sin (e + f * t) = s at *
  generalize I.cos (e + f * t) = c at *
  simp only [mul_pow, mul_zpow, inv_pow, inv_zpow, zpow_add₀ hs0, zpow_add₀ hc0, zpow_mul, zpow_one]
  norm_cast
  have h3 := zpow_ne_zero k (pow_ne_zero 2 hs0)
  field_simp

theorem rubi4513r3Nondeg_holdsF_real : IntegrationNum1.rubi4513r3Nondeg.HoldsF .real :=
  rubi4513r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd
    real_tri real_csc real_cot real_trig real_opn

theorem rubi4513r3Nondeg_holdsF_complex : IntegrationNum1.rubi4513r3Nondeg.HoldsF .complex :=
  rubi4513r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd complex_tri complex_csc complex_cot complex_trig complex_opn

omit [CharZero 𝕜] in
/-- 4.5.1.3 #5: lowering `m` by 1. -/
private theorem r4513c5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tandf : ∀ z, I.cos z ≠ 0 → I.tanDefined z) :
    AntiderivRecHoldsF I P "x" Lp47Elementary.r4513c5Nondeg.conditions
      Lp47Elementary.r4513c5Nondeg.body
      Lp47Elementary.r4513c5Nondeg.result Lp47Elementary.r4513c5Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp47Elementary.r4513c5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hf, -, -⟩ := hcs
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb4 : ∀ᶠ x in 𝓝 t, I.tanDefined (e + f * x) := hb3.mono fun x h =>
    tandf _ (ne_zero_pow two_ne_zero (K.ne_of_closed_neg_one h))
  have hb5 := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h20 := K.ne_zero _ _ hb2.self_of_nhds
  have hc0 := tri.2.2.2.2 _ hb4.self_of_nhds
  have hs0 := cscne _ hb1.self_of_nhds
  refine ((((tand e f t hb4.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn .csc (e + f * v)) hb2.self_of_nhds
      (((cscd e f t hb1.self_of_nhds).1.const_mul _).const_add _))).mul_const _).add
        (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  have h5 : (I.cos (e + f * t) ^ 2)⁻¹ = 1 + I.tan (e + f * t) ^ 2 := by
    rw [tri.1]
    field_simp
    linear_combination -trig.2.2 (e + f * t)
  have h6 : I.fn .cot (e + f * t) = (I.tan (e + f * t))⁻¹ := by
    rw [cot, tri.1, mul_inv, inv_inv, mul_comm]
  have h7 : I.tan (e + f * t) ≠ 0 := by
    rw [tri.1]
    exact mul_ne_zero hs0 (inv_ne_zero hc0)
  rw [h5, h6, K.pow_add_neg_one _ h20]
  generalize P.pow (a + b * I.fn .csc (e + f * t)) m = W
  field_simp
  ring

theorem r4513c5Nondeg_holdsF_real : Lp47Elementary.r4513c5Nondeg.HoldsF .real :=
  r4513c5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tand real_cotd real_cscr
    real_cscd real_tri real_cot real_csc real_trig real_tandf

theorem r4513c5Nondeg_holdsF_complex : Lp47Elementary.r4513c5Nondeg.HoldsF .complex :=
  r4513c5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tand complex_cotd
    complex_cscr complex_cscd complex_tri complex_cot complex_csc complex_trig complex_tandf

/-- 4.5.1.4 #3: lowering `m` by 2. -/
private theorem rubi4514r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4514r3Nondeg.conditions
      IntegrationNum1.rubi4514r3Nondeg.body
      IntegrationNum1.rubi4514r3Nondeg.result IntegrationNum1.rubi4514r3Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4514r3Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb3.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb3.self_of_nhds
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * I.fn Op1.cot (c + d * v)) hb2m.self_of_nhds
    (hco.const_mul _)).const_mul _).mul (((hcs').const_mul _).const_add _)).mul_const _).neg).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (e * I.fn Op1.cot (c + d * t)) m = V
  have hsc := cscr (c + d * t) hb3.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : e * kn = z2 at *
  generalize hw1 : m + -1 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi4514r3Nondeg_holdsF_real : IntegrationNum1.rubi4514r3Nondeg.HoldsF .real :=
  rubi4514r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4514r3Nondeg_holdsF_complex : IntegrationNum1.rubi4514r3Nondeg.HoldsF .complex :=
  rubi4514r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

omit [CharZero 𝕜] in
/-- 4.5.1.4 #6: splitting into two integrals. -/
private theorem r4514c6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" Lp40Elementary.r4514c6.conditions Lp40Elementary.r4514c6.body
      Lp40Elementary.r4514c6.result Lp40Elementary.r4514c6.integrals := by
  intro env _ t hF
  simp [Lp40Elementary.r4514c6, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb3.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (e * I.fn Op1.cot (c + d * t)) m = V
  have hsc := cscr (c + d * t) hb3.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : e * kn = z2 at *
  field_simp

theorem r4514c6_holdsF_real : Lp40Elementary.r4514c6.HoldsF .real :=
  r4514c6_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem r4514c6_holdsF_complex : Lp40Elementary.r4514c6.HoldsF .complex :=
  r4514c6_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd

omit [CharZero 𝕜] in
/-- 4.5.1.4 #10: rewriting as another integral. -/
private theorem r4514c10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" Lp50Elementary.r4514c10Nondeg.conditions
      Lp50Elementary.r4514c10Nondeg.body
      Lp50Elementary.r4514c10Nondeg.result Lp50Elementary.r4514c10Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp50Elementary.r4514c10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hz, ⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn .cot (c + d * x)) m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .csc (c + d * x)) k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x) := by tauto
  have e1 (x : 𝕜) (h : I.fnDefined .csc (c + d * x)) : (a + b * I.fn .csc (c + d * x)) *
      (-a + b * I.fn .csc (c + d * x)) = (a * I.fn .cot (c + d * x)) ^ 2 := by
    linear_combination b ^ 2 * cscr _ h - (1 + I.fn .cot (c + d * x) ^ 2) * hz
  have h20 := K.ne_zero _ _ hb2.self_of_nhds
  have h10 := K.ne_zero _ _ hb1.self_of_nhds
  have he0 := left_ne_zero_of_mul h10
  have hC0 := right_ne_zero_of_mul h10
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hb0 : b = 0 := by simpa using hz
    exact h20 (by simp [hb0])
  have hb4 : ∀ᶠ x in 𝓝 t, -a + b * I.fn .csc (c + d * x) ≠ 0 :=
    (hb1.and hb3).mono fun x h => right_ne_zero_of_mul (a := a + b * I.fn .csc (c + d * x)) (by
      rw [e1 x h.2]
      exact pow_ne_zero 2 (mul_ne_zero ha0 (right_ne_zero_of_mul (K.ne_zero _ _ h.1))))
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have e3 : -((2 : 𝕜) * k) = ((-(2 * k) : ℤ) : 𝕜) := by push_cast; ring
  rw [e3, e2]
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn .cot (c + d * x)) (m + (2 * k : ℤ)) :=
    hb1.mono fun x h => K.defined_add_int _ h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined (-a + b * I.fn .csc (c + d * x)) k :=
    hb4.mono fun x h => K.int_defined _ _ h
  have hb7 : ∀ᶠ x in 𝓝 t, ¬P.pow (-a + b * I.fn .csc (c + d * x)) k = 0 ∨
      P.powDefined (P.pow (-a + b * I.fn .csc (c + d * x)) k) (-1) :=
    hb4.mono fun x h => Or.inl (by rw [K.pow_int]; exact zpow_ne_zero k h)
  refine ⟨by tauto, fun Φ h1 => ⟨⟨K.int_defined _ _ ha0, K.int_defined _ _ he0⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have h40 := hb4.self_of_nhds
  rw [K.pow_add_int _ _ _ h10, eq_div_of_mul_eq h40 (e1 t hb3.self_of_nhds)]
  simp only [K.pow_int, mul_zpow, div_zpow, zpow_neg, zpow_mul]
  norm_cast
  have h3 := zpow_ne_zero k h40
  have h4 := zpow_ne_zero k (pow_ne_zero 2 he0)
  field_simp
  simp only [mul_zpow]
  ring

theorem r4514c10Nondeg_holdsF_real : Lp50Elementary.r4514c10Nondeg.HoldsF .real :=
  r4514c10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem r4514c10Nondeg_holdsF_complex : Lp50Elementary.r4514c10Nondeg.HoldsF .complex :=
  r4514c10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd

/-- 4.5.1.4 #16: rewriting as another integral. -/
private theorem r4514c16_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" Lp40Elementary.r4514c16.conditions Lp40Elementary.r4514c16.body
      Lp40Elementary.r4514c16.result Lp40Elementary.r4514c16.integrals := by
  intro env hcs t hF
  simp [Lp40Elementary.r4514c16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hn1 := hcs
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hbk := hb2.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.fn Op1.csc (c + d * t)) n = W
  have hsc := cscr (c + d * t) hb2.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz3 : a + b * cn = z3 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  clear hn1 hb30
  grind

theorem r4514c16_holdsF_real : Lp40Elementary.r4514c16.HoldsF .real :=
  r4514c16_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem r4514c16_holdsF_complex : Lp40Elementary.r4514c16.HoldsF .complex :=
  r4514c16_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd complex_cscr
    complex_cscd

omit [CharZero 𝕜] in
/-- 4.5.10 #5: lowering `m` by 1. -/
private theorem rubi4510r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4510r5Nondeg.conditions
      IntegrationNum1.rubi4510r5Nondeg.body
      IntegrationNum1.rubi4510r5Nondeg.result IntegrationNum1.rubi4510r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4510r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨-, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hbk := hb2.mono fun x h => cotd _ h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).mul hco).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10]
  generalize P.pow (c + d * t) m = U
  have hsc := cscr (e + f * t) hb2.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz1 : c + d * t = z1 at *
  field_simp
  subst hz1
  clear hn1 hb10
  grind

theorem rubi4510r5Nondeg_holdsF_real : IntegrationNum1.rubi4510r5Nondeg.HoldsF .real :=
  rubi4510r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4510r5Nondeg_holdsF_complex : IntegrationNum1.rubi4510r5Nondeg.HoldsF .complex :=
  rubi4510r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.10 #6: lowering `n` by 2. -/
private theorem rubi4510r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4510r6Nondeg.conditions
      IntegrationNum1.rubi4510r6Nondeg.body
      IntegrationNum1.rubi4510r6Nondeg.result IntegrationNum1.rubi4510r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4510r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨-, hn1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).mul hco).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v)) hb2n.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg).add ((((K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.csc (e + f * v)) hb2n.self_of_nhds ((hcs').const_mul _)).const_mul
    _).mul_const _).neg)).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20]
  generalize P.pow (b * I.fn Op1.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hg1 hg2 hb20
  grind

theorem rubi4510r6Nondeg_holdsF_real : IntegrationNum1.rubi4510r6Nondeg.HoldsF .real :=
  rubi4510r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4510r6Nondeg_holdsF_complex : IntegrationNum1.rubi4510r6Nondeg.HoldsF .complex :=
  rubi4510r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.10 #7: splitting into two integrals. -/
private theorem rubi4510r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4510r7Nondeg.conditions
      IntegrationNum1.rubi4510r7Nondeg.body
      IntegrationNum1.rubi4510r7Nondeg.result IntegrationNum1.rubi4510r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4510r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨-, hn1, -, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hbk := hb2.mono fun x h => cotd _ h
  have hb3n := hb3.mono fun x h => K.defined_add_neg_two h
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  refine (((((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul hco).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v)) hb3n.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg).add (((((K.hasDerivAt_comp' (f := fun v => c + d * v)
    hb1m.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v)) hb3n.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg)).add (h1.const_mul _)).add
    (h2.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb30, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (b * I.fn Op1.csc (e + f * t)) n = W
  generalize P.pow (c + d * t) m = U
  have hsc := cscr (e + f * t) hb2.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : b * cn = z3 at *
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3
  clear hn1 hn2 hn3 hg1 hg2 hb10 hb30
  grind

theorem rubi4510r7Nondeg_holdsF_real : IntegrationNum1.rubi4510r7Nondeg.HoldsF .real :=
  rubi4510r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_cotd real_cscr real_cscd

theorem rubi4510r7Nondeg_holdsF_complex : IntegrationNum1.rubi4510r7Nondeg.HoldsF .complex :=
  rubi4510r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_cotd
    complex_cscr complex_cscd

/-- 4.5.10 #8: raising `n` by 2. -/
private theorem rubi4510r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4510r8Nondeg.conditions
      IntegrationNum1.rubi4510r8Nondeg.body
      IntegrationNum1.rubi4510r8Nondeg.result IntegrationNum1.rubi4510r8Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4510r8Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨-, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬n = 0 := by grind
  have hg4 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hcs' := hasDerivAt_csc trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v)) hb2.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul_const _).add
    ((((((hasDerivAt_id' t).const_mul _).const_add _).mul hc).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v)) hb2p.self_of_nhds
    ((hcs').const_mul _))).mul_const _)).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_two _ hb20]
  generalize P.pow (b * I.fn Op1.csc (e + f * t)) n = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  field_simp
  clear hn1 hn2 hg1 hg2 hg3 hg4 hb20 hb2c tri hs0
  grind

theorem rubi4510r8Nondeg_holdsF_real : IntegrationNum1.rubi4510r8Nondeg.HoldsF .real :=
  rubi4510r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri

theorem rubi4510r8Nondeg_holdsF_complex : IntegrationNum1.rubi4510r8Nondeg.HoldsF .complex :=
  rubi4510r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri

/-- 4.5.10 #9: splitting into two integrals. -/
private theorem rubi4510r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4510r9Nondeg.conditions
      IntegrationNum1.rubi4510r9Nondeg.body
      IntegrationNum1.rubi4510r9Nondeg.result IntegrationNum1.rubi4510r9Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4510r9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨-, -, hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb3q := hb3.mono fun x h => K.defined_add_two h
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb3p := hb3.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬n = 0 := by grind
  have hg4 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.2.2.1, h])
  have hb3c := left_ne_zero_of_mul hb30
  have hcs' := hasDerivAt_csc trig tri.2.2.1 e f t hs0
  refine (((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1m.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v)) hb3.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((((K.hasDerivAt_comp' (f := fun v => c + d * v)
    hb1.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).mul hc).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v)) hb3p.self_of_nhds
    ((hcs').const_mul _))).mul_const _)).add (h1.const_mul _)).add
    ((h2.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb30, K.pow_add_two _ hb30, K.pow_add_neg_two _
    hb10]
  generalize P.pow (b * I.fn Op1.csc (e + f * t)) n = W
  generalize P.pow (c + d * t) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : c + d * t = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hn2 hg1 hg2 hg3 hg4 hb10 hb30 hb3c tri hs0
  grind

theorem rubi4510r9Nondeg_holdsF_real : IntegrationNum1.rubi4510r9Nondeg.HoldsF .real :=
  rubi4510r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri

theorem rubi4510r9Nondeg_holdsF_complex : IntegrationNum1.rubi4510r9Nondeg.HoldsF .complex :=
  rubi4510r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri

omit [CharZero 𝕜] in
/-- 4.5.11 #1: rewriting as another integral. -/
private theorem r4511c1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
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
    (secdf : ∀ z, I.fnDefined .sec z → I.tanDefined z) :
    AntiderivSubstHoldsF I P "x" Lp43Elementary.r4511c1.conditions Lp43Elementary.r4511c1.body
      Lp43Elementary.r4511c1.result Lp43Elementary.r4511c1.integrals Lp43Elementary.r4511c1.substs := by
  intro env hcs t hF
  simp [Lp43Elementary.r4511c1, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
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
  have ho := (opn c d (P.pow t n)).1 (secdf _ hd)
  refine ⟨⟨hb1, ⟨hn, e1 ▸ K.int_defined_nhds hN _⟩, ho.2.2.1,
    (continuousAt_const.add (continuousAt_const.mul ho.2.2.2)).eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)⟩, fun Φ h1 => ⟨hn, ?_⟩⟩
  refine ((h1.comp t (K.hasDerivAt_var hb1.self_of_nhds)).const_mul _).congr_deriv ?_
  rw [e1, K.pow_int, zpow_sub_one₀ hN, e2]
  field_simp

theorem r4511c1_holdsF_real : Lp43Elementary.r4511c1.HoldsF .real :=
  r4511c1_holdsF Interp.real PowerExt.real PowerCalc.real real_pinv real_neg real_opn real_secdf

theorem r4511c1_holdsF_complex : Lp43Elementary.r4511c1.HoldsF .complex :=
  r4511c1_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_pinv complex_neg
    complex_opn complex_secdf

omit [CharZero 𝕜] in
/-- 4.5.11 #2: rewriting as another integral. -/
private theorem r4511c2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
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
    AntiderivSubstHoldsF I P "x" Lp43Elementary.r4511c2.conditions Lp43Elementary.r4511c2.body
      Lp43Elementary.r4511c2.result Lp43Elementary.r4511c2.integrals Lp43Elementary.r4511c2.substs := by
  intro env hcs t hF
  simp [Lp43Elementary.r4511c2, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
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
  have ho := (opn c d (P.pow t n)).2 (hd)
  refine ⟨⟨hb1, ⟨hn, e1 ▸ K.int_defined_nhds hN _⟩, ho.1,
    (continuousAt_const.add (continuousAt_const.mul ho.2.1)).eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)⟩, fun Φ h1 => ⟨hn, ?_⟩⟩
  refine ((h1.comp t (K.hasDerivAt_var hb1.self_of_nhds)).const_mul _).congr_deriv ?_
  rw [e1, K.pow_int, zpow_sub_one₀ hN, e2]
  field_simp

theorem r4511c2_holdsF_real : Lp43Elementary.r4511c2.HoldsF .real :=
  r4511c2_holdsF Interp.real PowerExt.real PowerCalc.real real_pinv real_neg real_opn

theorem r4511c2_holdsF_complex : Lp43Elementary.r4511c2.HoldsF .complex :=
  r4511c2_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_pinv complex_neg
    complex_opn

omit [CharZero 𝕜] in
/-- 4.5.11 #17: lowering `p` by 1. -/
private theorem rubi4511r17xNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4511r17xNondeg.conditions
      IntegrationNum1.rubi4511r17xNondeg.body
      IntegrationNum1.rubi4511r17xNondeg.result IntegrationNum1.rubi4511r17xNondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4511r17xNondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, -, ⟨hb, hn⟩, hp⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .sec (a + b * P.pow x k) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sec (a + b * P.pow x k)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k + 1) := hb5.mono fun x h => K.defined_add_one h
  have hb7 := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.cos (a + b * P.pow t k) ≠ 0 := fun h => h40 (by simp [tri.2.1, h])
  have hd := (hasDerivAt_sec trig tri.2.1 a b (P.pow t k) h0).comp t
    (K.hasDerivAt_var hb2.self_of_nhds)
  refine ((((K.hasDerivAt_var hb6.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => I.fn .sec (a + b * P.pow v k)) hb7.self_of_nhds hd)).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ h40, K.pow_add_one _ ht, K.pow_eq (p := m) (-k) ht (by push_cast; ring)]
  generalize P.pow (I.fn .sec (a + b * P.pow t k)) p = W
  have h3 := zpow_ne_zero k ht
  simp only [K.pow_int, tri.1, tri.2.1, tri.2.2.1, cot, zpow_neg] at *
  generalize t ^ k = T at *
  generalize hz : a + b * T = z at *
  field_simp
  ring

theorem rubi4511r17xNondeg_holdsF_real : IntegrationNum1.rubi4511r17xNondeg.HoldsF .real :=
  rubi4511r17xNondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_csc
    real_cot

theorem rubi4511r17xNondeg_holdsF_complex : IntegrationNum1.rubi4511r17xNondeg.HoldsF .complex :=
  rubi4511r17xNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig
    complex_tri complex_csc complex_cot

omit [CharZero 𝕜] in
/-- 4.5.11 #18: lowering `p` by 1. -/
private theorem rubi4511r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4511r18Nondeg.conditions
      IntegrationNum1.rubi4511r18Nondeg.body
      IntegrationNum1.rubi4511r18Nondeg.result IntegrationNum1.rubi4511r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4511r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, -, ⟨hb, hn⟩, hp⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (a + b * P.pow x k) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csc (a + b * P.pow x k)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k + 1) := hb5.mono fun x h => K.defined_add_one h
  have hb7 := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.sin (a + b * P.pow t k) ≠ 0 := fun h => h40 (by simp [tri.2.2.1, h])
  have hd := (hasDerivAt_csc trig tri.2.2.1 a b (P.pow t k) h0).comp t
    (K.hasDerivAt_var hb2.self_of_nhds)
  refine ((((K.hasDerivAt_var hb6.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => I.fn .csc (a + b * P.pow v k)) hb7.self_of_nhds hd)).mul_const _).neg.add
      (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ h40, K.pow_add_one _ ht, K.pow_eq (p := m) (-k) ht (by push_cast; ring)]
  generalize P.pow (I.fn .csc (a + b * P.pow t k)) p = W
  have h3 := zpow_ne_zero k ht
  simp only [K.pow_int, tri.1, tri.2.1, tri.2.2.1, cot, zpow_neg] at *
  generalize t ^ k = T at *
  generalize hz : a + b * T = z at *
  field_simp
  ring

theorem rubi4511r18Nondeg_holdsF_real : IntegrationNum1.rubi4511r18Nondeg.HoldsF .real :=
  rubi4511r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_csc
    real_cot

theorem rubi4511r18Nondeg_holdsF_complex : IntegrationNum1.rubi4511r18Nondeg.HoldsF .complex :=
  rubi4511r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig
    complex_tri complex_csc complex_cot

/-- 4.5.1.2 #84 fails: at `a = 1`, `b = f = m = 0`, `d = e = -1`, `n = 1/2` the integrand is a
  constant, but the
integral contains the square root of the negative number `sin (-1)`. -/
theorem r4512c84_counterexample_holdsF_real :
    ¬Lp47Elementary.r4512c84.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "d" ∨ s = "e" then -1 else
    if s = "n" then 2⁻¹ else 0
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hcs : ∀ c ∈ Lp47Elementary.r4512c84.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp47Elementary.r4512c84, CondF, DefinedF, evalF, PowerExt.real, Interp.real, env]
    exact ⟨⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq _ _).2
      (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Lp47Elementary.r4512c84.body := by
    simp [Lp47Elementary.r4512c84, DefinedF, evalF, PowerExt.real, Interp.real, env,
      Function.update]
    have hc : Fn.csc (-1) < 0 := by
      simp only [Fn.csc, Real.sin_neg]
      rw [div_neg, neg_lt_zero]
      positivity
    exact ⟨⟨hs1.ne', Or.inl hc⟩, hs1.ne'⟩
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp47Elementary.r4512c84, DefinedF, evalF, PowerExt.real, Interp.real, env, Function.update]
    at hI
  rcases hI with ⟨-, h | ⟨-, k, hk⟩, -⟩
  · linarith
  · exact half_real k hk

/-- 4.5.1.2 #84 over `ℂ` fails: at `a = 1`, `b = f = m = 0`, `d = e = -1`, `n = 1/2` the integrand
  is a constant, but the
integral contains the square root of the negative number `sin (-1)`. -/
theorem r4512c84_counterexample_holdsF_complex :
    ¬Lp47Elementary.r4512c84.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "d" ∨ s = "e" then -1 else
    if s = "n" then 2⁻¹ else 0
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hcs : ∀ c ∈ Lp47Elementary.r4512c84.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp47Elementary.r4512c84, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env]
    exact ⟨⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq _ _).2
      (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp47Elementary.r4512c84.body := by
    simp [Lp47Elementary.r4512c84, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      Function.update]
    have h1 : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    have hc : -FnC.csc (-1) = (((Real.sin 1)⁻¹ : ℝ) : ℂ) := by
      simp only [FnC.csc, Complex.sin_neg, h1]
      push_cast
      rw [div_neg, neg_neg, one_div]
    have h2 : Complex.sin 1 ≠ 0 := by rw [h1]; exact_mod_cast hs1.ne'
    refine ⟨⟨h2, Or.inl ?_⟩, h2⟩
    rw [hc]
    exact Complex.ofReal_mem_slitPlane.2 (inv_pos.2 hs1)
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp47Elementary.r4512c84, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
    Function.update] at hI
  rcases hI with ⟨-, h | ⟨-, k, hk⟩, -⟩
  · have h1 : -Complex.sin 1 = ((-Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.ofReal_mem_slitPlane] at h
    linarith
  · exact half_complex k hk

end OSR.Rubi.Section4_5_1
