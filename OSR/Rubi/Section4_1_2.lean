module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp39Elementary
public import OSR.Handoff.Lp41Elementary
public import OSR.Handoff.Lp42Elementary
public import OSR.Handoff.Lp43Elementary
public import OSR.Handoff.Lp47Elementary
public import OSR.Handoff.Lp47ElementaryRepairs
public import OSR.Handoff.Lp52Elementary
public import OSR.Handoff.Lp52ElementaryRepairs
public import OSR.Handoff.ReauthProposals
public import OSR.IntegrationNum1.Sine
public import OSR.IntegrationRec173
public import OSR.IntegrationRec174
public import OSR.IntegrationRec175
public import OSR.IntegrationRec177
public import OSR.IntegrationRec178
public import OSR.IntegrationRec190
public import OSR.IntegrationRec191
public import OSR.IntegrationRec193
public import OSR.IntegrationRec194

@[expose] public section

/-! # RUBI §4.1.2: products of powers of `a + b sin` and `c + d sin`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. Rubi
  4.16.1 numbers. -/

namespace OSR.Rubi.Section4_1_2

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] IntegrationRec173.rubi4121r15
  IntegrationRec173.rubi4121r50
  IntegrationRec173.rubi4122r47
  IntegrationRec173.rubi4122r83
  IntegrationRec174.rubi4121r27
  IntegrationRec174.rubi4122r28
  IntegrationRec174.rubi4122r35
  IntegrationRec174.rubi4122r38
  IntegrationRec174.rubi4122r46
  IntegrationRec174.rubi4122r48
  IntegrationRec174.rubi4122r6
  IntegrationRec175.rubi4121r16
  IntegrationRec175.rubi4121r17
  IntegrationRec175.rubi4121r23
  IntegrationRec175.rubi4121r25
  IntegrationRec175.rubi4121r56
  IntegrationRec175.rubi4121r57
  IntegrationRec175.rubi4121r89
  IntegrationRec175.rubi4121r9
  IntegrationRec175.rubi4121r90
  IntegrationRec175.rubi4122r25
  IntegrationRec175.rubi4122r33
  IntegrationRec175.rubi4122r34
  IntegrationRec175.rubi4122r39
  IntegrationRec175.rubi4122r78
  IntegrationRec177.rubi4122r16
  IntegrationRec178.rubi4122r23
  IntegrationRec190.rubi4121r28
  IntegrationRec190.rubi4121r58
  IntegrationRec190.rubi4122r26
  IntegrationRec190.rubi4122r45
  IntegrationRec191.rubi4121r18
  IntegrationRec191.rubi4121r26
  IntegrationRec193.rubi4121r29
  IntegrationRec193.rubi4121r30
  IntegrationRec193.rubi4121r59
  IntegrationRec194.rubi4122r1
  Lp42Elementary.r4122c69
  Lp42Elementary.r4122c70
  Lp42Elementary.r4122c79
  Lp42Elementary.r4122c80
  Lp43Elementary.r4122c68
  Lp47Elementary.r4123c29
  Lp52Elementary.r4121c45
  Lp52Elementary.r4121c46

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

private theorem real_split (a b z : ℝ) (h : a + b * Interp.real.sin z ≠ 0)
    (hab : Interp.real.lt 0 (a ^ 2 + -b ^ 2) ∨ a = 0) :
    ¬a ^ 2 + -(b ^ 2 * Interp.real.sin z ^ 2) = 0 := by
  rcases hab with hab | rfl
  · have h1 : 0 < a ^ 2 + -b ^ 2 := hab
    have h2 : Interp.real.sin z ^ 2 ≤ 1 := Real.sin_sq_le_one z
    nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 h2)]
  · intro h1
    exact h (by simpa using h1)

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

private theorem defined_add_neg_three {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {u p : 𝕜} (h : P.powDefined u p) : P.powDefined u (p + -3) := by
  simpa using K.defined_add_int (-3) h

private theorem pow_add_neg_three {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {u : 𝕜} (p : 𝕜) (hu : u ≠ 0) : P.pow u (p + -3) = P.pow u p * (u ^ 3)⁻¹ := by
  have := K.pow_add_int u p (-3) hu
  simp only [Int.cast_neg, Int.cast_ofNat, zpow_neg] at this
  exact_mod_cast this

variable [CharZero 𝕜]

/-- 4.1.2.1 #9: closed form. -/
private theorem rubi4121r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi4121r9Nondeg.conditions
      IntegrationNum1.rubi4121r9Nondeg.body
      IntegrationNum1.rubi4121r9Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r9Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, he2, he3, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he2)
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hb10 hb20
    grind

theorem rubi4121r9Nondeg_holdsF_real : IntegrationNum1.rubi4121r9Nondeg.HoldsF .real :=
  rubi4121r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r9Nondeg_holdsF_complex : IntegrationNum1.rubi4121r9Nondeg.HoldsF .complex :=
  rubi4121r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

omit [CharZero 𝕜] in
/-- 4.1.2.1 #15: splitting into two integrals. -/
private theorem rubi4121r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r15Nondeg.conditions
      IntegrationNum1.rubi4121r15Nondeg.body
      IntegrationNum1.rubi4121r15Nondeg.result IntegrationNum1.rubi4121r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  have hb1 := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hb10
  grind

theorem rubi4121r15Nondeg_holdsF_real : IntegrationNum1.rubi4121r15Nondeg.HoldsF .real :=
  rubi4121r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r15Nondeg_holdsF_complex : IntegrationNum1.rubi4121r15Nondeg.HoldsF .complex :=
  rubi4121r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.1 #16: closed form. -/
private theorem rubi4121r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi4121r16Nondeg.conditions
      IntegrationNum1.rubi4121r16Nondeg.body
      IntegrationNum1.rubi4121r16Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r16Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, he2, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hb10
    grind
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hb10
    grind

theorem rubi4121r16Nondeg_holdsF_real : IntegrationNum1.rubi4121r16Nondeg.HoldsF .real :=
  rubi4121r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r16Nondeg_holdsF_complex : IntegrationNum1.rubi4121r16Nondeg.HoldsF .complex :=
  rubi4121r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.1 #17: raising `m` by 1. -/
private theorem rubi4121r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r17Nondeg.conditions
      IntegrationNum1.rubi4121r17Nondeg.body
      IntegrationNum1.rubi4121r17Nondeg.result IntegrationNum1.rubi4121r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : 2 * m + 1 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hn4 hg1 hb10
    grind
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hn4 hg1 hb10
    grind

theorem rubi4121r17Nondeg_holdsF_real : IntegrationNum1.rubi4121r17Nondeg.HoldsF .real :=
  rubi4121r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r17Nondeg_holdsF_complex : IntegrationNum1.rubi4121r17Nondeg.HoldsF .complex :=
  rubi4121r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.1 #18: rewriting as another integral. -/
private theorem rubi4121r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r18Nondeg.conditions
      IntegrationNum1.rubi4121r18Nondeg.body
      IntegrationNum1.rubi4121r18Nondeg.result IntegrationNum1.rubi4121r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, -, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind

theorem rubi4121r18Nondeg_holdsF_real : IntegrationNum1.rubi4121r18Nondeg.HoldsF .real :=
  rubi4121r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r18Nondeg_holdsF_complex : IntegrationNum1.rubi4121r18Nondeg.HoldsF .complex :=
  rubi4121r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

omit [CharZero 𝕜] in
/-- 4.1.2.1 #23: splitting into two integrals. -/
private theorem rubi4121r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r23Nondeg.conditions
      IntegrationNum1.rubi4121r23Nondeg.body
      IntegrationNum1.rubi4121r23Nondeg.result IntegrationNum1.rubi4121r23Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  clear hn1 hn2 hn3 hb10
  grind

theorem rubi4121r23Nondeg_holdsF_real : IntegrationNum1.rubi4121r23Nondeg.HoldsF .real :=
  rubi4121r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r23Nondeg_holdsF_complex : IntegrationNum1.rubi4121r23Nondeg.HoldsF .complex :=
  rubi4121r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.1 #25: raising `m` by 1. -/
private theorem rubi4121r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r25Nondeg.conditions
      IntegrationNum1.rubi4121r25Nondeg.body
      IntegrationNum1.rubi4121r25Nondeg.result IntegrationNum1.rubi4121r25Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r25Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, -, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind

theorem rubi4121r25Nondeg_holdsF_real : IntegrationNum1.rubi4121r25Nondeg.HoldsF .real :=
  rubi4121r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r25Nondeg_holdsF_complex : IntegrationNum1.rubi4121r25Nondeg.HoldsF .complex :=
  rubi4121r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.1 #26: rewriting as another integral. -/
private theorem rubi4121r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r26Nondeg.conditions
      IntegrationNum1.rubi4121r26Nondeg.body
      IntegrationNum1.rubi4121r26Nondeg.result IntegrationNum1.rubi4121r26Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r26Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, -, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((hc.mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v)) hb1p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : m + 2 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hb10
    grind
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hb10
    grind

theorem rubi4121r26Nondeg_holdsF_real : IntegrationNum1.rubi4121r26Nondeg.HoldsF .real :=
  rubi4121r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r26Nondeg_holdsF_complex : IntegrationNum1.rubi4121r26Nondeg.HoldsF .complex :=
  rubi4121r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.1 #27: raising `m` by 1. -/
private theorem rubi4121r27Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r27Nondeg.conditions
      IntegrationNum1.rubi4121r27Nondeg.body
      IntegrationNum1.rubi4121r27Nondeg.result IntegrationNum1.rubi4121r27Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r27Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul ((hs.const_mul _).const_add _)).mul_const
    _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : 2 * m + 1 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hn4 hg1 hb10
    grind
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hn4 hg1 hb10
    grind

theorem rubi4121r27Nondeg_holdsF_real : IntegrationNum1.rubi4121r27Nondeg.HoldsF .real :=
  rubi4121r27Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r27Nondeg_holdsF_complex : IntegrationNum1.rubi4121r27Nondeg.HoldsF .complex :=
  rubi4121r27Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.1 #28: rewriting as another integral. -/
private theorem rubi4121r28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r28Nondeg.conditions
      IntegrationNum1.rubi4121r28Nondeg.body
      IntegrationNum1.rubi4121r28Nondeg.result IntegrationNum1.rubi4121r28Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r28Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 2 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hn4 hb10
    grind
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hn4 hb10
    grind

theorem rubi4121r28Nondeg_holdsF_real : IntegrationNum1.rubi4121r28Nondeg.HoldsF .real :=
  rubi4121r28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r28Nondeg_holdsF_complex : IntegrationNum1.rubi4121r28Nondeg.HoldsF .complex :=
  rubi4121r28Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.1 #29: lowering `m` by 2 and raising `n` by 1. -/
private theorem rubi4121r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r29Nondeg.conditions
      IntegrationNum1.rubi4121r29Nondeg.body
      IntegrationNum1.rubi4121r29Nondeg.result IntegrationNum1.rubi4121r29Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r29Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, -, -, -, -, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1n.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  generalize hw4 : b * c + a * d = w4 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hw4 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hw4 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hb10 hb20
    grind

theorem rubi4121r29Nondeg_holdsF_real : IntegrationNum1.rubi4121r29Nondeg.HoldsF .real :=
  rubi4121r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r29Nondeg_holdsF_complex : IntegrationNum1.rubi4121r29Nondeg.HoldsF .complex :=
  rubi4121r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.1 #30: lowering `m` by 2. -/
private theorem rubi4121r30Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r30Nondeg.conditions
      IntegrationNum1.rubi4121r30Nondeg.body
      IntegrationNum1.rubi4121r30Nondeg.result IntegrationNum1.rubi4121r30Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r30Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, -, -, -, -, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1n.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : m + n = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
    grind

theorem rubi4121r30Nondeg_holdsF_real : IntegrationNum1.rubi4121r30Nondeg.HoldsF .real :=
  rubi4121r30Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r30Nondeg_holdsF_complex : IntegrationNum1.rubi4121r30Nondeg.HoldsF .complex :=
  rubi4121r30Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.1 #45: lowering `n` by 2. -/
private theorem r4121c45Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u) :
    AntiderivRecHoldsF I P "x" Lp52Elementary.r4121c45Nondeg.conditions
      Lp52Elementary.r4121c45Nondeg.body
      Lp52Elementary.r4121c45Nondeg.result Lp52Elementary.r4121c45Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp52Elementary.r4121c45Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hz, hcd, hl, -, hf⟩ := hcs
  obtain ⟨hb1, hr, hr0⟩ := hF
  have hl := ord.1 _ hl
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 :=
    hr0.mono fun x h => K.ne_of_closed_neg_one h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb : ¬b = 0 := by
    rintro rfl
    have ha : a = 0 := by simpa using hz
    exact pow_ne_zero 2 hR0 (by rw [hR]; simp [ha])
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_neg_one h
  have hb1q := hb1.mono fun x h => K.defined_add_neg_two h
  have hn1 : ¬2 * n + -1 = 0 := hl.2.2
  have hg : ∀ᶠ x in 𝓝 t, (¬f = 0 ∧ ¬2 * n + -1 = 0) ∧ ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 ∨
      P.powDefined (f * (2 * n + -1) * I.root (a + b * I.sin (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hRt := hRd.comp t ((hs.const_mul b).const_add a)
  have hden : f * (2 * n + -1) * I.root (a + b * I.sin (e + f * t)) 2 ≠ 0 := by
    have h1 := hg.self_of_nhds
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul
      ((hRt.const_mul _).fun_inv hden)).neg.add (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_neg_two _ hb10, K.pow_add_neg_one _ hb10]
  generalize P.pow (c + d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.root (a + b * I.sin (e + f * t)) 2 = R at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear hden hg hRd hRt trig
  generalize hz1 : c + d * sn = z1 at *
  generalize hw1 : 2 * n + -1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hz)
  · field_simp
    subst hz1 hw1
    grind
  · field_simp
    subst hz1 hw1
    grind

theorem r4121c45Nondeg_holdsF_real : Lp52Elementary.r4121c45Nondeg.HoldsF .real :=
  r4121c45Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord real_root

theorem r4121c45Nondeg_holdsF_complex : Lp52Elementary.r4121c45Nondeg.HoldsF .complex :=
  r4121c45Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord
    complex_root

/-- 4.1.2.1 #46: raising `n` by 1. -/
private theorem r4121c46Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u) :
    AntiderivRecHoldsF I P "x" Lp52Elementary.r4121c46Nondeg.conditions
      Lp52Elementary.r4121c46Nondeg.body
      Lp52Elementary.r4121c46Nondeg.result Lp52Elementary.r4121c46Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp52Elementary.r4121c46Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hz, hcd, hl, -, hf⟩ := hcs
  obtain ⟨hb1, hr, hr0⟩ := hF
  have hl := ord.2 _ hl
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 :=
    hr0.mono fun x h => K.ne_of_closed_neg_one h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb : ¬b = 0 := by
    rintro rfl
    have ha : a = 0 := by simpa using hz
    exact pow_ne_zero 2 hR0 (by rw [hR]; simp [ha])
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb1q := hb1.mono fun x h => K.defined_add_neg_two h
  have hn1 : ¬n + 1 = 0 := hl.2.1
  have hg : ∀ᶠ x in 𝓝 t, ((¬f = 0 ∧ ¬n + 1 = 0) ∧ ¬c ^ 2 + -d ^ 2 = 0) ∧
      ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 ∨
      P.powDefined (f * (n + 1) * (c ^ 2 + -d ^ 2) * I.root (a + b * I.sin (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hRt := hRd.comp t ((hs.const_mul b).const_add a)
  have hden : f * (n + 1) * (c ^ 2 + -d ^ 2) * I.root (a + b * I.sin (e + f * t)) 2 ≠ 0 := by
    have h1 := hg.self_of_nhds
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul
      ((hRt.const_mul _).fun_inv hden)).neg.add (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (c + d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.root (a + b * I.sin (e + f * t)) 2 = R at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear hden hg hRd hRt trig
  generalize hz1 : c + d * sn = z1 at *
  generalize hw1 : n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hz)
  · field_simp
    subst hz1 hw1
    grind
  · field_simp
    subst hz1 hw1
    grind

theorem r4121c46Nondeg_holdsF_real : Lp52Elementary.r4121c46Nondeg.HoldsF .real :=
  r4121c46Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord real_root

theorem r4121c46Nondeg_holdsF_complex : Lp52Elementary.r4121c46Nondeg.HoldsF .complex :=
  r4121c46Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord
    complex_root

/-- 4.1.2.1 #50: lowering `n` by 2. -/
private theorem rubi4121r50Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r50Nondeg.conditions
      IntegrationNum1.rubi4121r50Nondeg.body
      IntegrationNum1.rubi4121r50Nondeg.result IntegrationNum1.rubi4121r50Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r50Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, -, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2m.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : m + n = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
    grind

theorem rubi4121r50Nondeg_holdsF_real : IntegrationNum1.rubi4121r50Nondeg.HoldsF .real :=
  rubi4121r50Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r50Nondeg_holdsF_complex : IntegrationNum1.rubi4121r50Nondeg.HoldsF .complex :=
  rubi4121r50Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

omit [CharZero 𝕜] in
/-- 4.1.2.1 #56: splitting into two integrals. -/
private theorem rubi4121r56Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r56Nondeg.conditions
      IntegrationNum1.rubi4121r56Nondeg.body
      IntegrationNum1.rubi4121r56Nondeg.result IntegrationNum1.rubi4121r56Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r56Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add h2).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hb10
  grind

theorem rubi4121r56Nondeg_holdsF_real : IntegrationNum1.rubi4121r56Nondeg.HoldsF .real :=
  rubi4121r56Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r56Nondeg_holdsF_complex : IntegrationNum1.rubi4121r56Nondeg.HoldsF .complex :=
  rubi4121r56Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.1 #57: raising `m` by 1. -/
private theorem rubi4121r57Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r57Nondeg.conditions
      IntegrationNum1.rubi4121r57Nondeg.body
      IntegrationNum1.rubi4121r57Nondeg.result IntegrationNum1.rubi4121r57Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r57Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn1 hn2 hn3 hn4 hn5 hn6 hb10
  grind

theorem rubi4121r57Nondeg_holdsF_real : IntegrationNum1.rubi4121r57Nondeg.HoldsF .real :=
  rubi4121r57Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r57Nondeg_holdsF_complex : IntegrationNum1.rubi4121r57Nondeg.HoldsF .complex :=
  rubi4121r57Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.1 #58: rewriting as another integral. -/
private theorem rubi4121r58Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r58Nondeg.conditions
      IntegrationNum1.rubi4121r58Nondeg.body
      IntegrationNum1.rubi4121r58Nondeg.result IntegrationNum1.rubi4121r58Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r58Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn1 hn2 hn3 hn4 hn5 hb10
  grind

theorem rubi4121r58Nondeg_holdsF_real : IntegrationNum1.rubi4121r58Nondeg.HoldsF .real :=
  rubi4121r58Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r58Nondeg_holdsF_complex : IntegrationNum1.rubi4121r58Nondeg.HoldsF .complex :=
  rubi4121r58Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.1 #59: lowering `m` by 3 and raising `n` by 1. -/
private theorem rubi4121r59Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r59Nondeg.conditions
      IntegrationNum1.rubi4121r59Nondeg.body
      IntegrationNum1.rubi4121r59Nondeg.result IntegrationNum1.rubi4121r59Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r59Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, -, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1k := hb1.mono fun x h => defined_add_neg_three K h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1n.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20, pow_add_neg_three K _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
  grind

theorem rubi4121r59Nondeg_holdsF_real : IntegrationNum1.rubi4121r59Nondeg.HoldsF .real :=
  rubi4121r59Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r59Nondeg_holdsF_complex : IntegrationNum1.rubi4121r59Nondeg.HoldsF .complex :=
  rubi4121r59Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

omit [CharZero 𝕜] in
/-- 4.1.2.1 #89: splitting into two integrals. -/
private theorem rubi4121r89Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r89Nondeg.conditions
      IntegrationNum1.rubi4121r89Nondeg.body
      IntegrationNum1.rubi4121r89Nondeg.result IntegrationNum1.rubi4121r89Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r89Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hb10 hb20
  grind

theorem rubi4121r89Nondeg_holdsF_real : IntegrationNum1.rubi4121r89Nondeg.HoldsF .real :=
  rubi4121r89Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4121r89Nondeg_holdsF_complex : IntegrationNum1.rubi4121r89Nondeg.HoldsF .complex :=
  rubi4121r89Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

omit [CharZero 𝕜] in
/-- 4.1.2.1 #90: splitting into two integrals. -/
private theorem rubi4121r90Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (split : ∀ a b z, a + b * I.sin z ≠ 0 → (I.lt 0 (a ^ 2 + -b ^ 2) ∨ a = 0) →
      ¬a ^ 2 + -(b ^ 2 * I.sin z ^ 2) = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4121r90Nondeg.conditions
      IntegrationNum1.rubi4121r90Nondeg.body
      IntegrationNum1.rubi4121r90Nondeg.result IntegrationNum1.rubi4121r90Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4121r90Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hd, hab⟩ := hcs
  obtain ⟨hb1, hb2⟩ := hF
  have hq : ∀ᶠ x in 𝓝 t, ¬a ^ 2 + -(b ^ 2 * I.sin (e + f * x) ^ 2) = 0 :=
    hb2.mono fun x h => split _ _ _ (K.ne_of_closed_neg_one h) hab
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  have hq0 := hq.self_of_nhds
  have hq1 := hq.mono fun x h => (Or.inl h : _ ∨
    P.powDefined (a ^ 2 + -(b ^ 2 * I.sin (e + f * x) ^ 2)) (-1))
  refine ⟨⟨⟨hb1, hq1⟩, hb1.mono fun x h => K.defined_add_one h, hq1⟩, fun Φ h1 h2 =>
    ⟨Or.inl hd, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.sin (e + f * t)) n = U
  generalize I.sin (e + f * t) = sn at *
  generalize hw : a ^ 2 + -(b ^ 2 * sn ^ 2) = w at *
  generalize hz : a + b * sn = z at *
  field_simp
  rw [← hw, ← hz]
  ring

theorem rubi4121r90Nondeg_holdsF_real : IntegrationNum1.rubi4121r90Nondeg.HoldsF .real :=
  rubi4121r90Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_split

omit [CharZero 𝕜] in
/-- 4.1.2.1 #100: rewriting as another integral. -/
private theorem r4121c100_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (csc : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0) :
    AntiderivRecHoldsF I P "x" Lp41Elementary.r4121c100.conditions Lp41Elementary.r4121c100.body
      Lp41Elementary.r4121c100.result Lp41Elementary.r4121c100.integrals := by
  intro env hcs t hF
  simp [Lp41Elementary.r4121c100, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb2.mono fun x h => csc _ h
  have e1 (z : 𝕜) (h : I.sin z ≠ 0) :
      c + d * I.fn .csc z = (d + c * I.sin z) * (I.sin z)⁻¹ := by
    rw [tri.2.2.1]
    field_simp
    ring
  refine ⟨⟨⟨hb1, (hb3.and hs).mono fun x h => K.int_defined _ k
      (left_ne_zero_of_mul (e1 _ h.2 ▸ K.ne_zero _ _ h.1))⟩, hs.mono fun x h => K.int_defined _ k h,
    hs.mono fun x h => Or.inl (by rw [K.pow_int]; exact zpow_ne_zero k h)⟩, fun Φ h1 => ?_⟩
  refine h1.congr_deriv ?_
  rw [e1 _ hs.self_of_nhds]
  simp only [K.pow_int, mul_zpow, inv_zpow]
  ring

theorem r4121c100_holdsF_real : Lp41Elementary.r4121c100.HoldsF .real :=
  r4121c100_holdsF Interp.real PowerExt.real PowerCalc.real real_tri real_csc

theorem r4121c100_holdsF_complex : Lp41Elementary.r4121c100.HoldsF .complex :=
  r4121c100_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tri complex_csc

omit [CharZero 𝕜] in
/-- 4.1.2.2 #1: substituting `b sin (e + f x)`. -/
private theorem rubi4122r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi4122r1Nondeg.conditions
      IntegrationNum1.rubi4122r1Nondeg.body
      IntegrationNum1.rubi4122r1Nondeg.result IntegrationNum1.rubi4122r1Nondeg.integrals
        IntegrationNum1.rubi4122r1Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r1Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb, hf⟩ := hcs
  obtain ⟨hb1, hb2⟩ := hF
  have e1 : c + d * b⁻¹ * (b * I.sin (e + f * t)) = c + d * I.sin (e + f * t) := by field_simp
  have h0 : P.powDefined (a + 1 * (b * I.sin (e + f * t))) m := by
    simpa using hb1.self_of_nhds
  refine ⟨⟨by simpa using K.defined_affine_nhds h0, Or.inl hb,
      K.defined_affine_nhds (e1 ▸ hb2.self_of_nhds)⟩, fun Φ h1 => ⟨Or.inl ⟨hb, hf⟩, ?_⟩⟩
  rw [e1] at h1
  exact ((h1.comp t ((hasDerivAt_sin trig e f t).const_mul b)).const_mul _).congr_deriv (by
    field_simp)

theorem rubi4122r1Nondeg_holdsF_real : IntegrationNum1.rubi4122r1Nondeg.HoldsF .real :=
  rubi4122r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r1Nondeg_holdsF_complex : IntegrationNum1.rubi4122r1Nondeg.HoldsF .complex :=
  rubi4122r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

omit [CharZero 𝕜] in
/-- 4.1.2.2 #6: splitting into two integrals. -/
private theorem rubi4122r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r6Nondeg.conditions
      IntegrationNum1.rubi4122r6Nondeg.body
      IntegrationNum1.rubi4122r6Nondeg.result IntegrationNum1.rubi4122r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  clear trig
  field_simp
  subst hz1 hz2
  clear hn1 hb10 hb20
  grind

theorem rubi4122r6Nondeg_holdsF_real : IntegrationNum1.rubi4122r6Nondeg.HoldsF .real :=
  rubi4122r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r6Nondeg_holdsF_complex : IntegrationNum1.rubi4122r6Nondeg.HoldsF .complex :=
  rubi4122r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #16: closed form. -/
private theorem rubi4122r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi4122r16Nondeg.conditions
      IntegrationNum1.rubi4122r16Nondeg.body
      IntegrationNum1.rubi4122r16Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r16Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, he2, he3, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hb2.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb3.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (c + d * I.sin (e + f * t)) n = W
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  generalize hz3 : c + d * sn = z3 at *
  clear trig
  generalize hw1 : m + -n = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he2)
  · field_simp
    subst hw1 hz1 hz2 hz3
    clear hn1 hn2 hn3 hn4 hn5 hb10 hb20 hb30
    grind
  · field_simp
    subst hw1 hz1 hz2 hz3
    clear hn1 hn2 hn3 hn4 hn5 hb10 hb20 hb30
    grind

theorem rubi4122r16Nondeg_holdsF_real : IntegrationNum1.rubi4122r16Nondeg.HoldsF .real :=
  rubi4122r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r16Nondeg_holdsF_complex : IntegrationNum1.rubi4122r16Nondeg.HoldsF .complex :=
  rubi4122r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #23: raising `p` by 2 and lowering `m` by 1. -/
private theorem rubi4122r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r23Nondeg.conditions
      IntegrationNum1.rubi4122r23Nondeg.body
      IntegrationNum1.rubi4122r23Nondeg.result IntegrationNum1.rubi4122r23Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, -, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb10, K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : p + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
    grind

theorem rubi4122r23Nondeg_holdsF_real : IntegrationNum1.rubi4122r23Nondeg.HoldsF .real :=
  rubi4122r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r23Nondeg_holdsF_complex : IntegrationNum1.rubi4122r23Nondeg.HoldsF .complex :=
  rubi4122r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #25: raising `m` by 2. -/
private theorem rubi4122r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r25Nondeg.conditions
      IntegrationNum1.rubi4122r25Nondeg.body
      IntegrationNum1.rubi4122r25Nondeg.result IntegrationNum1.rubi4122r25Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r25Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have hb1 := hF
  obtain ⟨he1, -, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b ^ 3 = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : 2 * m + 3 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hg2 hb10
    grind
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hg2 hb10
    grind

theorem rubi4122r25Nondeg_holdsF_real : IntegrationNum1.rubi4122r25Nondeg.HoldsF .real :=
  rubi4122r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r25Nondeg_holdsF_complex : IntegrationNum1.rubi4122r25Nondeg.HoldsF .complex :=
  rubi4122r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #26: raising `m` by 1. -/
private theorem rubi4122r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r26Nondeg.conditions
      IntegrationNum1.rubi4122r26Nondeg.body
      IntegrationNum1.rubi4122r26Nondeg.result IntegrationNum1.rubi4122r26Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r26Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, -, -, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1q.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_two _ hb10, K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : m + 3 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind

theorem rubi4122r26Nondeg_holdsF_real : IntegrationNum1.rubi4122r26Nondeg.HoldsF .real :=
  rubi4122r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r26Nondeg_holdsF_complex : IntegrationNum1.rubi4122r26Nondeg.HoldsF .complex :=
  rubi4122r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #28: rewriting as another integral. -/
private theorem rubi4122r28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r28Nondeg.conditions
      IntegrationNum1.rubi4122r28Nondeg.body
      IntegrationNum1.rubi4122r28Nondeg.result IntegrationNum1.rubi4122r28Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r28Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : m + p + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hb10 hb20
    grind

theorem rubi4122r28Nondeg_holdsF_real : IntegrationNum1.rubi4122r28Nondeg.HoldsF .real :=
  rubi4122r28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r28Nondeg_holdsF_complex : IntegrationNum1.rubi4122r28Nondeg.HoldsF .complex :=
  rubi4122r28Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #33: lowering `p` by 2. -/
private theorem rubi4122r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r33Nondeg.conditions
      IntegrationNum1.rubi4122r33Nondeg.body
      IntegrationNum1.rubi4122r33Nondeg.result IntegrationNum1.rubi4122r33Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r33Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, hn2, hn3, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1m.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul ((hs.const_mul _).const_add _)).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + p = w2 at *
  generalize hw3 : m + p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hg1 hb10 hb20
  grind

theorem rubi4122r33Nondeg_holdsF_real : IntegrationNum1.rubi4122r33Nondeg.HoldsF .real :=
  rubi4122r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r33Nondeg_holdsF_complex : IntegrationNum1.rubi4122r33Nondeg.HoldsF .complex :=
  rubi4122r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #34: raising `p` by 2. -/
private theorem rubi4122r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r34Nondeg.conditions
      IntegrationNum1.rubi4122r34Nondeg.body
      IntegrationNum1.rubi4122r34Nondeg.result IntegrationNum1.rubi4122r34Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r34Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb2p.self_of_nhds ((hs.const_mul _).const_add _))).mul
    ((hs.const_mul _).const_add _)).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20, K.pow_add_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
  grind

theorem rubi4122r34Nondeg_holdsF_real : IntegrationNum1.rubi4122r34Nondeg.HoldsF .real :=
  rubi4122r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r34Nondeg_holdsF_complex : IntegrationNum1.rubi4122r34Nondeg.HoldsF .complex :=
  rubi4122r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

omit [CharZero 𝕜] in
/-- 4.1.2.2 #35: splitting into two integrals. -/
private theorem rubi4122r35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r35Nondeg.conditions
      IntegrationNum1.rubi4122r35Nondeg.body
      IntegrationNum1.rubi4122r35Nondeg.result IntegrationNum1.rubi4122r35Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r35Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hb10 hb20
  grind

theorem rubi4122r35Nondeg_holdsF_real : IntegrationNum1.rubi4122r35Nondeg.HoldsF .real :=
  rubi4122r35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r35Nondeg_holdsF_complex : IntegrationNum1.rubi4122r35Nondeg.HoldsF .complex :=
  rubi4122r35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #38: raising `p` by 2 and lowering `m` by 1. -/
private theorem rubi4122r38Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r38Nondeg.conditions
      IntegrationNum1.rubi4122r38Nondeg.body
      IntegrationNum1.rubi4122r38Nondeg.result IntegrationNum1.rubi4122r38Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r38Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, he2, ⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb2p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20, K.pow_add_two _ hb10, K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind

theorem rubi4122r38Nondeg_holdsF_real : IntegrationNum1.rubi4122r38Nondeg.HoldsF .real :=
  rubi4122r38Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r38Nondeg_holdsF_complex : IntegrationNum1.rubi4122r38Nondeg.HoldsF .complex :=
  rubi4122r38Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #39: raising `p` by 2. -/
private theorem rubi4122r39Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r39Nondeg.conditions
      IntegrationNum1.rubi4122r39Nondeg.body
      IntegrationNum1.rubi4122r39Nondeg.result IntegrationNum1.rubi4122r39Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r39Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, he2, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz1 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
    grind
  · field_simp
    subst hz1 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
    grind

theorem rubi4122r39Nondeg_holdsF_real : IntegrationNum1.rubi4122r39Nondeg.HoldsF .real :=
  rubi4122r39Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r39Nondeg_holdsF_complex : IntegrationNum1.rubi4122r39Nondeg.HoldsF .complex :=
  rubi4122r39Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #45: raising `m` by 1. -/
private theorem rubi4122r45Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r45Nondeg.conditions
      IntegrationNum1.rubi4122r45Nondeg.body
      IntegrationNum1.rubi4122r45Nondeg.result IntegrationNum1.rubi4122r45Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r45Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : 2 * m + p + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind

theorem rubi4122r45Nondeg_holdsF_real : IntegrationNum1.rubi4122r45Nondeg.HoldsF .real :=
  rubi4122r45Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r45Nondeg_holdsF_complex : IntegrationNum1.rubi4122r45Nondeg.HoldsF .complex :=
  rubi4122r45Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #46: rewriting as another integral. -/
private theorem rubi4122r46Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r46Nondeg.conditions
      IntegrationNum1.rubi4122r46Nondeg.body
      IntegrationNum1.rubi4122r46Nondeg.result IntegrationNum1.rubi4122r46Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r46Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb2p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : m + p + 2 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
    grind

theorem rubi4122r46Nondeg_holdsF_real : IntegrationNum1.rubi4122r46Nondeg.HoldsF .real :=
  rubi4122r46Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r46Nondeg_holdsF_complex : IntegrationNum1.rubi4122r46Nondeg.HoldsF .complex :=
  rubi4122r46Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #47: raising `m` by 1. -/
private theorem rubi4122r47Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r47Nondeg.conditions
      IntegrationNum1.rubi4122r47Nondeg.body
      IntegrationNum1.rubi4122r47Nondeg.result IntegrationNum1.rubi4122r47Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r47Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, -, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : d * sn = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz1 hz2
    clear hn1 hg1 hb10 hb20
    grind
  · field_simp
    subst hz1 hz2
    clear hn1 hg1 hb10 hb20
    grind

theorem rubi4122r47Nondeg_holdsF_real : IntegrationNum1.rubi4122r47Nondeg.HoldsF .real :=
  rubi4122r47Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r47Nondeg_holdsF_complex : IntegrationNum1.rubi4122r47Nondeg.HoldsF .complex :=
  rubi4122r47Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #48: splitting into two integrals. -/
private theorem rubi4122r48Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r48Nondeg.conditions
      IntegrationNum1.rubi4122r48Nondeg.body
      IntegrationNum1.rubi4122r48Nondeg.result IntegrationNum1.rubi4122r48Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r48Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hg1 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).neg).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : d * sn = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz1 hz2
    clear hn1 hn2 hn3 hg1 hb10 hb20
    grind
  · field_simp
    subst hz1 hz2
    clear hn1 hn2 hn3 hg1 hb10 hb20
    grind

theorem rubi4122r48Nondeg_holdsF_real : IntegrationNum1.rubi4122r48Nondeg.HoldsF .real :=
  rubi4122r48Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r48Nondeg_holdsF_complex : IntegrationNum1.rubi4122r48Nondeg.HoldsF .complex :=
  rubi4122r48Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #57: rewriting as another integral. -/
private theorem r4122c57_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" Lp39Elementary.r4122c57.conditions Lp39Elementary.r4122c57.body
      Lp39Elementary.r4122c57.result Lp39Elementary.r4122c57.integrals := by
  intro env hcs t hF
  simp [Lp39Elementary.r4122c57, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, -, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : d * sn = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hb10 hb20
  grind

theorem r4122c57_holdsF_real : Lp39Elementary.r4122c57.HoldsF .real :=
  r4122c57_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem r4122c57_holdsF_complex : Lp39Elementary.r4122c57.HoldsF .complex :=
  r4122c57_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #68: splitting into three integrals. -/
private theorem r4122c68Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp43Elementary.r4122c68Nondeg.conditions
      Lp43Elementary.r4122c68Nondeg.body
      Lp43Elementary.r4122c68Nondeg.result Lp43Elementary.r4122c68Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp43Elementary.r4122c68Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, -, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20, K.pow_add_two _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hn2 hg1 hg2 hg3 hb10 hb20 hb30 hl1
  grind

theorem r4122c68Nondeg_holdsF_real : Lp43Elementary.r4122c68Nondeg.HoldsF .real :=
  r4122c68Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4122c68Nondeg_holdsF_complex : Lp43Elementary.r4122c68Nondeg.HoldsF .complex :=
  r4122c68Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.2.2 #69: splitting into two integrals. -/
private theorem r4122c69Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp42Elementary.r4122c69Nondeg.conditions
      Lp42Elementary.r4122c69Nondeg.body
      Lp42Elementary.r4122c69Nondeg.result Lp42Elementary.r4122c69Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp42Elementary.r4122c69Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hn2 hn3 hg1 hb10 hb20 hb30 hl1
  grind

theorem r4122c69Nondeg_holdsF_real : Lp42Elementary.r4122c69Nondeg.HoldsF .real :=
  r4122c69Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4122c69Nondeg_holdsF_complex : Lp42Elementary.r4122c69Nondeg.HoldsF .complex :=
  r4122c69Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.2.2 #70: splitting into two integrals. -/
private theorem r4122c70Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp42Elementary.r4122c70Nondeg.conditions
      Lp42Elementary.r4122c70Nondeg.body
      Lp42Elementary.r4122c70Nondeg.result Lp42Elementary.r4122c70Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp42Elementary.r4122c70Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hn2 hg1 hb10 hb20 hb30 hl1
  grind

theorem r4122c70Nondeg_holdsF_real : Lp42Elementary.r4122c70Nondeg.HoldsF .real :=
  r4122c70Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4122c70Nondeg_holdsF_complex : Lp42Elementary.r4122c70Nondeg.HoldsF .complex :=
  r4122c70Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.2.2 #72: splitting into three integrals. -/
private theorem r4122c72_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp43Elementary.r4122c72.conditions Lp43Elementary.r4122c72.body
      Lp43Elementary.r4122c72.result Lp43Elementary.r4122c72.integrals := by
  intro env hcs t hF
  simp [Lp43Elementary.r4122c72, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, hl2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬g ^ 2 = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb20, K.pow_add_neg_one _ hb20, K.pow_add_two _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hg1 hg2 hb10 hb20 hb30 hl1 hl2
  grind

theorem r4122c72_holdsF_real : Lp43Elementary.r4122c72.HoldsF .real :=
  r4122c72_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4122c72_holdsF_complex : Lp43Elementary.r4122c72.HoldsF .complex :=
  r4122c72_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.2.2 #73: splitting into two integrals. -/
private theorem r4122c73_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp42Elementary.r4122c73.conditions Lp42Elementary.r4122c73.body
      Lp42Elementary.r4122c73.result Lp42Elementary.r4122c73.integrals := by
  intro env hcs t hF
  simp [Lp42Elementary.r4122c73, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬g ^ 2 = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).neg).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_two _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hg1 hg2 hb10 hb20 hb30 hl1
  grind

theorem r4122c73_holdsF_real : Lp42Elementary.r4122c73.HoldsF .real :=
  r4122c73_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4122c73_holdsF_complex : Lp42Elementary.r4122c73.HoldsF .complex :=
  r4122c73_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.2.2 #74: splitting into two integrals. -/
private theorem r4122c74_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp42Elementary.r4122c74.conditions Lp42Elementary.r4122c74.body
      Lp42Elementary.r4122c74.result Lp42Elementary.r4122c74.integrals := by
  intro env hcs t hF
  simp [Lp42Elementary.r4122c74, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬g ^ 2 = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_two _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hg1 hg2 hb10 hb20 hb30 hl1
  grind

theorem r4122c74_holdsF_real : Lp42Elementary.r4122c74.HoldsF .real :=
  r4122c74_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4122c74_holdsF_complex : Lp42Elementary.r4122c74.HoldsF .complex :=
  r4122c74_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

omit [CharZero 𝕜] in
/-- 4.1.2.2 #78: splitting into two integrals. -/
private theorem rubi4122r78Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r78Nondeg.conditions
      IntegrationNum1.rubi4122r78Nondeg.body
      IntegrationNum1.rubi4122r78Nondeg.result IntegrationNum1.rubi4122r78Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r78Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add h2).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hb10 hb20
  grind

theorem rubi4122r78Nondeg_holdsF_real : IntegrationNum1.rubi4122r78Nondeg.HoldsF .real :=
  rubi4122r78Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r78Nondeg_holdsF_complex : IntegrationNum1.rubi4122r78Nondeg.HoldsF .complex :=
  rubi4122r78Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

omit [CharZero 𝕜] in
/-- 4.1.2.2 #79: splitting into two integrals. -/
private theorem r4122c79Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" Lp42Elementary.r4122c79Nondeg.conditions
      Lp42Elementary.r4122c79Nondeg.body
      Lp42Elementary.r4122c79Nondeg.result Lp42Elementary.r4122c79Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp42Elementary.r4122c79Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, -, -, -, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hn2 hb10 hb20 hb30
  grind

theorem r4122c79Nondeg_holdsF_real : Lp42Elementary.r4122c79Nondeg.HoldsF .real :=
  r4122c79Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem r4122c79Nondeg_holdsF_complex : Lp42Elementary.r4122c79Nondeg.HoldsF .complex :=
  r4122c79Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #80: splitting into two integrals. -/
private theorem r4122c80Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" Lp42Elementary.r4122c80Nondeg.conditions
      Lp42Elementary.r4122c80Nondeg.body
      Lp42Elementary.r4122c80Nondeg.result Lp42Elementary.r4122c80Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp42Elementary.r4122c80Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, -, -, -, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hn2 hg1 hb10 hb20 hb30
  grind

theorem r4122c80Nondeg_holdsF_real : Lp42Elementary.r4122c80Nondeg.HoldsF .real :=
  r4122c80Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem r4122c80Nondeg_holdsF_complex : Lp42Elementary.r4122c80Nondeg.HoldsF .complex :=
  r4122c80Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #83: raising `m` by 1. -/
private theorem rubi4122r83Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4122r83Nondeg.conditions
      IntegrationNum1.rubi4122r83Nondeg.body
      IntegrationNum1.rubi4122r83Nondeg.result IntegrationNum1.rubi4122r83Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4122r83Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, -, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz1 hz2
    clear hn1 hg1 hb10 hb20
    grind
  · field_simp
    subst hz1 hz2
    clear hn1 hg1 hb10 hb20
    grind

theorem rubi4122r83Nondeg_holdsF_real : IntegrationNum1.rubi4122r83Nondeg.HoldsF .real :=
  rubi4122r83Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4122r83Nondeg_holdsF_complex : IntegrationNum1.rubi4122r83Nondeg.HoldsF .complex :=
  rubi4122r83Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.2.2 #92: rewriting as another integral. -/
private theorem r4122c92_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" Lp39Elementary.r4122c92.conditions Lp39Elementary.r4122c92.body
      Lp39Elementary.r4122c92.result Lp39Elementary.r4122c92.integrals := by
  intro env hcs t hF
  simp [Lp39Elementary.r4122c92, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, -, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hb10 hb20
  grind

theorem r4122c92_holdsF_real : Lp39Elementary.r4122c92.HoldsF .real :=
  r4122c92_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem r4122c92_holdsF_complex : Lp39Elementary.r4122c92.HoldsF .complex :=
  r4122c92_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

omit [CharZero 𝕜] in
/-- 4.1.2.3 #29: rewriting as another integral. -/
private theorem r4123c29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (csc : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0) :
    AntiderivRecHoldsF I P "x" Lp47Elementary.r4123c29Nondeg.conditions
      Lp47Elementary.r4123c29Nondeg.body
      Lp47Elementary.r4123c29Nondeg.result Lp47Elementary.r4123c29Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp47Elementary.r4123c29Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨k, hk⟩, hg1, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb4⟩, hb2, hb3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb2.mono fun x h => csc _ h
  have e1 (z : 𝕜) (h : I.sin z ≠ 0) :
      c + d * I.fn .csc z = (d + c * I.sin z) * (I.sin z)⁻¹ := by
    rw [tri.2.2.1]
    field_simp
    ring
  have hb1k := hb1.mono fun x h => K.defined_add_int (-k) h
  push_cast at hb1k
  refine ⟨⟨⟨hb1k, hb4⟩, (hb3.and hs).mono fun x h => K.int_defined _ k
    (left_ne_zero_of_mul (e1 _ h.2 ▸ K.ne_zero _ _ h.1))⟩, fun Φ h1 => ⟨hg1, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hs0 := hs.self_of_nhds
  have hb0 := K.ne_zero _ _ hb1.self_of_nhds
  have hg0 := left_ne_zero_of_mul hb0
  have h2 := K.pow_add_int _ p (-k) hb0
  push_cast at h2
  rw [e1 _ hs0, h2]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_neg]
  have h3 := zpow_ne_zero k hg0
  have h4 := zpow_ne_zero k hs0
  field_simp

theorem r4123c29Nondeg_holdsF_real : Lp47Elementary.r4123c29Nondeg.HoldsF .real :=
  r4123c29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_tri real_csc

theorem r4123c29Nondeg_holdsF_complex : Lp47Elementary.r4123c29Nondeg.HoldsF .complex :=
  r4123c29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_tri complex_csc

/-- #90 fails over `ℂ`: at `a = 2`, `b = d = f = 1`, `n = 0` and `sin (e + f x) = 2` the integrand
  is `1/4`,
but the integrals divide by `a ^ 2 - b ^ 2 sin ^ 2 = 0`. -/
theorem rubi4121r90Nondeg_counterexample_holdsF_complex :
    ¬IntegrationNum1.rubi4121r90Nondeg.HoldsF .complex := by
  intro h
  obtain ⟨z, hz⟩ := Complex.sin_surjective 2
  let env : String → ℂ := fun s => if s = "a" then 2 else if s = "e" then z else
    if s = "n" then 0 else 1
  have hcs : ∀ c ∈ IntegrationNum1.rubi4121r90Nondeg.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [IntegrationNum1.rubi4121r90Nondeg, CondF, DefinedF, evalF, PowerExt.complex,
      Interp.complex, env]
    norm_num
  have hs : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.sin (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp [hz])
  have hb : ∀ᶠ v in 𝓝 (0 : ℂ), 2 + Complex.sin (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp [hz])
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) IntegrationNum1.rubi4121r90Nondeg.body := by
    simp [IntegrationNum1.rubi4121r90Nondeg, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      Function.update]
    exact ⟨hs.mono fun _ h => Or.inr ⟨h, 0, by simp⟩, hb.mono fun _ h => Or.inr
      (Or.inr ⟨h, -1, by simp⟩)⟩
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [IntegrationNum1.rubi4121r90Nondeg, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
    Function.update, hz] at hI

end OSR.Rubi.Section4_1_2
