module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp39Elementary
public import OSR.Handoff.Lp40Elementary
public import OSR.Handoff.Lp43Elementary
public import OSR.Handoff.Lp44Elementary
public import OSR.Handoff.Lp44ElementaryRepairs
public import OSR.Handoff.Lp45Elementary
public import OSR.Handoff.Lp45ElementaryRepairs
public import OSR.Handoff.Lp46Elementary
public import OSR.Handoff.Lp46ElementaryRepairs
public import OSR.Handoff.Lp47Elementary
public import OSR.Handoff.Lp47ElementaryRepairs
public import OSR.Handoff.Lp51Elementary
public import OSR.Handoff.Lp51ElementaryTangent
public import OSR.Handoff.ReauthProposals
public import OSR.IntegrationNum1.Sine
public import OSR.IntegrationRec174
public import OSR.IntegrationRec175
public import OSR.IntegrationRec178
public import OSR.IntegrationRec192
public import OSR.IntegrationRec193

@[expose] public section

/-! # RUBI §§4.1.0 and 4.1.1: powers of trigonometric functions and of `a + b sin`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. Rubi
  4.16.1 numbers. -/

namespace OSR.Rubi.Section4_1_1

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] IntegrationRec174.rubi4101r1
  IntegrationRec174.rubi4113r1x
  IntegrationRec175.rubi4112r33x
  IntegrationRec178.rubi4102r15
  IntegrationRec192.rubi4112r3x
  IntegrationRec193.rubi4112r25
  IntegrationRec193.rubi4112r26
  Lp43Elementary.r4113c24
  Lp44Elementary.r4101c10
  Lp44Elementary.r4101c7
  Lp44Elementary.r4101c8
  Lp44Elementary.r4101c9
  Lp44Elementary.r4111c19
  Lp44Elementary.r4111c26
  Lp44Elementary.r4111c3
  Lp44Elementary.r4111c4
  Lp45Elementary.r4102c11
  Lp45Elementary.r4102c20
  Lp45Elementary.r4102c21
  Lp45Elementary.r4102c22
  Lp45Elementary.r4102c23
  Lp45Elementary.r4102c24
  Lp45Elementary.r4102c25
  Lp45Elementary.r4111c34
  Lp46Elementary.r4103c10
  Lp46Elementary.r4103c7
  Lp46Elementary.r4103c8
  Lp46Elementary.r4103c9
  Lp47Elementary.r4101c5
  Lp47Elementary.r4101c6
  Lp47Elementary.r4103c14
  Lp51Elementary.r4113c23

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem real_trig : (∀ z, HasDerivAt Interp.real.sin (Interp.real.cos z) z) ∧
    (∀ z, HasDerivAt Interp.real.cos (-Interp.real.sin z) z) ∧
      ∀ z, Interp.real.sin z ^ 2 + Interp.real.cos z ^ 2 = 1 :=
  ⟨Real.hasDerivAt_sin, Real.hasDerivAt_cos, Real.sin_sq_add_cos_sq⟩

private theorem complex_trig : (∀ z, HasDerivAt Interp.complex.sin (Interp.complex.cos z) z) ∧
    (∀ z, HasDerivAt Interp.complex.cos (-Interp.complex.sin z) z) ∧
      ∀ z, Interp.complex.sin z ^ 2 + Interp.complex.cos z ^ 2 = 1 :=
  ⟨Complex.hasDerivAt_sin, Complex.hasDerivAt_cos, Complex.sin_sq_add_cos_sq⟩

private theorem real_double (z : ℝ) : Interp.real.sin (2 * z) =
    2 * Interp.real.sin z * Interp.real.cos z := Real.sin_two_mul z

private theorem complex_double (z : ℂ) : Interp.complex.sin (2 * z) =
    2 * Interp.complex.sin z * Interp.complex.cos z := Complex.sin_two_mul z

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

private theorem real_neg (u p : ℝ) (h : PowerExt.real.powDefined u p) :
    PowerExt.real.pow u p ≠ 0 ∧ PowerExt.real.pow u (-p) = (PowerExt.real.pow u p)⁻¹ ∧
      PowerExt.real.powDefined u (-p) := by
  change u ^ p ≠ 0 ∧ u ^ (-p) = (u ^ p)⁻¹ ∧ _
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨(Real.rpow_pos_of_pos h p).ne', Real.rpow_neg h.le p, Or.inl h⟩
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
    exact ⟨zpow_ne_zero k h, rfl, Or.inr ⟨h, -k, rfl⟩⟩

private theorem real_flip (a c p : ℝ) (h : PowerExt.real.powDefined (a * c⁻¹) p) :
    PowerExt.real.powDefined (a * c) p := by
  rcases h with h | ⟨h, k, rfl⟩
  · left
    have hc : c ≠ 0 := by rintro rfl; simp at h
    have : a * c = a * c⁻¹ * c ^ 2 := by field_simp
    rw [this]; positivity
  · exact Or.inr ⟨mul_ne_zero (left_ne_zero_of_mul h) (inv_eq_zero.not.1
      (right_ne_zero_of_mul h)), k, rfl⟩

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

variable [CharZero 𝕜]

/-- 4.1.0.1 #1: closed form. -/
private theorem rubi4101r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi4101r1Nondeg.conditions
      IntegrationNum1.rubi4101r1Nondeg.body
      IntegrationNum1.rubi4101r1Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4101r1Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hb1p.self_of_nhds
    (hs.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => b * I.cos (e + f * v))
    hb2p.self_of_nhds (hc.const_mul _))).mul_const _).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
  grind

theorem rubi4101r1Nondeg_holdsF_real : IntegrationNum1.rubi4101r1Nondeg.HoldsF .real :=
  rubi4101r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4101r1Nondeg_holdsF_complex : IntegrationNum1.rubi4101r1Nondeg.HoldsF .complex :=
  rubi4101r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.0.1 #5: lowering `m` by 2 and raising `n` by 2. -/
private theorem r4101c5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp47Elementary.r4101c5Nondeg.conditions
      Lp47Elementary.r4101c5Nondeg.body
      Lp47Elementary.r4101c5Nondeg.result Lp47Elementary.r4101c5Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp47Elementary.r4101c5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hl2, -, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hb1m.self_of_nhds
    (hs.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.cos (e + f * v))
    hb2p.self_of_nhds (hc.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10, K.pow_add_two _
    hb20]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hg1 hg2 hg3 hb10 hb20 hl1 hl2
  grind

theorem r4101c5Nondeg_holdsF_real : Lp47Elementary.r4101c5Nondeg.HoldsF .real :=
  r4101c5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4101c5Nondeg_holdsF_complex : Lp47Elementary.r4101c5Nondeg.HoldsF .complex :=
  r4101c5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.0.1 #6: lowering `m` by 2 and raising `n` by 2. -/
private theorem r4101c6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp47Elementary.r4101c6Nondeg.conditions
      Lp47Elementary.r4101c6Nondeg.body
      Lp47Elementary.r4101c6Nondeg.result Lp47Elementary.r4101c6Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp47Elementary.r4101c6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hl2, -, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.cos (e + f * v)) hb1m.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v))
    hb2p.self_of_nhds (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10, K.pow_add_two _
    hb20]
  generalize P.pow (a * I.cos (e + f * t)) m = U
  generalize P.pow (b * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * cs = z1 at *
  generalize hz2 : b * sn = z2 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hg1 hg2 hg3 hb10 hb20 hl1 hl2
  grind

theorem r4101c6Nondeg_holdsF_real : Lp47Elementary.r4101c6Nondeg.HoldsF .real :=
  r4101c6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4101c6Nondeg_holdsF_complex : Lp47Elementary.r4101c6Nondeg.HoldsF .complex :=
  r4101c6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.0.1 #7: lowering `m` by 2. -/
private theorem r4101c7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp44Elementary.r4101c7Nondeg.conditions
      Lp44Elementary.r4101c7Nondeg.body
      Lp44Elementary.r4101c7Nondeg.result Lp44Elementary.r4101c7Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp44Elementary.r4101c7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((K.hasDerivAt_comp' (f := fun v => b * I.cos (e + f * v)) hb2p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v))
    hb1m.self_of_nhds (hs.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hn3 hb10 hb20 hl1
  grind

theorem r4101c7Nondeg_holdsF_real : Lp44Elementary.r4101c7Nondeg.HoldsF .real :=
  r4101c7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4101c7Nondeg_holdsF_complex : Lp44Elementary.r4101c7Nondeg.HoldsF .complex :=
  r4101c7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.0.1 #8: lowering `m` by 2. -/
private theorem r4101c8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp44Elementary.r4101c8Nondeg.conditions
      Lp44Elementary.r4101c8Nondeg.body
      Lp44Elementary.r4101c8Nondeg.result Lp44Elementary.r4101c8Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp44Elementary.r4101c8Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v)) hb2p.self_of_nhds
    (hs.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a * I.cos (e + f * v))
    hb1m.self_of_nhds (hc.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (a * I.cos (e + f * t)) m = U
  generalize P.pow (b * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * cs = z1 at *
  generalize hz2 : b * sn = z2 at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hn3 hb10 hb20 hl1
  grind

theorem r4101c8Nondeg_holdsF_real : Lp44Elementary.r4101c8Nondeg.HoldsF .real :=
  r4101c8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4101c8Nondeg_holdsF_complex : Lp44Elementary.r4101c8Nondeg.HoldsF .complex :=
  r4101c8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.0.1 #9: raising `m` by 2. -/
private theorem r4101c9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp44Elementary.r4101c9Nondeg.conditions
      Lp44Elementary.r4101c9Nondeg.body
      Lp44Elementary.r4101c9Nondeg.result Lp44Elementary.r4101c9Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp44Elementary.r4101c9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((K.hasDerivAt_comp' (f := fun v => b * I.cos (e + f * v)) hb2p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v))
    hb1p.self_of_nhds (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hg1 hg2 hg3 hb10 hb20 hl1
  grind

theorem r4101c9Nondeg_holdsF_real : Lp44Elementary.r4101c9Nondeg.HoldsF .real :=
  r4101c9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4101c9Nondeg_holdsF_complex : Lp44Elementary.r4101c9Nondeg.HoldsF .complex :=
  r4101c9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.0.1 #10: raising `m` by 2. -/
private theorem r4101c10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp44Elementary.r4101c10Nondeg.conditions
      Lp44Elementary.r4101c10Nondeg.body
      Lp44Elementary.r4101c10Nondeg.result Lp44Elementary.r4101c10Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp44Elementary.r4101c10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v)) hb2p.self_of_nhds
    (hs.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => a * I.cos (e + f * v))
    hb1p.self_of_nhds (hc.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (a * I.cos (e + f * t)) m = U
  generalize P.pow (b * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * cs = z1 at *
  generalize hz2 : b * sn = z2 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hg1 hg2 hg3 hb10 hb20 hl1
  grind

theorem r4101c10Nondeg_holdsF_real : Lp44Elementary.r4101c10Nondeg.HoldsF .real :=
  r4101c10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4101c10Nondeg_holdsF_complex : Lp44Elementary.r4101c10Nondeg.HoldsF .complex :=
  r4101c10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.0.2 #11: raising `m` by 2. -/
private theorem r4102c11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp45Elementary.r4102c11Nondeg.conditions
      Lp45Elementary.r4102c11Nondeg.body
      Lp45Elementary.r4102c11Nondeg.result Lp45Elementary.r4102c11Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp45Elementary.r4102c11Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb3m := hb3.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hb1c := left_ne_zero_of_mul hb10
  have hb3c := left_ne_zero_of_mul hb30
  have ht := hasDerivAt_tan trig tri.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hb1q.self_of_nhds
    (hs.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb3m.self_of_nhds (ht.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_two _ hb10, K.pow_add_neg_one _ hb30]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.tan (e + f * t)) n = W
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + n + 1 = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hn3 hg1 hg2 hb10 hb30 hb1c hb3c hl1 tri hc0 hs0
  grind

theorem r4102c11Nondeg_holdsF_real : Lp45Elementary.r4102c11Nondeg.HoldsF .real :=
  r4102c11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r4102c11Nondeg_holdsF_complex : Lp45Elementary.r4102c11Nondeg.HoldsF .complex :=
  r4102c11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- 4.1.0.2 #15: closed form. -/
private theorem rubi4102r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi4102r15Nondeg.conditions
      IntegrationNum1.rubi4102r15Nondeg.body
      IntegrationNum1.rubi4102r15Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4102r15Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨he1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have ht := hasDerivAt_tan trig tri.1 e f t hc0
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  refine ((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).neg).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a * I.fn Op1.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  field_simp
  clear hn1 hn2 hn3 hb20 hb40 hb2c hb4c tri hc0 hs0
  grind

theorem rubi4102r15Nondeg_holdsF_real : IntegrationNum1.rubi4102r15Nondeg.HoldsF .real :=
  rubi4102r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri

theorem rubi4102r15Nondeg_holdsF_complex : IntegrationNum1.rubi4102r15Nondeg.HoldsF .complex :=
  rubi4102r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig
    complex_tri

/-- 4.1.0.2 #20: lowering `m` by 2 and raising `n` by 2. -/
private theorem r4102c20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp45Elementary.r4102c20Nondeg.conditions
      Lp45Elementary.r4102c20Nondeg.body
      Lp45Elementary.r4102c20Nondeg.result Lp45Elementary.r4102c20Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp45Elementary.r4102c20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hl2, -, -, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 : ¬m = 0 := by
    rcases hl2 with h | h
    · exact (ord.1 _ h).1
    · simp [h]
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4q := hb4.mono fun x h => K.defined_add_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := hasDerivAt_tan trig tri.1 e f t hc0
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.sec (e + f * v)) hb2n.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40, K.pow_add_two _ hb40]
  generalize P.pow (a * I.fn Op1.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hg1 hg2 hg3 hb20 hb40 hl1 hl2 tri hc0 hs0
  grind

theorem r4102c20Nondeg_holdsF_real : Lp45Elementary.r4102c20Nondeg.HoldsF .real :=
  r4102c20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r4102c20Nondeg_holdsF_complex : Lp45Elementary.r4102c20Nondeg.HoldsF .complex :=
  r4102c20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- 4.1.0.2 #21: raising `n` by 2. -/
private theorem r4102c21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp45Elementary.r4102c21Nondeg.conditions
      Lp45Elementary.r4102c21Nondeg.body
      Lp45Elementary.r4102c21Nondeg.result Lp45Elementary.r4102c21Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp45Elementary.r4102c21Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4q := hb4.mono fun x h => K.defined_add_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := hasDerivAt_tan trig tri.1 e f t hc0
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  refine ((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40, K.pow_add_two _ hb40]
  generalize P.pow (a * I.fn Op1.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hg1 hg2 hg3 hb20 hb40 hl1 tri hc0 hs0
  grind

theorem r4102c21Nondeg_holdsF_real : Lp45Elementary.r4102c21Nondeg.HoldsF .real :=
  r4102c21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r4102c21Nondeg_holdsF_complex : Lp45Elementary.r4102c21Nondeg.HoldsF .complex :=
  r4102c21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- 4.1.0.2 #22: raising `m` by 2 and lowering `n` by 2. -/
private theorem r4102c22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp45Elementary.r4102c22Nondeg.conditions
      Lp45Elementary.r4102c22Nondeg.body
      Lp45Elementary.r4102c22Nondeg.result Lp45Elementary.r4102c22Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp45Elementary.r4102c22Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hl2, -, -, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 : ¬m = 0 := by
    rcases hl2 with h | h
    · exact (ord.2 _ h).1
    · simp [h]
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb4n := hb4.mono fun x h => K.defined_add_neg_two h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m = 0 := by grind
  have hg2 : ¬a ^ 2 = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := hasDerivAt_tan trig tri.1 e f t hc0
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb4m.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb40, K.pow_add_two _ hb20, K.pow_add_neg_two _ hb40]
  generalize P.pow (a * I.fn Op1.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  field_simp
  subst hz2 hz4
  clear hn1 hg1 hg2 hg3 hb20 hb40 hl1 hl2 tri hc0 hs0
  grind

theorem r4102c22Nondeg_holdsF_real : Lp45Elementary.r4102c22Nondeg.HoldsF .real :=
  r4102c22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r4102c22Nondeg_holdsF_complex : Lp45Elementary.r4102c22Nondeg.HoldsF .complex :=
  r4102c22Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- 4.1.0.2 #23: lowering `n` by 2. -/
private theorem r4102c23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp45Elementary.r4102c23Nondeg.conditions
      Lp45Elementary.r4102c23Nondeg.body
      Lp45Elementary.r4102c23Nondeg.result Lp45Elementary.r4102c23Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp45Elementary.r4102c23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4n := hb4.mono fun x h => K.defined_add_neg_two h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := hasDerivAt_tan trig tri.1 e f t hc0
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb4m.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb40, K.pow_add_neg_two _ hb40]
  generalize P.pow (a * I.fn Op1.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : m + n + -1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hb20 hb40 hl1 tri hc0 hs0
  grind

theorem r4102c23Nondeg_holdsF_real : Lp45Elementary.r4102c23Nondeg.HoldsF .real :=
  r4102c23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r4102c23Nondeg_holdsF_complex : Lp45Elementary.r4102c23Nondeg.HoldsF .complex :=
  r4102c23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- 4.1.0.2 #24: raising `m` by 2. -/
private theorem r4102c24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp45Elementary.r4102c24Nondeg.conditions
      Lp45Elementary.r4102c24Nondeg.body
      Lp45Elementary.r4102c24Nondeg.result Lp45Elementary.r4102c24Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp45Elementary.r4102c24Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, -, -, hn1, hn2⟩ := hcs
  have hl1 : ¬m = 0 := by
    rcases hl1 with h | h
    · exact (ord.2 _ h).1
    · simp [h]
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬m = 0 := by grind
  have hg2 : ¬a ^ 2 = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := hasDerivAt_tan trig tri.1 e f t hc0
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40, K.pow_add_two _ hb20]
  generalize P.pow (a * I.fn Op1.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  field_simp
  subst hz2 hz4
  clear hn1 hn2 hg1 hg2 hg3 hb20 hb40 hl1 tri hc0 hs0
  grind

theorem r4102c24Nondeg_holdsF_real : Lp45Elementary.r4102c24Nondeg.HoldsF .real :=
  r4102c24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r4102c24Nondeg_holdsF_complex : Lp45Elementary.r4102c24Nondeg.HoldsF .complex :=
  r4102c24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- 4.1.0.2 #25: lowering `m` by 2. -/
private theorem r4102c25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp45Elementary.r4102c25Nondeg.conditions
      Lp45Elementary.r4102c25Nondeg.body
      Lp45Elementary.r4102c25Nondeg.result Lp45Elementary.r4102c25Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp45Elementary.r4102c25Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 : ¬m = 0 := by
    rcases hl1 with h | h
    · exact (ord.1 _ h).1
    · simp [h]
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := hasDerivAt_tan trig tri.1 e f t hc0
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.sec (e + f * v)) hb2n.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a * I.fn Op1.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : m + n + -1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hn3 hb20 hb40 hl1 tri hc0 hs0
  grind

theorem r4102c25Nondeg_holdsF_real : Lp45Elementary.r4102c25Nondeg.HoldsF .real :=
  r4102c25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r4102c25Nondeg_holdsF_complex : Lp45Elementary.r4102c25Nondeg.HoldsF .complex :=
  r4102c25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- 4.1.0.3 #7: lowering `m` by 2. -/
private theorem r4103c7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp46Elementary.r4103c7Nondeg.conditions
      Lp46Elementary.r4103c7Nondeg.body
      Lp46Elementary.r4103c7Nondeg.result Lp46Elementary.r4103c7Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp46Elementary.r4103c7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  have hcs' := hasDerivAt_csc trig tri.2.2.1 e f t hs0
  refine ((((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.csc (e + f * v)) hb2m.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hb4m.self_of_nhds (hse.const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_one _ hb40, K.pow_add_neg_two _ hb20]
  generalize P.pow (a * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn Op1.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + -1 = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hg1 hb20 hb40 hb2c hb4c hl1 tri hc0 hs0
  grind

theorem r4103c7Nondeg_holdsF_real : Lp46Elementary.r4103c7Nondeg.HoldsF .real :=
  r4103c7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r4103c7Nondeg_holdsF_complex : Lp46Elementary.r4103c7Nondeg.HoldsF .complex :=
  r4103c7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- 4.1.0.3 #8: lowering `n` by 2. -/
private theorem r4103c8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp46Elementary.r4103c8Nondeg.conditions
      Lp46Elementary.r4103c8Nondeg.body
      Lp46Elementary.r4103c8Nondeg.result Lp46Elementary.r4103c8Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp46Elementary.r4103c8Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4n := hb4.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  have hcs' := hasDerivAt_csc trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.csc (e + f * v)) hb2m.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hb4m.self_of_nhds (hse.const_mul _))).mul_const
    _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_one _ hb40, K.pow_add_neg_two _ hb40]
  generalize P.pow (a * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn Op1.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hg1 hb20 hb40 hb2c hb4c hl1 tri hc0 hs0
  grind

theorem r4103c8Nondeg_holdsF_real : Lp46Elementary.r4103c8Nondeg.HoldsF .real :=
  r4103c8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r4103c8Nondeg_holdsF_complex : Lp46Elementary.r4103c8Nondeg.HoldsF .complex :=
  r4103c8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- 4.1.0.3 #9: raising `m` by 2. -/
private theorem r4103c9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp46Elementary.r4103c9Nondeg.conditions
      Lp46Elementary.r4103c9Nondeg.body
      Lp46Elementary.r4103c9Nondeg.result Lp46Elementary.r4103c9Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp46Elementary.r4103c9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  have hcs' := hasDerivAt_csc trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.csc (e + f * v)) hb2p.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hb4m.self_of_nhds (hse.const_mul _))).mul_const
    _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40, K.pow_add_two _ hb20]
  generalize P.pow (a * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn Op1.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hn3 hg1 hg2 hb20 hb40 hb2c hb4c hl1 tri hc0 hs0
  grind

theorem r4103c9Nondeg_holdsF_real : Lp46Elementary.r4103c9Nondeg.HoldsF .real :=
  r4103c9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r4103c9Nondeg_holdsF_complex : Lp46Elementary.r4103c9Nondeg.HoldsF .complex :=
  r4103c9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- 4.1.0.3 #10: raising `n` by 2. -/
private theorem r4103c10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp46Elementary.r4103c10Nondeg.conditions
      Lp46Elementary.r4103c10Nondeg.body
      Lp46Elementary.r4103c10Nondeg.result Lp46Elementary.r4103c10Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp46Elementary.r4103c10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4q := hb4.mono fun x h => K.defined_add_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  have hcs' := hasDerivAt_csc trig tri.2.2.1 e f t hs0
  refine ((((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.csc (e + f * v)) hb2m.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hb4p.self_of_nhds (hse.const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40, K.pow_add_two _ hb40]
  generalize P.pow (a * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn Op1.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hn3 hg1 hg2 hb20 hb40 hb2c hb4c hl1 tri hc0 hs0
  grind

theorem r4103c10Nondeg_holdsF_real : Lp46Elementary.r4103c10Nondeg.HoldsF .real :=
  r4103c10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r4103c10Nondeg_holdsF_complex : Lp46Elementary.r4103c10Nondeg.HoldsF .complex :=
  r4103c10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

omit [CharZero 𝕜] in
/-- 4.1.0.3 #14: rewriting as another integral. -/
private theorem r4103c14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (neg : ∀ u p, P.powDefined u p →
      P.pow u p ≠ 0 ∧ P.pow u (-p) = (P.pow u p)⁻¹ ∧ P.powDefined u (-p))
    (flip : ∀ a c p, P.powDefined (a * c⁻¹) p → P.powDefined (a * c) p) :
    AntiderivRecHoldsF I P "x" Lp47Elementary.r4103c14Nondeg.conditions
      Lp47Elementary.r4103c14Nondeg.body
      Lp47Elementary.r4103c14Nondeg.result Lp47Elementary.r4103c14Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp47Elementary.r4103c14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨ha, hb⟩ := hcs
  obtain ⟨⟨hd1, hb1⟩, hd2, hb2⟩ := hF
  have hb3 := hb1.mono fun x h => flip _ _ _ (tri.2.1 _ ▸ h)
  have hb4 := hb2.mono fun x h => flip _ _ _ (tri.2.2.1 _ ▸ h)
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb3m := hb3.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨⟨hb3.mono fun x h => ?_, hb4.mono fun x h => ?_⟩, fun Φ h1 =>
    ⟨⟨⟨⟨⟨Or.inl (pow_ne_zero 2 hb), hd1, hb1m⟩, hd2, hb2p⟩, hb3m⟩, hb4p⟩, ?_⟩⟩
  · exact (neg _ _ h).2.2
  · exact (neg _ _ h).2.2
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 := right_ne_zero_of_mul hb30
  have hs0 := right_ne_zero_of_mul hb40
  have hse := hasDerivAt_sec trig tri.2.1 e f t hc0
  have hcs' := hasDerivAt_csc trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn .sec (e + f * v))
      hb1m.self_of_nhds (hse.const_mul _)).const_mul _).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.fn .csc (e + f * v))
      hb2p.self_of_nhds (hcs'.const_mul _))).mul
    (K.hasDerivAt_comp' (f := fun v => a * I.cos (e + f * v))
      hb3m.self_of_nhds (hc.const_mul _))).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v))
      hb4p.self_of_nhds (hs.const_mul _))).mul h1 |>.congr_deriv ?_
  simp only [Pi.mul_apply]
  obtain ⟨hV, hV', -⟩ := neg _ _ hb3.self_of_nhds
  obtain ⟨hW, hW', -⟩ := neg _ _ hb4.self_of_nhds
  rw [hV', hW', K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_one _ hb30,
    K.pow_add_one _ hb40]
  generalize P.pow (a * I.cos (e + f * t)) m = V at *
  generalize P.pow (b * I.sin (e + f * t)) n = W at *
  generalize P.pow (a * I.fn .sec (e + f * t)) m = U
  generalize P.pow (b * I.fn .csc (e + f * t)) n = T
  simp only [tri.2.1, tri.2.2.1]
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  field_simp
  ring

theorem r4103c14Nondeg_holdsF_real : Lp47Elementary.r4103c14Nondeg.HoldsF .real :=
  r4103c14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_neg
    real_flip

/-- 4.1.1.1 #3: lowering `n` by 2. -/
private theorem r4111c3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp44Elementary.r4111c3Nondeg.conditions
      Lp44Elementary.r4111c3Nondeg.body
      Lp44Elementary.r4111c3Nondeg.result Lp44Elementary.r4111c3Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp44Elementary.r4111c3Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig c d t
  have hc := hasDerivAt_cos trig c d t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.sin (c + d * v))
    hb1m.self_of_nhds (hs.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hg1 hb10 hl1
  grind

theorem r4111c3Nondeg_holdsF_real : Lp44Elementary.r4111c3Nondeg.HoldsF .real :=
  r4111c3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4111c3Nondeg_holdsF_complex : Lp44Elementary.r4111c3Nondeg.HoldsF .complex :=
  r4111c3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.1.1 #4: raising `n` by 2. -/
private theorem r4111c4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp44Elementary.r4111c4Nondeg.conditions
      Lp44Elementary.r4111c4Nondeg.body
      Lp44Elementary.r4111c4Nondeg.result Lp44Elementary.r4111c4Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp44Elementary.r4111c4Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig c d t
  have hc := hasDerivAt_cos trig c d t
  refine (((hc.mul (K.hasDerivAt_comp' (f := fun v => b * I.sin (c + d * v)) hb1p.self_of_nhds
    (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hg1 hg2 hg3 hb10 hl1
  grind

theorem r4111c4Nondeg_holdsF_real : Lp44Elementary.r4111c4Nondeg.HoldsF .real :=
  r4111c4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4111c4Nondeg_holdsF_complex : Lp44Elementary.r4111c4Nondeg.HoldsF .complex :=
  r4111c4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.1.1 #19: raising `n` by 1. -/
private theorem r4111c19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp44Elementary.r4111c19Nondeg.conditions
      Lp44Elementary.r4111c19Nondeg.body
      Lp44Elementary.r4111c19Nondeg.result Lp44Elementary.r4111c19Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp44Elementary.r4111c19Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig c d t
  have hc := hasDerivAt_cos trig c d t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (c + d * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : 2 * n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1
    clear hn1 hg1 hg2 hb10 hl1
    grind
  · field_simp
    subst hw1 hz1
    clear hn1 hg1 hg2 hb10 hl1
    grind

theorem r4111c19Nondeg_holdsF_real : Lp44Elementary.r4111c19Nondeg.HoldsF .real :=
  r4111c19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4111c19Nondeg_holdsF_complex : Lp44Elementary.r4111c19Nondeg.HoldsF .complex :=
  r4111c19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.1.1 #26: lowering `n` by 2. -/
private theorem r4111c26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp44Elementary.r4111c26Nondeg.conditions
      Lp44Elementary.r4111c26Nondeg.body
      Lp44Elementary.r4111c26Nondeg.result Lp44Elementary.r4111c26Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp44Elementary.r4111c26Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig c d t
  have hc := hasDerivAt_cos trig c d t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (c + d * v))
    hb1m.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (a + b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hn2 hg1 hb10 hl1
  grind

theorem r4111c26Nondeg_holdsF_real : Lp44Elementary.r4111c26Nondeg.HoldsF .real :=
  r4111c26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4111c26Nondeg_holdsF_complex : Lp44Elementary.r4111c26Nondeg.HoldsF .complex :=
  r4111c26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.1.1 #34: raising `n` by 1. -/
private theorem r4111c34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp45Elementary.r4111c34Nondeg.conditions
      Lp45Elementary.r4111c34Nondeg.body
      Lp45Elementary.r4111c34Nondeg.result Lp45Elementary.r4111c34Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp45Elementary.r4111c34Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig c d t
  have hc := hasDerivAt_cos trig c d t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (c + d * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  clear hn1 hn2 hg1 hb10 hl1
  grind

theorem r4111c34Nondeg_holdsF_real : Lp45Elementary.r4111c34Nondeg.HoldsF .real :=
  r4111c34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_ord

theorem r4111c34Nondeg_holdsF_complex : Lp45Elementary.r4111c34Nondeg.HoldsF .complex :=
  r4111c34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_ord

/-- 4.1.1.1 #36: rewriting as another integral. -/
private theorem r4111c36_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (double : ∀ z, I.sin (2 * z) = 2 * I.sin z * I.cos z) :
    AntiderivRecHoldsF I P "x" Lp39Elementary.r4111c36.conditions Lp39Elementary.r4111c36.body
      Lp39Elementary.r4111c36.result Lp39Elementary.r4111c36.integrals := by
  intro env _ t hF
  simp [Lp39Elementary.r4111c36, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  have e1 (v : 𝕜) : a + b * I.sin (2 * c + 2 * d * v) * 2⁻¹ =
      a + b * I.sin (c + d * v) * I.cos (c + d * v) := by
    rw [show 2 * c + 2 * d * v = 2 * (c + d * v) by ring, double]
    field_simp
  simp only [e1]
  exact ⟨hF, fun Φ h1 => h1⟩

theorem r4111c36_holdsF_real : Lp39Elementary.r4111c36.HoldsF .real :=
  r4111c36_holdsF Interp.real PowerExt.real PowerCalc.real real_double

theorem r4111c36_holdsF_complex : Lp39Elementary.r4111c36.HoldsF .complex :=
  r4111c36_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_double

omit [CharZero 𝕜] in
/-- 4.1.1.2 #3: rewriting as another integral. -/
private theorem rubi4112r3xNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4112r3xNondeg.conditions
      IntegrationNum1.rubi4112r3xNondeg.body
      IntegrationNum1.rubi4112r3xNondeg.result IntegrationNum1.rubi4112r3xNondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r3xNondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  clear trig
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hn2 hn3 hb10
  grind

theorem rubi4112r3xNondeg_holdsF_real : IntegrationNum1.rubi4112r3xNondeg.HoldsF .real :=
  rubi4112r3xNondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4112r3xNondeg_holdsF_complex : IntegrationNum1.rubi4112r3xNondeg.HoldsF .complex :=
  rubi4112r3xNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.1.2 #25: raising `p` by 2 and lowering `m` by 2. -/
private theorem rubi4112r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4112r25Nondeg.conditions
      IntegrationNum1.rubi4112r25Nondeg.body
      IntegrationNum1.rubi4112r25Nondeg.result IntegrationNum1.rubi4112r25Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r25Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, -, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb2m.self_of_nhds ((hs.const_mul _).const_add _))).mul
    ((hs.const_mul _).const_add _)).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_neg_one _ hb20, K.pow_add_two _ hb10, K.pow_add_neg_two _
    hb20]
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
  clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
  grind

theorem rubi4112r25Nondeg_holdsF_real : IntegrationNum1.rubi4112r25Nondeg.HoldsF .real :=
  rubi4112r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4112r25Nondeg_holdsF_complex : IntegrationNum1.rubi4112r25Nondeg.HoldsF .complex :=
  rubi4112r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.1.2 #26: lowering `m` by 2. -/
private theorem rubi4112r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4112r26Nondeg.conditions
      IntegrationNum1.rubi4112r26Nondeg.body
      IntegrationNum1.rubi4112r26Nondeg.result IntegrationNum1.rubi4112r26Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r26Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, hn2, -, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hb2m.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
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
  field_simp
  subst hw1 hw2 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
  grind

theorem rubi4112r26Nondeg_holdsF_real : IntegrationNum1.rubi4112r26Nondeg.HoldsF .real :=
  rubi4112r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4112r26Nondeg_holdsF_complex : IntegrationNum1.rubi4112r26Nondeg.HoldsF .complex :=
  rubi4112r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.1.2 #33: raising `p` by 2. -/
private theorem rubi4112r33xNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4112r33xNondeg.conditions
      IntegrationNum1.rubi4112r33xNondeg.body
      IntegrationNum1.rubi4112r33xNondeg.result IntegrationNum1.rubi4112r33xNondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r33xNondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬g ^ 2 = 0 := by grind
  have hq (x : 𝕜) (h : P.powDefined (g * I.cos (e + f * x)) p) :
      ¬1 + -I.sin (e + f * x) = 0 := by
    have h1 := right_ne_zero_of_mul (K.ne_zero _ _ h)
    have h2 := trig.2.2 (e + f * x)
    clear hb1 hb2 hb10 hb20
    grind
  have hr : ∀ᶠ x in 𝓝 t, ¬1 + -I.sin (e + f * x) = 0 ∨
      P.powDefined (1 + -I.sin (e + f * x)) (-1) := hb1.mono fun x h => Or.inl (hq x h)
  have hq0 := hq t hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((K.hasDerivAt_comp' (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb2p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20, K.pow_add_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw9 : 1 + -sn = w9 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : a + -b = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
  subst hw9
  clear hq hq0
  grind

theorem rubi4112r33xNondeg_holdsF_real : IntegrationNum1.rubi4112r33xNondeg.HoldsF .real :=
  rubi4112r33xNondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4112r33xNondeg_holdsF_complex : IntegrationNum1.rubi4112r33xNondeg.HoldsF .complex :=
  rubi4112r33xNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.1.3 #1: splitting into two integrals. -/
private theorem rubi4113r1xNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4113r1xNondeg.conditions
      IntegrationNum1.rubi4113r1xNondeg.body
      IntegrationNum1.rubi4113r1xNondeg.result IntegrationNum1.rubi4113r1xNondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4113r1xNondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hb9 : ∀ᶠ x in 𝓝 t, I.fnDefined .sec (e + f * x) := hb2.mono fun x h =>
    tri.2.2.2.1 _ fun h' => K.ne_zero _ _ h (by simp [tri.1, h'])
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (g * I.tan (e + f * t)) p = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz3
    clear hn1 hn2 hn3 hg1 hb20 hb30 hb2c tri hc0 hs0
    grind
  · field_simp
    subst hz3
    clear hn1 hn2 hn3 hg1 hb20 hb30 hb2c tri hc0 hs0
    grind

theorem rubi4113r1xNondeg_holdsF_real : IntegrationNum1.rubi4113r1xNondeg.HoldsF .real :=
  rubi4113r1xNondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri

theorem rubi4113r1xNondeg_holdsF_complex : IntegrationNum1.rubi4113r1xNondeg.HoldsF .complex :=
  rubi4113r1xNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig
    complex_tri

/-- 4.1.1.3 #9: splitting into two integrals. -/
private theorem r4113c9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" Lp51Elementary.r4113c9.conditions Lp51Elementary.r4113c9.body
      Lp51Elementary.r4113c9.result Lp51Elementary.r4113c9.integrals := by
  intro env hcs t hF
  simp [Lp51Elementary.r4113c9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hE : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) ^ 4 = 0 ∨
      P.powDefined (I.cos (e + f * x) ^ 4) (-1) :=
    hb1.mono fun x h => Or.inl (pow_ne_zero 4 (tri.2.2.2.2 _ h))
  have hc0 := tri.2.2.2.2 _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (h1.add (h2.neg)).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  field_simp
  subst hz2
  clear hb20 tri
  grind

theorem r4113c9_holdsF_real : Lp51Elementary.r4113c9.HoldsF .real :=
  r4113c9_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri

theorem r4113c9_holdsF_complex : Lp51Elementary.r4113c9.HoldsF .complex :=
  r4113c9_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri

/-- 4.1.1.3 #12: splitting into two integrals. -/
private theorem r4113c12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp51Elementary.r4113c12.conditions Lp51Elementary.r4113c12.body
      Lp51Elementary.r4113c12.result Lp51Elementary.r4113c12.integrals := by
  intro env hcs t hF
  simp [Lp51Elementary.r4113c12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  have hE1 : ∀ᶠ x in 𝓝 t, ¬(I.sin (e + f * x)) ^ 3 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 3)
    (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_of_closed_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  have hE2 : ∀ᶠ x in 𝓝 t, ¬(I.sin (e + f * x)) ^ 4 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 4)
    (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_of_closed_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  refine (((h1.const_mul _).neg).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz1
    clear hg1 hg2 hg3 hb10 hb30 hl1 tri hc0 hs0
    grind
  · field_simp
    subst hz1
    clear hg1 hg2 hg3 hb10 hb30 hl1 tri hc0 hs0
    grind

theorem r4113c12_holdsF_real : Lp51Elementary.r4113c12.HoldsF .real :=
  r4113c12_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r4113c12_holdsF_complex : Lp51Elementary.r4113c12.HoldsF .complex :=
  r4113c12_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- 4.1.1.3 #13: splitting into two integrals. -/
private theorem r4113c13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" Lp51Elementary.r4113c13.conditions Lp51Elementary.r4113c13.body
      Lp51Elementary.r4113c13.result Lp51Elementary.r4113c13.integrals := by
  intro env hcs t hF
  simp [Lp51Elementary.r4113c13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, -, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hE1 : ∀ᶠ x in 𝓝 t, ¬(I.sin (e + f * x)) ^ 4 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 4)
    (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_of_closed_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  refine (h1.add h2).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hb10 hb30 tri hc0 hs0
  grind

theorem r4113c13_holdsF_real : Lp51Elementary.r4113c13.HoldsF .real :=
  r4113c13_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri

theorem r4113c13_holdsF_complex : Lp51Elementary.r4113c13.HoldsF .complex :=
  r4113c13_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri

/-- 4.1.1.3 #18: rewriting as another integral. -/
private theorem r4113c18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" Lp40Elementary.r4113c18.conditions Lp40Elementary.r4113c18.body
      Lp40Elementary.r4113c18.result Lp40Elementary.r4113c18.integrals := by
  intro env hcs t hF
  simp [Lp40Elementary.r4113c18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hE1 : ∀ᶠ x in 𝓝 t, ¬I.sin (e + f * x) ^ 2 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 2) (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_of_closed_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hb10 hb30 tri hc0 hs0
  grind

theorem r4113c18_holdsF_real : Lp40Elementary.r4113c18.HoldsF .real :=
  r4113c18_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri

theorem r4113c18_holdsF_complex : Lp40Elementary.r4113c18.HoldsF .complex :=
  r4113c18_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri

/-- 4.1.1.3 #23: splitting into three integrals. -/
private theorem r4113c23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp51Elementary.r4113c23Nondeg.conditions
      Lp51Elementary.r4113c23Nondeg.body
      Lp51Elementary.r4113c23Nondeg.result Lp51Elementary.r4113c23Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp51Elementary.r4113c23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hl1, -, -⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hr : ∀ᶠ x in 𝓝 t, ¬I.sin (e + f * x) ^ 2 = 0 ∨
      P.powDefined (I.sin (e + f * x) ^ 2) (-1) := hb2.mono fun x h => Or.inl (pow_ne_zero 2
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h']))
  have hr' : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) = 0 ∨
      P.powDefined (I.cos (e + f * x)) (-1) := hb2.mono fun x h => Or.inl
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h'])
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (g * I.tan (e + f * t)) p = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  clear hn1 hb20 hb30 hb2c hl1 tri hc0 hs0
  grind

theorem r4113c23Nondeg_holdsF_real : Lp51Elementary.r4113c23Nondeg.HoldsF .real :=
  r4113c23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r4113c23Nondeg_holdsF_complex : Lp51Elementary.r4113c23Nondeg.HoldsF .complex :=
  r4113c23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- 4.1.1.3 #24: splitting into three integrals. -/
private theorem r4113c24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Lp43Elementary.r4113c24Nondeg.conditions
      Lp43Elementary.r4113c24Nondeg.body
      Lp43Elementary.r4113c24Nondeg.result Lp43Elementary.r4113c24Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp43Elementary.r4113c24Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hl1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  have hr : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) ^ 2 = 0 ∨
      P.powDefined (I.cos (e + f * x) ^ 2) (-1) := hb2.mono fun x h => Or.inl (pow_ne_zero 2
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h']))
  have hr' : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) = 0 ∨
      P.powDefined (I.cos (e + f * x)) (-1) := hb2.mono fun x h => Or.inl
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h'])
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb20, K.pow_add_two _ hb20]
  generalize P.pow (g * I.tan (e + f * t)) p = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  clear hn1 hn2 hg1 hg2 hg3 hb20 hb30 hb2c hl1 tri hc0 hs0
  grind

theorem r4113c24Nondeg_holdsF_real : Lp43Elementary.r4113c24Nondeg.HoldsF .real :=
  r4113c24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig real_tri real_ord

theorem r4113c24Nondeg_holdsF_complex : Lp43Elementary.r4113c24Nondeg.HoldsF .complex :=
  r4113c24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig complex_tri
    complex_ord

/-- #10: at `b = c = -1`, `d = 0`, `n = 1/2` the integrand is `sqrt (sin 1)`, but the integral
  contains the
square root of the negative number `sin (-1)`. -/
theorem r4111c10_counterexample_holdsF_real :
    ¬Lp47Elementary.r4111c10.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "b" ∨ s = "c" then -1 else if s = "n" then 2⁻¹ else 0
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ Lp47Elementary.r4111c10.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp47Elementary.r4111c10, CondF, DefinedF, evalF, PowerExt.real, Interp.real, env]
    refine ⟨by norm_num, by norm_num, 1, (intValue?_eq _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Lp47Elementary.r4111c10.body := by
    simp [Lp47Elementary.r4111c10, DefinedF, evalF, PowerExt.real, Interp.real, env,
      Function.update]
    exact Or.inl hs1
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp47Elementary.r4111c10, DefinedF, evalF, PowerExt.real, Interp.real, env, Function.update]
    at hI
  rcases hI with h | ⟨-, k, hk⟩
  · linarith
  · exact half_real k hk

/-- #10: at `a = b = e = 1`, `f = 0` the integrand is a constant, but the result divides by `f`. -/
theorem r4113c10_counterexample_holdsF_real :
    ¬Lp51Elementary.r4113c10.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "f" then 0 else if s = "m" then -(3 * 2⁻¹) else 1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ Lp51Elementary.r4113c10.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp51Elementary.r4113c10, CondF, DefinedF, evalF, PowerExt.real, Interp.real, env]
    exact ⟨⟨-2, (intValue?_eq _ _).2 (by norm_num)⟩, by norm_num⟩
  have ht1 : Real.tan 1 ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two one_pos
    (by linarith [Real.pi_gt_three])).ne'
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Lp51Elementary.r4113c10.body := by
    simp [Lp51Elementary.r4113c10, DefinedF, evalF, PowerExt.real, Interp.real, env,
      Function.update]
    exact ⟨Or.inl (by linarith), ⟨hc1.ne', Or.inr (Or.inr ⟨ht1, 2, by norm_num⟩)⟩, Or.inr
      (Or.inr ⟨ht1, -1, by norm_num⟩)⟩
  obtain ⟨J, hJ⟩ : ∃ J, ∀ i ∈ Lp51Elementary.r4113c10.integrals, i.2 = J := by simp
    [Lp51Elementary.r4113c10]
  have hG := ((h env hcs 0 hF).2 (fun _ v => evalF Interp.real PowerExt.real
    (Function.update env "x" 0) J * v)
    (fun i hi => by
      rw [hJ i hi]
      exact ((hasDerivAt_id' (0 : ℝ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp51Elementary.r4113c10, DefinedF, evalF, recEnv, PowerExt.real, Interp.real, env,
    Function.update] at hG
  obtain ⟨-, -, n, hn, h0⟩ := hG
  have hn : n = -1 := by exact_mod_cast ((intValue?_eq _ _).1 hn).symm
  omega

/-- #11: at `a = b = e = 1`, `f = 0` the integrand is a constant, but the result divides by `f`. -/
theorem r4113c11_counterexample_holdsF_real :
    ¬Lp51Elementary.r4113c11.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "f" then 0 else if s = "m" then 2⁻¹ else 1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ Lp51Elementary.r4113c11.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp51Elementary.r4113c11, CondF, DefinedF, evalF, PowerExt.real, Interp.real, env]
    exact ⟨⟨0, (intValue?_eq _ _).2 (by norm_num)⟩, by norm_num⟩
  have ht1 : Real.tan 1 ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two one_pos
    (by linarith [Real.pi_gt_three])).ne'
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Lp51Elementary.r4113c11.body := by
    simp [Lp51Elementary.r4113c11, DefinedF, evalF, PowerExt.real, Interp.real, env,
      Function.update]
    exact ⟨Or.inl (by linarith), ⟨hc1.ne', Or.inr (Or.inr ⟨ht1, 2, by norm_num⟩)⟩, Or.inr
      (Or.inr ⟨ht1, -1, by norm_num⟩)⟩
  obtain ⟨J, hJ⟩ : ∃ J, ∀ i ∈ Lp51Elementary.r4113c11.integrals, i.2 = J := by simp
    [Lp51Elementary.r4113c11]
  have hG := ((h env hcs 0 hF).2 (fun _ v => evalF Interp.real PowerExt.real
    (Function.update env "x" 0) J * v)
    (fun i hi => by
      rw [hJ i hi]
      exact ((hasDerivAt_id' (0 : ℝ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp51Elementary.r4113c11, DefinedF, evalF, recEnv, PowerExt.real, Interp.real, env,
    Function.update] at hG
  obtain ⟨-, -, n, hn, h0⟩ := hG
  have hn : n = -1 := by exact_mod_cast ((intValue?_eq _ _).1 hn).symm
  omega

/-- The same constants over `ℂ`. -/
theorem r4111c10_counterexample_holdsF_complex :
    ¬Lp47Elementary.r4111c10.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "b" ∨ s = "c" then -1 else if s = "n" then 2⁻¹ else 0
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ Lp47Elementary.r4111c10.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp47Elementary.r4111c10, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env]
    refine ⟨by norm_num, by norm_num, 1, (intValue?_eq _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp47Elementary.r4111c10.body := by
    simp [Lp47Elementary.r4111c10, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      Function.update]
    exact Or.inl (by rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact
      Complex.ofReal_mem_slitPlane.2 hs1)
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp47Elementary.r4111c10, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
    Function.update] at hI
  rcases hI with h | ⟨-, k, hk⟩
  · have e : -Complex.sin 1 = ((-Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [e] at h
    linarith [Complex.ofReal_mem_slitPlane.1 h]
  · exact half_complex k hk

/-- The same constants over `ℂ`. -/
theorem r4113c10_counterexample_holdsF_complex :
    ¬Lp51Elementary.r4113c10.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "f" then 0 else if s = "m" then -(3 * 2⁻¹) else 1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ Lp51Elementary.r4113c10.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp51Elementary.r4113c10, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env]
    exact ⟨⟨-2, (intValue?_eq _ _).2 (by norm_num [Complex.cpow_neg_one])⟩, by norm_num⟩
  have hc2 : Complex.cos 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos]; exact_mod_cast hc1.ne'
  have hs2 : Complex.sin 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact_mod_cast hs1.ne'
  have ht1 : Complex.tan 1 ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hs2 hc2
  have hb : (1 : ℂ) + Complex.sin 1 ∈ Complex.slitPlane := by
    have : (1 : ℂ) + Complex.sin 1 = ((1 + Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.ofReal_mem_slitPlane.2 (by linarith)
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp51Elementary.r4113c10.body := by
    simp [Lp51Elementary.r4113c10, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      Function.update]
    exact ⟨Or.inl hb, ⟨hc2, Or.inr (Or.inr ⟨ht1, 2, by norm_num⟩)⟩, Or.inr
      (Or.inr ⟨ht1, -1, by norm_num⟩)⟩
  obtain ⟨J, hJ⟩ : ∃ J, ∀ i ∈ Lp51Elementary.r4113c10.integrals, i.2 = J := by simp
    [Lp51Elementary.r4113c10]
  have hG := ((h env hcs 0 hF).2 (fun _ v => evalF Interp.complex PowerExt.complex
    (Function.update env "x" 0) J * v)
    (fun i hi => by
      rw [hJ i hi]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp51Elementary.r4113c10, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update] at hG
  obtain ⟨-, -, n, hn, h0⟩ := hG
  have hn : n = -1 := by exact_mod_cast ((intValue?_eq _ _).1 hn).symm
  omega

/-- The same constants over `ℂ`. -/
theorem r4113c11_counterexample_holdsF_complex :
    ¬Lp51Elementary.r4113c11.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "f" then 0 else if s = "m" then 2⁻¹ else 1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ Lp51Elementary.r4113c11.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Lp51Elementary.r4113c11, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env]
    exact ⟨⟨0, (intValue?_eq _ _).2 (by norm_num [Complex.cpow_neg_one])⟩, by norm_num⟩
  have hc2 : Complex.cos 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos]; exact_mod_cast hc1.ne'
  have hs2 : Complex.sin 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact_mod_cast hs1.ne'
  have ht1 : Complex.tan 1 ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hs2 hc2
  have hb : (1 : ℂ) + Complex.sin 1 ∈ Complex.slitPlane := by
    have : (1 : ℂ) + Complex.sin 1 = ((1 + Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.ofReal_mem_slitPlane.2 (by linarith)
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp51Elementary.r4113c11.body := by
    simp [Lp51Elementary.r4113c11, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      Function.update]
    exact ⟨Or.inl hb, ⟨hc2, Or.inr (Or.inr ⟨ht1, 2, by norm_num⟩)⟩, Or.inr
      (Or.inr ⟨ht1, -1, by norm_num⟩)⟩
  obtain ⟨J, hJ⟩ : ∃ J, ∀ i ∈ Lp51Elementary.r4113c11.integrals, i.2 = J := by simp
    [Lp51Elementary.r4113c11]
  have hG := ((h env hcs 0 hF).2 (fun _ v => evalF Interp.complex PowerExt.complex
    (Function.update env "x" 0) J * v)
    (fun i hi => by
      rw [hJ i hi]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [Lp51Elementary.r4113c11, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update] at hG
  obtain ⟨-, -, n, hn, h0⟩ := hG
  have hn : n = -1 := by exact_mod_cast ((intValue?_eq _ _).1 hn).symm
  omega

/-- #14 fails over `ℂ`: at `a = i`, `b = 1`, `m = 1/2`, `n = 0` and `cos (e + f x) = i`, the base
`a sec` is `1`, but `a cos` is `-1`, on the branch cut. -/
theorem r4103c14Nondeg_counterexample_holdsF_complex :
    ¬Lp47Elementary.r4103c14Nondeg.HoldsF .complex := by
  intro h
  obtain ⟨z, hz⟩ := Complex.cos_surjective Complex.I
  have hsin : Complex.sin z ≠ 0 := by
    intro h0
    have := Complex.sin_sq_add_cos_sq z
    rw [h0, hz, Complex.I_sq] at this
    norm_num at this
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "e" then z else
    if s = "m" then 2⁻¹ else if s = "n" then 0 else 1
  have hcs : ∀ c ∈ Lp47Elementary.r4103c14Nondeg.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [Lp47Elementary.r4103c14Nondeg, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex,
      env]
  have hc : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.cos (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp [hz])
  have hs : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.sin (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simpa using hsin)
  have hb : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.I * FnC.sec (z + v) ∈ Complex.slitPlane := by
    have hcont : ContinuousAt (fun v => Complex.I * (1 / Complex.cos (z + v))) 0 :=
      continuousAt_const.mul (continuousAt_const.div (by fun_prop) (by simp [hz]))
    exact hcont.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp [hz]))
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp47Elementary.r4103c14Nondeg.body := by
    simp [Lp47Elementary.r4103c14Nondeg, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      Function.update]
    exact ⟨⟨hc, hb.mono fun _ h => Or.inl h⟩, hs, hs.mono fun _ h => Or.inr
      ⟨by simpa [FnC.csc] using h,
      0, by simp⟩⟩
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp47Elementary.r4103c14Nondeg, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
    Function.update, hz] at hI
  obtain ⟨k, hk⟩ := hI.1.resolve_left (by simp [Complex.mem_slitPlane_iff])
  exact half_complex (-k) (by push_cast; rw [← hk]; ring)

end OSR.Rubi.Section4_1_1
