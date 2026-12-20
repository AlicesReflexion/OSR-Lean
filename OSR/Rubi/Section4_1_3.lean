module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp39Elementary
public import OSR.Handoff.Lp40Elementary
public import OSR.Handoff.ReauthProposals
public import OSR.IntegrationNum1.Sine
public import OSR.IntegrationRec173
public import OSR.IntegrationRec174
public import OSR.IntegrationRec175
public import OSR.IntegrationRec177
public import OSR.IntegrationRec178
public import OSR.IntegrationRec190
public import OSR.IntegrationRec191
public import OSR.IntegrationRec192
public import OSR.IntegrationRec193

@[expose] public section

/-! # RUBI §§4.1.3 and 4.1.4: powers of `a + b sin` times polynomials in the sine

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. Rubi
  4.16.1 numbers. -/

namespace OSR.Rubi.Section4_1_3

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] IntegrationRec173.rubi4131r21
  IntegrationRec173.rubi4131r37
  IntegrationRec173.rubi4131r9
  IntegrationRec173.rubi4141r7
  IntegrationRec173.rubi4142r13
  IntegrationRec173.rubi4142r35
  IntegrationRec173.rubi4142r4
  IntegrationRec174.rubi4131r6
  IntegrationRec174.rubi4141r1
  IntegrationRec174.rubi4141r10
  IntegrationRec174.rubi4141r13
  IntegrationRec174.rubi4141r6
  IntegrationRec174.rubi4142r20
  IntegrationRec174.rubi4142r3
  IntegrationRec175.rubi4131r24
  IntegrationRec175.rubi4131r5
  IntegrationRec175.rubi4141r11
  IntegrationRec175.rubi4141r12
  IntegrationRec175.rubi4141r2
  IntegrationRec175.rubi4142r1
  IntegrationRec175.rubi4142r14
  IntegrationRec175.rubi4142r19
  IntegrationRec175.rubi4142r2
  IntegrationRec175.rubi4142r36
  IntegrationRec177.rubi4131r34
  IntegrationRec178.rubi4131r23
  IntegrationRec178.rubi4141r3
  IntegrationRec190.rubi4141r15
  IntegrationRec190.rubi4142r17
  IntegrationRec190.rubi4142r18
  IntegrationRec190.rubi4142r6
  IntegrationRec191.rubi4141r14
  IntegrationRec191.rubi4141r5
  IntegrationRec191.rubi4142r11
  IntegrationRec191.rubi4142r12
  IntegrationRec191.rubi4142r5
  IntegrationRec192.rubi4131r18
  IntegrationRec192.rubi4131r19
  IntegrationRec192.rubi4142r15
  IntegrationRec192.rubi4142r16
  IntegrationRec193.rubi4142r7

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem real_trig : (∀ z, HasDerivAt Interp.real.sin (Interp.real.cos z) z) ∧
    (∀ z, HasDerivAt Interp.real.cos (-Interp.real.sin z) z) ∧
      ∀ z, Interp.real.sin z ^ 2 + Interp.real.cos z ^ 2 = 1 :=
  ⟨Real.hasDerivAt_sin, Real.hasDerivAt_cos, Real.sin_sq_add_cos_sq⟩

private theorem complex_trig : (∀ z, HasDerivAt Interp.complex.sin (Interp.complex.cos z) z) ∧
    (∀ z, HasDerivAt Interp.complex.cos (-Interp.complex.sin z) z) ∧
      ∀ z, Interp.complex.sin z ^ 2 + Interp.complex.cos z ^ 2 = 1 :=
  ⟨Complex.hasDerivAt_sin, Complex.hasDerivAt_cos, Complex.sin_sq_add_cos_sq⟩

private theorem hasDerivAt_sin {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) (a b t : 𝕜) :
    HasDerivAt (fun v => I.sin (a + b * v)) (I.cos (a + b * t) * b) t :=
  (trig.1 _).comp t ((((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b))

private theorem hasDerivAt_cos {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) (a b t : 𝕜) :
    HasDerivAt (fun v => I.cos (a + b * v)) (-I.sin (a + b * t) * b) t :=
  (trig.2.1 _).comp t ((((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b))

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.3.1 #3: rewriting as another integral. -/
private theorem r4131c3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" Lp39Elementary.r4131c3.conditions Lp39Elementary.r4131c3.body
      Lp39Elementary.r4131c3.result Lp39Elementary.r4131c3.integrals := by
  intro env hcs t hF
  simp [Lp39Elementary.r4131c3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two] at *
  have hb1 := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hb10
  grind

theorem r4131c3_holdsF_real : Lp39Elementary.r4131c3.HoldsF .real :=
  r4131c3_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem r4131c3_holdsF_complex : Lp39Elementary.r4131c3.HoldsF .complex :=
  r4131c3_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.3.1 #5: closed form. -/
private theorem rubi4131r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi4131r5Nondeg.conditions
      IntegrationNum1.rubi4131r5Nondeg.body
      IntegrationNum1.rubi4131r5Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4131r5Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, he2, he3, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : m + n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he2)
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hb10 hb20
    grind

theorem rubi4131r5Nondeg_holdsF_real : IntegrationNum1.rubi4131r5Nondeg.HoldsF .real :=
  rubi4131r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4131r5Nondeg_holdsF_complex : IntegrationNum1.rubi4131r5Nondeg.HoldsF .complex :=
  rubi4131r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

omit [CharZero 𝕜] in
/-- 4.1.3.1 #6: splitting into two integrals. -/
private theorem rubi4131r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4131r6Nondeg.conditions
      IntegrationNum1.rubi4131r6Nondeg.body
      IntegrationNum1.rubi4131r6Nondeg.result IntegrationNum1.rubi4131r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4131r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "A" = A, env "B" = B at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hd⟩ := hcs
  obtain ⟨hb1, hb2⟩ := hF
  refine ⟨⟨⟨hb1, hb2.mono fun x h => K.defined_add_one h⟩, hb1, hb2⟩, fun Φ h1 h2 =>
    ⟨Or.inl hd, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ (K.ne_zero _ _ hb2.self_of_nhds)]
  field_simp
  ring

theorem rubi4131r6Nondeg_holdsF_real : IntegrationNum1.rubi4131r6Nondeg.HoldsF .real :=
  rubi4131r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4131r6Nondeg_holdsF_complex : IntegrationNum1.rubi4131r6Nondeg.HoldsF .complex :=
  rubi4131r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 4.1.3.1 #9: closed form. -/
private theorem rubi4131r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi4131r9Nondeg.conditions
      IntegrationNum1.rubi4131r9Nondeg.body
      IntegrationNum1.rubi4131r9Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4131r9Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, he2, he3, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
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
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
    grind

theorem rubi4131r9Nondeg_holdsF_real : IntegrationNum1.rubi4131r9Nondeg.HoldsF .real :=
  rubi4131r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4131r9Nondeg_holdsF_complex : IntegrationNum1.rubi4131r9Nondeg.HoldsF .complex :=
  rubi4131r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.3.1 #18: lowering `n` by 1. -/
private theorem rubi4131r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4131r18Nondeg.conditions
      IntegrationNum1.rubi4131r18Nondeg.body
      IntegrationNum1.rubi4131r18Nondeg.result IntegrationNum1.rubi4131r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4131r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, -, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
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
  generalize hw3 : m + n + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
    grind

theorem rubi4131r18Nondeg_holdsF_real : IntegrationNum1.rubi4131r18Nondeg.HoldsF .real :=
  rubi4131r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4131r18Nondeg_holdsF_complex : IntegrationNum1.rubi4131r18Nondeg.HoldsF .complex :=
  rubi4131r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.3.1 #19: raising `n` by 1. -/
private theorem rubi4131r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4131r19Nondeg.conditions
      IntegrationNum1.rubi4131r19Nondeg.body
      IntegrationNum1.rubi4131r19Nondeg.result IntegrationNum1.rubi4131r19Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4131r19Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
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
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind

theorem rubi4131r19Nondeg_holdsF_real : IntegrationNum1.rubi4131r19Nondeg.HoldsF .real :=
  rubi4131r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4131r19Nondeg_holdsF_complex : IntegrationNum1.rubi4131r19Nondeg.HoldsF .complex :=
  rubi4131r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.3.1 #21: splitting into two integrals. -/
private theorem rubi4131r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4131r21Nondeg.conditions
      IntegrationNum1.rubi4131r21Nondeg.body
      IntegrationNum1.rubi4131r21Nondeg.result IntegrationNum1.rubi4131r21Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4131r21Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : m + 2⁻¹ = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hb10 hb20
    grind

theorem rubi4131r21Nondeg_holdsF_real : IntegrationNum1.rubi4131r21Nondeg.HoldsF .real :=
  rubi4131r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4131r21Nondeg_holdsF_complex : IntegrationNum1.rubi4131r21Nondeg.HoldsF .complex :=
  rubi4131r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.3.1 #22: splitting into two integrals. -/
private theorem r4131c22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" Lp40Elementary.r4131c22.conditions Lp40Elementary.r4131c22.body
      Lp40Elementary.r4131c22.result Lp40Elementary.r4131c22.integrals := by
  intro env hcs t hF
  simp [Lp40Elementary.r4131c22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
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
  generalize hw3 : A * b + a * B = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hg1 hb10 hb20
    grind

theorem r4131c22_holdsF_real : Lp40Elementary.r4131c22.HoldsF .real :=
  r4131c22_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem r4131c22_holdsF_complex : Lp40Elementary.r4131c22.HoldsF .complex :=
  r4131c22_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.3.1 #23: raising `n` by 1. -/
private theorem rubi4131r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4131r23Nondeg.conditions
      IntegrationNum1.rubi4131r23Nondeg.body
      IntegrationNum1.rubi4131r23Nondeg.result IntegrationNum1.rubi4131r23Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4131r23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, hn3, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (c + d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : c + d * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hg1 hb10
  grind

theorem rubi4131r23Nondeg_holdsF_real : IntegrationNum1.rubi4131r23Nondeg.HoldsF .real :=
  rubi4131r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4131r23Nondeg_holdsF_complex : IntegrationNum1.rubi4131r23Nondeg.HoldsF .complex :=
  rubi4131r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.3.1 #24: lowering `m` by 2 and raising `n` by 1. -/
private theorem rubi4131r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4131r24Nondeg.conditions
      IntegrationNum1.rubi4131r24Nondeg.body
      IntegrationNum1.rubi4131r24Nondeg.result IntegrationNum1.rubi4131r24Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4131r24Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1m.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10]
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

theorem rubi4131r24Nondeg_holdsF_real : IntegrationNum1.rubi4131r24Nondeg.HoldsF .real :=
  rubi4131r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4131r24Nondeg_holdsF_complex : IntegrationNum1.rubi4131r24Nondeg.HoldsF .complex :=
  rubi4131r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.3.1 #34: raising `m` by 1 and lowering `n` by 1. -/
private theorem rubi4131r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4131r34Nondeg.conditions
      IntegrationNum1.rubi4131r34Nondeg.body
      IntegrationNum1.rubi4131r34Nondeg.result IntegrationNum1.rubi4131r34Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4131r34Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_neg_one _ hb20]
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
  generalize hw4 : m + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hb10 hb20
  grind

theorem rubi4131r34Nondeg_holdsF_real : IntegrationNum1.rubi4131r34Nondeg.HoldsF .real :=
  rubi4131r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4131r34Nondeg_holdsF_complex : IntegrationNum1.rubi4131r34Nondeg.HoldsF .complex :=
  rubi4131r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

omit [CharZero 𝕜] in
/-- 4.1.3.1 #37: splitting into two integrals. -/
private theorem rubi4131r37Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4131r37Nondeg.conditions
      IntegrationNum1.rubi4131r37Nondeg.body
      IntegrationNum1.rubi4131r37Nondeg.result IntegrationNum1.rubi4131r37Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4131r37Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  clear hn1 hn2 hn3 hn4 hb10 hb20
  grind

theorem rubi4131r37Nondeg_holdsF_real : IntegrationNum1.rubi4131r37Nondeg.HoldsF .real :=
  rubi4131r37Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4131r37Nondeg_holdsF_complex : IntegrationNum1.rubi4131r37Nondeg.HoldsF .complex :=
  rubi4131r37Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

omit [CharZero 𝕜] in
/-- 4.1.4.1 #1: raising `m` by 1. -/
private theorem rubi4141r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4141r1Nondeg.conditions
      IntegrationNum1.rubi4141r1Nondeg.body
      IntegrationNum1.rubi4141r1Nondeg.result IntegrationNum1.rubi4141r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4141r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "B" = B, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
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

theorem rubi4141r1Nondeg_holdsF_real : IntegrationNum1.rubi4141r1Nondeg.HoldsF .real :=
  rubi4141r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4141r1Nondeg_holdsF_complex : IntegrationNum1.rubi4141r1Nondeg.HoldsF .complex :=
  rubi4141r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.1 #2: closed form. -/
private theorem rubi4141r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi4141r2Nondeg.conditions
      IntegrationNum1.rubi4141r2Nondeg.body
      IntegrationNum1.rubi4141r2Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4141r2Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v))
    hb1p.self_of_nhds (hs.const_mul _))).mul_const _).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hn2 hn3 hb10
  grind

theorem rubi4141r2Nondeg_holdsF_real : IntegrationNum1.rubi4141r2Nondeg.HoldsF .real :=
  rubi4141r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4141r2Nondeg_holdsF_complex : IntegrationNum1.rubi4141r2Nondeg.HoldsF .complex :=
  rubi4141r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.1 #3: raising `m` by 2. -/
private theorem rubi4141r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4141r3Nondeg.conditions
      IntegrationNum1.rubi4141r3Nondeg.body
      IntegrationNum1.rubi4141r3Nondeg.result IntegrationNum1.rubi4141r3Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4141r3Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v))
    hb1p.self_of_nhds (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hn2 hn3 hg1 hb10
  grind

theorem rubi4141r3Nondeg_holdsF_real : IntegrationNum1.rubi4141r3Nondeg.HoldsF .real :=
  rubi4141r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4141r3Nondeg_holdsF_complex : IntegrationNum1.rubi4141r3Nondeg.HoldsF .complex :=
  rubi4141r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.1 #5: rewriting as another integral. -/
private theorem rubi4141r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4141r5Nondeg.conditions
      IntegrationNum1.rubi4141r5Nondeg.body
      IntegrationNum1.rubi4141r5Nondeg.result IntegrationNum1.rubi4141r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4141r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v))
    hb1p.self_of_nhds (hs.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  generalize hw1 : m + 2 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hn2 hn3 hb10
  grind

theorem rubi4141r5Nondeg_holdsF_real : IntegrationNum1.rubi4141r5Nondeg.HoldsF .real :=
  rubi4141r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4141r5Nondeg_holdsF_complex : IntegrationNum1.rubi4141r5Nondeg.HoldsF .complex :=
  rubi4141r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.1 #6: raising `m` by 1. -/
private theorem rubi4141r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4141r6Nondeg.conditions
      IntegrationNum1.rubi4141r6Nondeg.body
      IntegrationNum1.rubi4141r6Nondeg.result IntegrationNum1.rubi4141r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4141r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hg1 hb10
  grind

theorem rubi4141r6Nondeg_holdsF_real : IntegrationNum1.rubi4141r6Nondeg.HoldsF .real :=
  rubi4141r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4141r6Nondeg_holdsF_complex : IntegrationNum1.rubi4141r6Nondeg.HoldsF .complex :=
  rubi4141r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.1 #7: raising `m` by 1. -/
private theorem rubi4141r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4141r7Nondeg.conditions
      IntegrationNum1.rubi4141r7Nondeg.body
      IntegrationNum1.rubi4141r7Nondeg.result IntegrationNum1.rubi4141r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4141r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hg1 hb10
  grind

theorem rubi4141r7Nondeg_holdsF_real : IntegrationNum1.rubi4141r7Nondeg.HoldsF .real :=
  rubi4141r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4141r7Nondeg_holdsF_complex : IntegrationNum1.rubi4141r7Nondeg.HoldsF .complex :=
  rubi4141r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.1 #10: raising `m` by 1. -/
private theorem rubi4141r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4141r10Nondeg.conditions
      IntegrationNum1.rubi4141r10Nondeg.body
      IntegrationNum1.rubi4141r10Nondeg.result IntegrationNum1.rubi4141r10Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4141r10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, he1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a ^ 2 = 0 := by grind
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

theorem rubi4141r10Nondeg_holdsF_real : IntegrationNum1.rubi4141r10Nondeg.HoldsF .real :=
  rubi4141r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4141r10Nondeg_holdsF_complex : IntegrationNum1.rubi4141r10Nondeg.HoldsF .complex :=
  rubi4141r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.1 #11: raising `m` by 1. -/
private theorem rubi4141r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4141r11Nondeg.conditions
      IntegrationNum1.rubi4141r11Nondeg.body
      IntegrationNum1.rubi4141r11Nondeg.result IntegrationNum1.rubi4141r11Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4141r11Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, he1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a ^ 2 = 0 := by grind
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

theorem rubi4141r11Nondeg_holdsF_real : IntegrationNum1.rubi4141r11Nondeg.HoldsF .real :=
  rubi4141r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4141r11Nondeg_holdsF_complex : IntegrationNum1.rubi4141r11Nondeg.HoldsF .complex :=
  rubi4141r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.1 #12: raising `m` by 1. -/
private theorem rubi4141r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4141r12Nondeg.conditions
      IntegrationNum1.rubi4141r12Nondeg.body
      IntegrationNum1.rubi4141r12Nondeg.result IntegrationNum1.rubi4141r12Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4141r12Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  clear hn1 hn2 hn3 hn4 hn5 hb10
  grind

theorem rubi4141r12Nondeg_holdsF_real : IntegrationNum1.rubi4141r12Nondeg.HoldsF .real :=
  rubi4141r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4141r12Nondeg_holdsF_complex : IntegrationNum1.rubi4141r12Nondeg.HoldsF .complex :=
  rubi4141r12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.1 #13: raising `m` by 1. -/
private theorem rubi4141r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4141r13Nondeg.conditions
      IntegrationNum1.rubi4141r13Nondeg.body
      IntegrationNum1.rubi4141r13Nondeg.result IntegrationNum1.rubi4141r13Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4141r13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  clear hn1 hn2 hn3 hn4 hn5 hb10
  grind

theorem rubi4141r13Nondeg_holdsF_real : IntegrationNum1.rubi4141r13Nondeg.HoldsF .real :=
  rubi4141r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4141r13Nondeg_holdsF_complex : IntegrationNum1.rubi4141r13Nondeg.HoldsF .complex :=
  rubi4141r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.1 #14: rewriting as another integral. -/
private theorem rubi4141r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4141r14Nondeg.conditions
      IntegrationNum1.rubi4141r14Nondeg.body
      IntegrationNum1.rubi4141r14Nondeg.result IntegrationNum1.rubi4141r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4141r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, ⟨hn1, hn2⟩, hn3⟩ := hcs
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
  generalize hw1 : m + 2 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hn2 hn3 hb10
  grind

theorem rubi4141r14Nondeg_holdsF_real : IntegrationNum1.rubi4141r14Nondeg.HoldsF .real :=
  rubi4141r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4141r14Nondeg_holdsF_complex : IntegrationNum1.rubi4141r14Nondeg.HoldsF .complex :=
  rubi4141r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.1 #15: rewriting as another integral. -/
private theorem rubi4141r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4141r15Nondeg.conditions
      IntegrationNum1.rubi4141r15Nondeg.body
      IntegrationNum1.rubi4141r15Nondeg.result IntegrationNum1.rubi4141r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4141r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, ⟨hn1, hn2⟩, hn3⟩ := hcs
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
  generalize hw1 : m + 2 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hn2 hn3 hb10
  grind

theorem rubi4141r15Nondeg_holdsF_real : IntegrationNum1.rubi4141r15Nondeg.HoldsF .real :=
  rubi4141r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4141r15Nondeg_holdsF_complex : IntegrationNum1.rubi4141r15Nondeg.HoldsF .complex :=
  rubi4141r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #1: raising `m` by 1. -/
private theorem rubi4142r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r1Nondeg.conditions
      IntegrationNum1.rubi4142r1Nondeg.body
      IntegrationNum1.rubi4142r1Nondeg.result IntegrationNum1.rubi4142r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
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
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hg1 hb10 hb20
  grind

theorem rubi4142r1Nondeg_holdsF_real : IntegrationNum1.rubi4142r1Nondeg.HoldsF .real :=
  rubi4142r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r1Nondeg_holdsF_complex : IntegrationNum1.rubi4142r1Nondeg.HoldsF .complex :=
  rubi4142r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #2: raising `m` by 1. -/
private theorem rubi4142r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r2Nondeg.conditions
      IntegrationNum1.rubi4142r2Nondeg.body
      IntegrationNum1.rubi4142r2Nondeg.result IntegrationNum1.rubi4142r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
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
  clear hn1 hn2 hg1 hb10 hb20
  grind

theorem rubi4142r2Nondeg_holdsF_real : IntegrationNum1.rubi4142r2Nondeg.HoldsF .real :=
  rubi4142r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r2Nondeg_holdsF_complex : IntegrationNum1.rubi4142r2Nondeg.HoldsF .complex :=
  rubi4142r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #3: raising `m` by 1. -/
private theorem rubi4142r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r3Nondeg.conditions
      IntegrationNum1.rubi4142r3Nondeg.body
      IntegrationNum1.rubi4142r3Nondeg.result IntegrationNum1.rubi4142r3Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r3Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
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
  clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10
  grind

theorem rubi4142r3Nondeg_holdsF_real : IntegrationNum1.rubi4142r3Nondeg.HoldsF .real :=
  rubi4142r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r3Nondeg_holdsF_complex : IntegrationNum1.rubi4142r3Nondeg.HoldsF .complex :=
  rubi4142r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #4: raising `m` by 1. -/
private theorem rubi4142r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r4Nondeg.conditions
      IntegrationNum1.rubi4142r4Nondeg.body
      IntegrationNum1.rubi4142r4Nondeg.result IntegrationNum1.rubi4142r4Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r4Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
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
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10
  grind

theorem rubi4142r4Nondeg_holdsF_real : IntegrationNum1.rubi4142r4Nondeg.HoldsF .real :=
  rubi4142r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r4Nondeg_holdsF_complex : IntegrationNum1.rubi4142r4Nondeg.HoldsF .complex :=
  rubi4142r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #5: rewriting as another integral. -/
private theorem rubi4142r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r5Nondeg.conditions
      IntegrationNum1.rubi4142r5Nondeg.body
      IntegrationNum1.rubi4142r5Nondeg.result IntegrationNum1.rubi4142r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((hc.const_mul _).mul hs).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hb1p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 3 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn1 hn2 hn3 hn4 hn5 hb10
  grind

theorem rubi4142r5Nondeg_holdsF_real : IntegrationNum1.rubi4142r5Nondeg.HoldsF .real :=
  rubi4142r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r5Nondeg_holdsF_complex : IntegrationNum1.rubi4142r5Nondeg.HoldsF .complex :=
  rubi4142r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #6: rewriting as another integral. -/
private theorem rubi4142r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r6Nondeg.conditions
      IntegrationNum1.rubi4142r6Nondeg.body
      IntegrationNum1.rubi4142r6Nondeg.result IntegrationNum1.rubi4142r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((hc.const_mul _).mul hs).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hb1p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 3 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn1 hn2 hn3 hn4 hn5 hb10
  grind

theorem rubi4142r6Nondeg_holdsF_real : IntegrationNum1.rubi4142r6Nondeg.HoldsF .real :=
  rubi4142r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r6Nondeg_holdsF_complex : IntegrationNum1.rubi4142r6Nondeg.HoldsF .complex :=
  rubi4142r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #7: raising `m` by 1. -/
private theorem rubi4142r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r7Nondeg.conditions
      IntegrationNum1.rubi4142r7Nondeg.body
      IntegrationNum1.rubi4142r7Nondeg.result IntegrationNum1.rubi4142r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, he2, -, -, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10]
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
    clear hn2 hn3 hn4 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn2 hn3 hn4 hg1 hb10 hb20
    grind

theorem rubi4142r7Nondeg_holdsF_real : IntegrationNum1.rubi4142r7Nondeg.HoldsF .real :=
  rubi4142r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r7Nondeg_holdsF_complex : IntegrationNum1.rubi4142r7Nondeg.HoldsF .complex :=
  rubi4142r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #11: rewriting as another integral. -/
private theorem rubi4142r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r11Nondeg.conditions
      IntegrationNum1.rubi4142r11Nondeg.body
      IntegrationNum1.rubi4142r11Nondeg.result IntegrationNum1.rubi4142r11Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r11Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, he2, -, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, ⟨hn5, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : m + n + 2 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he2)
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
    grind

theorem rubi4142r11Nondeg_holdsF_real : IntegrationNum1.rubi4142r11Nondeg.HoldsF .real :=
  rubi4142r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r11Nondeg_holdsF_complex : IntegrationNum1.rubi4142r11Nondeg.HoldsF .complex :=
  rubi4142r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #12: rewriting as another integral. -/
private theorem rubi4142r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r12Nondeg.conditions
      IntegrationNum1.rubi4142r12Nondeg.body
      IntegrationNum1.rubi4142r12Nondeg.result IntegrationNum1.rubi4142r12Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r12Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, he2, -, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, ⟨hn5, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : m + n + 2 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he2)
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
    grind

theorem rubi4142r12Nondeg_holdsF_real : IntegrationNum1.rubi4142r12Nondeg.HoldsF .real :=
  rubi4142r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r12Nondeg_holdsF_complex : IntegrationNum1.rubi4142r12Nondeg.HoldsF .complex :=
  rubi4142r12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #13: raising `m` by 1. -/
private theorem rubi4142r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r13Nondeg.conditions
      IntegrationNum1.rubi4142r13Nondeg.body
      IntegrationNum1.rubi4142r13Nondeg.result IntegrationNum1.rubi4142r13Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10]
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
  generalize hw3 : 2 * m + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind

theorem rubi4142r13Nondeg_holdsF_real : IntegrationNum1.rubi4142r13Nondeg.HoldsF .real :=
  rubi4142r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r13Nondeg_holdsF_complex : IntegrationNum1.rubi4142r13Nondeg.HoldsF .complex :=
  rubi4142r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #14: raising `m` by 1. -/
private theorem rubi4142r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r14Nondeg.conditions
      IntegrationNum1.rubi4142r14Nondeg.body
      IntegrationNum1.rubi4142r14Nondeg.result IntegrationNum1.rubi4142r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10]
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
  generalize hw3 : 2 * m + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind

theorem rubi4142r14Nondeg_holdsF_real : IntegrationNum1.rubi4142r14Nondeg.HoldsF .real :=
  rubi4142r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r14Nondeg_holdsF_complex : IntegrationNum1.rubi4142r14Nondeg.HoldsF .complex :=
  rubi4142r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #15: raising `n` by 1. -/
private theorem rubi4142r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r15Nondeg.conditions
      IntegrationNum1.rubi4142r15Nondeg.body
      IntegrationNum1.rubi4142r15Nondeg.result IntegrationNum1.rubi4142r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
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
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind

theorem rubi4142r15Nondeg_holdsF_real : IntegrationNum1.rubi4142r15Nondeg.HoldsF .real :=
  rubi4142r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r15Nondeg_holdsF_complex : IntegrationNum1.rubi4142r15Nondeg.HoldsF .complex :=
  rubi4142r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #16: raising `n` by 1. -/
private theorem rubi4142r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r16Nondeg.conditions
      IntegrationNum1.rubi4142r16Nondeg.body
      IntegrationNum1.rubi4142r16Nondeg.result IntegrationNum1.rubi4142r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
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
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind

theorem rubi4142r16Nondeg_holdsF_real : IntegrationNum1.rubi4142r16Nondeg.HoldsF .real :=
  rubi4142r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r16Nondeg_holdsF_complex : IntegrationNum1.rubi4142r16Nondeg.HoldsF .complex :=
  rubi4142r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #17: rewriting as another integral. -/
private theorem rubi4142r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r17Nondeg.conditions
      IntegrationNum1.rubi4142r17Nondeg.body
      IntegrationNum1.rubi4142r17Nondeg.result IntegrationNum1.rubi4142r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, hn3, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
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
  generalize hw3 : m + n + 2 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind

theorem rubi4142r17Nondeg_holdsF_real : IntegrationNum1.rubi4142r17Nondeg.HoldsF .real :=
  rubi4142r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r17Nondeg_holdsF_complex : IntegrationNum1.rubi4142r17Nondeg.HoldsF .complex :=
  rubi4142r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #18: rewriting as another integral. -/
private theorem rubi4142r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r18Nondeg.conditions
      IntegrationNum1.rubi4142r18Nondeg.body
      IntegrationNum1.rubi4142r18Nondeg.result IntegrationNum1.rubi4142r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, hn3, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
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
  generalize hw3 : m + n + 2 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind

theorem rubi4142r18Nondeg_holdsF_real : IntegrationNum1.rubi4142r18Nondeg.HoldsF .real :=
  rubi4142r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r18Nondeg_holdsF_complex : IntegrationNum1.rubi4142r18Nondeg.HoldsF .complex :=
  rubi4142r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #19: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi4142r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r19Nondeg.conditions
      IntegrationNum1.rubi4142r19Nondeg.body
      IntegrationNum1.rubi4142r19Nondeg.result IntegrationNum1.rubi4142r19Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r19Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10]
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

theorem rubi4142r19Nondeg_holdsF_real : IntegrationNum1.rubi4142r19Nondeg.HoldsF .real :=
  rubi4142r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r19Nondeg_holdsF_complex : IntegrationNum1.rubi4142r19Nondeg.HoldsF .complex :=
  rubi4142r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #20: lowering `m` by 1 and raising `n` by 1. -/
private theorem rubi4142r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r20Nondeg.conditions
      IntegrationNum1.rubi4142r20Nondeg.body
      IntegrationNum1.rubi4142r20Nondeg.result IntegrationNum1.rubi4142r20Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_sin trig e f t
  have hc := hasDerivAt_cos trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10]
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

theorem rubi4142r20Nondeg_holdsF_real : IntegrationNum1.rubi4142r20Nondeg.HoldsF .real :=
  rubi4142r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r20Nondeg_holdsF_complex : IntegrationNum1.rubi4142r20Nondeg.HoldsF .complex :=
  rubi4142r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

omit [CharZero 𝕜] in
/-- 4.1.4.2 #35: splitting into three integrals. -/
private theorem rubi4142r35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r35Nondeg.conditions
      IntegrationNum1.rubi4142r35Nondeg.body
      IntegrationNum1.rubi4142r35Nondeg.result IntegrationNum1.rubi4142r35Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r35Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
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
  clear hn1 hn2 hn3 hn4 hb10 hb20
  grind

theorem rubi4142r35Nondeg_holdsF_real : IntegrationNum1.rubi4142r35Nondeg.HoldsF .real :=
  rubi4142r35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r35Nondeg_holdsF_complex : IntegrationNum1.rubi4142r35Nondeg.HoldsF .complex :=
  rubi4142r35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

/-- 4.1.4.2 #36: splitting into three integrals. -/
private theorem rubi4142r36Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4142r36Nondeg.conditions
      IntegrationNum1.rubi4142r36Nondeg.body
      IntegrationNum1.rubi4142r36Nondeg.result IntegrationNum1.rubi4142r36Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4142r36Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine ((((h1.const_mul _).neg).add (h2.const_mul _)).add (h3.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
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
  clear hn1 hn2 hn3 hg1 hb10 hb20
  grind

theorem rubi4142r36Nondeg_holdsF_real : IntegrationNum1.rubi4142r36Nondeg.HoldsF .real :=
  rubi4142r36Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_trig

theorem rubi4142r36Nondeg_holdsF_complex : IntegrationNum1.rubi4142r36Nondeg.HoldsF .complex :=
  rubi4142r36Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_trig

end OSR.Rubi.Section4_1_3
