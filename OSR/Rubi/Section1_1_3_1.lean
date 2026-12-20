module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp40Algebra
public import OSR.IntegrationNum1.BinomialProducts
public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.IntegrationRec116
public import OSR.IntegrationRec13
public import OSR.IntegrationRec14
public import OSR.IntegrationRec29
public import OSR.IntegrationRec38

@[expose] public section

/-! # RUBI §1.1.3.1, 1.1.3.7, 1.1.3.8, 1.2.2.3, 1.2.3.1, 1.2.3.6 and 1.3.2

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. Rubi
  4.16.1 numbers. -/

namespace OSR.Rubi.Section1_1_3_1

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] IntegrationRec13.rubi1131r3 IntegrationRec14.rubi1223r7
  IntegrationRec14.rubi1223r8
  IntegrationRec29.rubi1231r5 IntegrationRec29.rubi1137r16 IntegrationRec29.rubi1137r17
  IntegrationRec14.rubi132r1 IntegrationRec29.rubi1138r18 IntegrationRec29.rubi1138r19
  IntegrationRec29.rubi1236r3 IntegrationRec29.rubi1236r4

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem real_product (e1 e2 f1 f2 y r : ℝ)
    (h1 : (∃ k, Interp.real.toInt? r = some k) ∨ Interp.real.lt 0 e1)
    (h2 : (∃ k, Interp.real.toInt? r = some k) ∨ Interp.real.lt 0 e2) (_ : e2 * f1 + e1 * f2 = 0)
    (d1 : PowerExt.real.powDefined (e1 + f1 * y) r) (d2 : PowerExt.real.powDefined (e2 + f2 * y) r)
      :
    PowerExt.real.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
      PowerExt.real.pow ((e1 + f1 * y) * (e2 + f2 * y)) r =
        PowerExt.real.pow (e1 + f1 * y) r * PowerExt.real.pow (e2 + f2 * y) r := by
  have n1 := PowerCalc.real.ne_zero _ _ d1
  have n2 := PowerCalc.real.ne_zero _ _ d2
  by_cases hr : ∃ k : ℤ, r = k
  · obtain ⟨k, rfl⟩ := hr
    simp only [PowerCalc.real.pow_int, mul_zpow, and_true]
    exact PowerCalc.real.int_defined _ k (mul_ne_zero n1 n2)
  · have p1 := d1.resolve_right fun h => hr h.2
    have p2 := d2.resolve_right fun h => hr h.2
    exact ⟨Or.inl (mul_pos p1 p2), Real.mul_rpow p1.le p2.le⟩

private theorem complex_product (e1 e2 f1 f2 y r : ℂ)
    (h1 : (∃ k, Interp.complex.toInt? r = some k) ∨ Interp.complex.lt 0 e1)
    (h2 : (∃ k, Interp.complex.toInt? r = some k) ∨ Interp.complex.lt 0 e2)
    (h : e2 * f1 + e1 * f2 = 0)
    (d1 : PowerExt.complex.powDefined (e1 + f1 * y) r)
    (d2 : PowerExt.complex.powDefined (e2 + f2 * y) r) :
    PowerExt.complex.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
      PowerExt.complex.pow ((e1 + f1 * y) * (e2 + f2 * y)) r =
        PowerExt.complex.pow (e1 + f1 * y) r * PowerExt.complex.pow (e2 + f2 * y) r := by
  have n1 := PowerCalc.complex.ne_zero _ _ d1
  have n2 := PowerCalc.complex.ne_zero _ _ d2
  by_cases hr : ∃ k : ℤ, r = k
  · obtain ⟨k, rfl⟩ := hr
    simp only [PowerCalc.complex.pow_int, mul_zpow, and_true]
    exact PowerCalc.complex.int_defined _ k (mul_ne_zero n1 n2)
  have nr : ¬∃ k, Interp.complex.toInt? r = some k := fun ⟨k, hk⟩ =>
    hr ⟨k, (Interp.complex.toInt?_eq _ _).1 hk⟩
  have p1 := d1.resolve_right fun h => hr h.2
  have p2 := d2.resolve_right fun h => hr h.2
  obtain ⟨-, i1, q1⟩ := h1.resolve_left nr
  obtain ⟨-, i2, q2⟩ := h2.resolve_left nr
  simp only [Complex.zero_re] at q1 q2
  generalize hz : e1 + f1 * y = z at *
  generalize hw : e2 + f2 * y = w at *
  -- A positive combination of the two factors is a positive real, so their arguments have
  -- opposite signs and add up without wrapping around.
  have hs : e2 * z + e1 * w = 2 * e1 * e2 := by rw [← hz, ← hw]; linear_combination y * h
  have him : e2.re * z.im + e1.re * w.im = 0 := by
    simpa [i1, i2] using congrArg Complex.im hs
  have a1 := Complex.mem_slitPlane_iff_arg.1 p1
  have a2 := Complex.mem_slitPlane_iff_arg.1 p2
  have hsum : z.arg + w.arg ∈ Set.Ioo (-Real.pi) Real.pi := by
    have b1 := Complex.neg_pi_lt_arg z
    have b2 := Complex.neg_pi_lt_arg w
    have c1 := lt_of_le_of_ne (Complex.arg_le_pi z) a1.1
    have c2 := lt_of_le_of_ne (Complex.arg_le_pi w) a2.1
    rcases le_or_gt 0 z.im with hzi | hzi
    · have hwi : w.im ≤ 0 := by nlinarith [mul_nonneg q2.le hzi]
      have := Complex.arg_nonneg_iff.2 hzi
      rcases hwi.lt_or_eq with hwi | hwi
      · have := Complex.arg_neg_iff.2 hwi
        constructor <;> linarith
      · have hw0 : w.arg = 0 := by
          rw [Complex.arg_eq_zero_iff]
          exact ⟨((Complex.mem_slitPlane_iff.1 p2).resolve_right (by simp [hwi])).le, hwi⟩
        constructor <;> linarith
    · have hwi : 0 ≤ w.im := by nlinarith [mul_neg_of_pos_of_neg q2 hzi]
      have := Complex.arg_neg_iff.2 hzi
      have := Complex.arg_nonneg_iff.2 hwi
      constructor <;> linarith
  have hmem : z.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hsum.1, hsum.2.le⟩
  refine ⟨Or.inl (Complex.mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero n1 n2⟩), ?_⟩
  · rw [Complex.arg_mul n1 n2 hmem]
    exact hsum.2.ne
  · simp only [PowerExt.complex]
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero n1 n2), Complex.cpow_def_of_ne_zero n1,
      Complex.cpow_def_of_ne_zero n2, Complex.log_mul n1 n2 hmem, ← Complex.exp_add]
    ring_nf

private theorem real_combine (u m n : ℝ) (k : ℤ) (hm : PowerExt.real.powDefined u m)
    (hn : PowerExt.real.powDefined u n) : PowerExt.real.powDefined u (m + n * k) ∧
    PowerExt.real.pow u (m + n * k) = PowerExt.real.pow u m * PowerExt.real.pow u n ^ k := by
  by_cases hu : 0 < u
  · exact ⟨Or.inl hu, (Real.rpow_add hu _ _).trans (by rw [Real.rpow_mul_intCast hu.le]; rfl)⟩
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  refine ⟨Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩, ?_⟩
  rw [← Int.cast_mul, ← Int.cast_add]
  simp only [PowerCalc.real.pow_int]
  rw [zpow_add₀ h0, zpow_mul]

private theorem complex_combine (u m n : ℂ) (k : ℤ) (hm : PowerExt.complex.powDefined u m)
    (hn : PowerExt.complex.powDefined u n) : PowerExt.complex.powDefined u (m + n * k) ∧
    PowerExt.complex.pow u (m + n * k) =
      PowerExt.complex.pow u m * PowerExt.complex.pow u n ^ k := by
  refine ⟨?_, (Complex.cpow_add _ _ (PowerCalc.complex.ne_zero _ _ hm)).trans
    (by rw [mul_comm n, Complex.cpow_int_mul]; rfl)⟩
  by_cases hu : u ∈ Complex.slitPlane
  · exact Or.inl hu
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  exact Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- The square of `x^n`. -/
private theorem double {I : Interp 𝕜} {P : PowerExt I}
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    {x n : 𝕜} (h : P.powDefined x n) :
    P.powDefined x (2 * n) ∧ P.pow x (2 * n) = P.pow x n ^ 2 := by
  have := combine x n n 1 h h
  rwa [zpow_one, ← sq, show n + n * ((1 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at this

omit [CharZero 𝕜] in
/-- A trinomial base `a + b v^n + c v^(2 n)`. -/
private theorem hasDerivAt_trinomial {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a b c n t p : 𝕜} (hn : P.powDefined t n) (h2 : P.powDefined t (2 * n))
    (h : P.powDefined (a + b * P.pow t n + c * P.pow t (2 * n)) p) :
    HasDerivAt (fun v => P.pow (a + b * P.pow v n + c * P.pow v (2 * n)) p)
      (p * P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p *
        (b * (n * P.pow t n / t) + c * (2 * n * P.pow t (2 * n) / t)) /
          (a + b * P.pow t n + c * P.pow t (2 * n))) t :=
  K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n + c * P.pow v (2 * n)) h
    ((((K.hasDerivAt_var hn).const_mul b).const_add a).add ((K.hasDerivAt_var h2).const_mul c))

omit [CharZero 𝕜] in
/-- The cube of `x^n`. -/
private theorem triple {I : Interp 𝕜} {P : PowerExt I}
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    {x n : 𝕜} (h : P.powDefined x n) : P.pow x (3 * n) = P.pow x n ^ 3 := by
  have := (combine x n n 2 h h).2
  rw [show n + n * ((2 : ℤ) : 𝕜) = 3 * n by push_cast; ring] at this
  rw [this]
  norm_cast
  ring

/-- 1.1.3.1 #3: the integral of `(a + b x^n)^p` has one term when `1 / n + p + 1 = 0`. -/
private theorem rubi1131r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec38.rubi1131r3Nondeg.conditions
      IntegrationRec38.rubi1131r3Nondeg.body
      IntegrationRec38.rubi1131r3Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec38.rubi1131r3Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hn, h1⟩, ha⟩ := hcs
  obtain ⟨hN, hA⟩ := hF
  have hn0 := K.ne_of_closed_neg_one hn
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, hAi⟩, Or.inl ha⟩, ?_⟩
  refine (((hasDerivAt_id' t).mul (K.hasDerivAt_binomial hN0 hAi.self_of_nhds)).mul_const
    _).congr_deriv ?_
  rw [K.pow_add_one p hA0]
  have h2 : 1 + (p + 1) * n = 0 := by
    have : n * n⁻¹ = 1 := mul_inv_cancel₀ hn0
    linear_combination n * h1 - this
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = X at *
  have key : a + b * X + (p + 1) * b * n * X = a := by linear_combination b * X * h2
  trans U * (a + b * X + (p + 1) * b * n * X) / a
  · generalize a + b * X = z at hA0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi1131r3Nondeg_holdsF_real : IntegrationRec38.rubi1131r3Nondeg.HoldsF .real :=
  rubi1131r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1131r3Nondeg_holdsF_complex : IntegrationRec38.rubi1131r3Nondeg.HoldsF .complex :=
  rubi1131r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #7: `a + b x^2 + c x^4 = (d + e x^2) (a / d + c x^2 / e)` when
`c d^2 - b d e + a e^2 = 0`. -/
private theorem rubi1223r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1223r7Nondeg.conditions
      IntegrationNum1.rubi1223r7Nondeg.body
      IntegrationNum1.rubi1223r7Nondeg.result IntegrationNum1.rubi1223r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1223r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨-, hrel, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hD, hA⟩ := hF
  have eA (x : 𝕜) : a + b * x ^ 2 + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) := by
    field_simp
    linear_combination -x ^ 2 * hrel
  have hA' := hA.mono fun x h => mul_ne_zero_iff.1 (eA x ▸ K.ne_zero _ _ h)
  refine ⟨⟨hD.mono fun x h => add_comm q (k : 𝕜) ▸ K.defined_add_int k h,
    ⟨Or.inl hd, Or.inl he⟩, hA'.mono fun x h => K.int_defined _ k h.2⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [add_comm (k : 𝕜) q, K.pow_add_int _ _ _ hA'.self_of_nhds.1, eA t]
  simp only [K.pow_int, mul_zpow]
  ring

theorem rubi1223r7Nondeg_holdsF_real : IntegrationNum1.rubi1223r7Nondeg.HoldsF .real :=
  rubi1223r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1223r7Nondeg_holdsF_complex : IntegrationNum1.rubi1223r7Nondeg.HoldsF .complex :=
  rubi1223r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #8: the same with `b = 0`. -/
private theorem rubi1223r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1223r8Nondeg.conditions
      IntegrationNum1.rubi1223r8Nondeg.body
      IntegrationNum1.rubi1223r8Nondeg.result IntegrationNum1.rubi1223r8Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1223r8Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hrel, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hD, hA⟩ := hF
  have eA (x : 𝕜) : a + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) := by
    field_simp
    linear_combination -x ^ 2 * hrel
  have hA' := hA.mono fun x h => mul_ne_zero_iff.1 (eA x ▸ K.ne_zero _ _ h)
  refine ⟨⟨hD.mono fun x h => add_comm q (k : 𝕜) ▸ K.defined_add_int k h,
    ⟨Or.inl hd, Or.inl he⟩, hA'.mono fun x h => K.int_defined _ k h.2⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [add_comm (k : 𝕜) q, K.pow_add_int _ _ _ hA'.self_of_nhds.1, eA t]
  simp only [K.pow_int, mul_zpow]
  ring

theorem rubi1223r8Nondeg_holdsF_real : IntegrationNum1.rubi1223r8Nondeg.HoldsF .real :=
  rubi1223r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1223r8Nondeg_holdsF_complex : IntegrationNum1.rubi1223r8Nondeg.HoldsF .complex :=
  rubi1223r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.3.1 #5: raising the exponent of the trinomial. -/
private theorem rubi1231r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1231r5Nondeg.conditions
      IntegrationNum1.rubi1231r5Nondeg.body
      IntegrationNum1.rubi1231r5Nondeg.result IntegrationNum1.rubi1231r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1231r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, -, -, hk, hD⟩ := hcs
  obtain ⟨⟨ha, hn⟩, hp⟩ := id hk
  obtain ⟨⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  have hx2 := (double combine hN0).2
  refine ⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, fun Φ h1 => ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨hk, hD⟩⟩, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).mul (((K.hasDerivAt_var hN0).const_mul
    _).const_add _)).mul (hasDerivAt_trinomial K hN0 hN2.self_of_nhds
      hTi.self_of_nhds)).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hT0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = Y at *
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  generalize hr : b ^ 2 + -(4 * a * c) = s at *
  field_simp
  subst hz hr
  ring

theorem rubi1231r5Nondeg_holdsF_real : IntegrationNum1.rubi1231r5Nondeg.HoldsF .real :=
  rubi1231r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1231r5Nondeg_holdsF_complex : IntegrationNum1.rubi1231r5Nondeg.HoldsF .complex :=
  rubi1231r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.1.3.7 #16: the integral of `(e + f x^n + g x^(2 n)) (a + b x^n)^p (c + d x^n)^p` has one
term. -/
private theorem rubi1137r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1137r16Nondeg.conditions
      IntegrationNum1.rubi1137r16Nondeg.body
      IntegrationNum1.rubi1137r16Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1137r16Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha, hc0⟩ := hcs
  obtain ⟨⟨⟨hN, hN2⟩, -, hA⟩, -, hC⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hN, hAi⟩, hN, hCi⟩, Or.inl ⟨ha, hc0⟩⟩, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul e).mul (K.hasDerivAt_binomial hN0 hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN0 hCi.self_of_nhds)).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0, (double combine hN0).2]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) p = V
  generalize P.pow t n = X at *
  have key : e * ((a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X))) = (a * c) * (e + f * X + g * X ^ 2) := by
    linear_combination -X * h1 - X ^ 2 * h2
  trans U * V * (e * ((a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X)))) / (a * c)
  · generalize a + b * X = z at hA0 ⊢
    generalize c + d * X = w at hC0 ⊢
    field_simp
    ring
  · rw [key]
    field_simp

theorem rubi1137r16Nondeg_holdsF_real : IntegrationNum1.rubi1137r16Nondeg.HoldsF .real :=
  rubi1137r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1137r16Nondeg_holdsF_complex : IntegrationNum1.rubi1137r16Nondeg.HoldsF .complex :=
  rubi1137r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.1.3.7 #17: the same with `f = 0`. -/
private theorem rubi1137r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1137r17Nondeg.conditions
      IntegrationNum1.rubi1137r17Nondeg.body
      IntegrationNum1.rubi1137r17Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1137r17Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha, hc0⟩ := hcs
  obtain ⟨⟨hN2, hN, hA⟩, -, hC⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hN, hAi⟩, hN, hCi⟩, Or.inl ⟨ha, hc0⟩⟩, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul e).mul (K.hasDerivAt_binomial hN0 hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN0 hCi.self_of_nhds)).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0, (double combine hN0).2]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) p = V
  generalize P.pow t n = X at *
  have key : e * ((a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X))) = (a * c) * (e + g * X ^ 2) := by
    linear_combination e * (b * c + a * d) * X * h1 - X ^ 2 * h2
  trans U * V * (e * ((a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X)))) / (a * c)
  · generalize a + b * X = z at hA0 ⊢
    generalize c + d * X = w at hC0 ⊢
    field_simp
    ring
  · rw [key]
    field_simp

theorem rubi1137r17Nondeg_holdsF_real : IntegrationNum1.rubi1137r17Nondeg.HoldsF .real :=
  rubi1137r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1137r17Nondeg_holdsF_complex : IntegrationNum1.rubi1137r17Nondeg.HoldsF .complex :=
  rubi1137r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.1.3.8 #18: the same with a factor `(h x)^m`. -/
private theorem rubi1138r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1138r18Nondeg.conditions
      IntegrationNum1.rubi1138r18Nondeg.body
      IntegrationNum1.rubi1138r18Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1138r18Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨⟨ha, hc0⟩, hh⟩, hm⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hN2⟩, -, hA⟩, -, hC⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hh0 := left_ne_zero_of_mul hX0
  refine ⟨⟨⟨⟨hXi, hN, hAi⟩, hN, hCi⟩, Or.inl ⟨⟨⟨ha, hc0⟩, hh⟩, hm⟩⟩, ?_⟩
  refine (((((K.hasDerivAt_scale hXi.self_of_nhds).const_mul e).mul
    (K.hasDerivAt_binomial hN0 hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN0 hCi.self_of_nhds)).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0, K.pow_add_one m hX0, (double combine hN0).2]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) p = V
  generalize P.pow (h * t) m = W
  generalize P.pow t n = X at *
  have key : e * ((m + 1) * (a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X))) = (a * c * (m + 1)) * (e + f * X + g * X ^ 2) := by
    linear_combination -X * h1 - X ^ 2 * h2
  trans W * U * V * (e * ((m + 1) * (a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X)))) / (a * c * (m + 1))
  · generalize a + b * X = z at hA0 ⊢
    generalize c + d * X = w at hC0 ⊢
    field_simp
    ring
  · rw [key]
    field_simp

theorem rubi1138r18Nondeg_holdsF_real : IntegrationNum1.rubi1138r18Nondeg.HoldsF .real :=
  rubi1138r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1138r18Nondeg_holdsF_complex : IntegrationNum1.rubi1138r18Nondeg.HoldsF .complex :=
  rubi1138r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.1.3.8 #19: the same with `f = 0`. -/
private theorem rubi1138r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1138r19Nondeg.conditions
      IntegrationNum1.rubi1138r19Nondeg.body
      IntegrationNum1.rubi1138r19Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1138r19Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "h" = h, env "m" = m, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨⟨ha, hc0⟩, hh⟩, hm⟩ := hcs
  obtain ⟨⟨⟨hX, hN2⟩, hN, hA⟩, -, hC⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hh0 := left_ne_zero_of_mul hX0
  refine ⟨⟨⟨⟨hXi, hN, hAi⟩, hN, hCi⟩, Or.inl ⟨⟨⟨ha, hc0⟩, hh⟩, hm⟩⟩, ?_⟩
  refine (((((K.hasDerivAt_scale hXi.self_of_nhds).const_mul e).mul
    (K.hasDerivAt_binomial hN0 hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN0 hCi.self_of_nhds)).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0, K.pow_add_one m hX0, (double combine hN0).2]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) p = V
  generalize P.pow (h * t) m = W
  generalize P.pow t n = X at *
  have key : e * ((m + 1) * (a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X))) = (a * c * (m + 1)) * (e + g * X ^ 2) := by
    linear_combination e * (b * c + a * d) * X * h1 - X ^ 2 * h2
  trans W * U * V * (e * ((m + 1) * (a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X)))) / (a * c * (m + 1))
  · generalize a + b * X = z at hA0 ⊢
    generalize c + d * X = w at hC0 ⊢
    field_simp
    ring
  · rw [key]
    field_simp

theorem rubi1138r19Nondeg_holdsF_real : IntegrationNum1.rubi1138r19Nondeg.HoldsF .real :=
  rubi1138r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1138r19Nondeg_holdsF_complex : IntegrationNum1.rubi1138r19Nondeg.HoldsF .complex :=
  rubi1138r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.6 #3: the integral of `(g x)^m (d + e x^n + f x^(2 n)) (a + b x^n + c x^(2 n))^p` has one
term. -/
private theorem rubi1236r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1236r3Nondeg.conditions
      IntegrationNum1.rubi1236r3Nondeg.body
      IntegrationNum1.rubi1236r3Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1236r3Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨ha, hg⟩, hm⟩ := hcs
  obtain ⟨⟨hX, hN, hN2⟩, -, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨⟨ha, hg⟩, hm⟩⟩, ?_⟩
  refine ((((K.hasDerivAt_scale hXi.self_of_nhds).const_mul d).mul (hasDerivAt_trinomial K hN0
    hN2.self_of_nhds hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hT0, K.pow_add_one m hX0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  generalize P.pow (g * t) m = W
  rw [(double combine hN0).2] at hT0 ⊢
  generalize P.pow t n = X at *
  have key : d * ((m + 1) * (a + b * X + c * X ^ 2) + (p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2))) = a * (m + 1) * (d + e * X + f * X ^ 2) := by
    linear_combination -X * h1 - X ^ 2 * h2
  trans W * U * (d * ((m + 1) * (a + b * X + c * X ^ 2) + (p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2)))) / (a * (m + 1))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi1236r3Nondeg_holdsF_real : IntegrationNum1.rubi1236r3Nondeg.HoldsF .real :=
  rubi1236r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1236r3Nondeg_holdsF_complex : IntegrationNum1.rubi1236r3Nondeg.HoldsF .complex :=
  rubi1236r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.6 #4: the same with `e = 0`. -/
private theorem rubi1236r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1236r4Nondeg.conditions
      IntegrationNum1.rubi1236r4Nondeg.body
      IntegrationNum1.rubi1236r4Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1236r4Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨ha, hg⟩, hm⟩ := hcs
  obtain ⟨⟨hX, -⟩, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨⟨ha, hg⟩, hm⟩⟩, ?_⟩
  refine ((((K.hasDerivAt_scale hXi.self_of_nhds).const_mul d).mul (hasDerivAt_trinomial K hN0
    hN2.self_of_nhds hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hT0, K.pow_add_one m hX0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  generalize P.pow (g * t) m = W
  rw [(double combine hN0).2] at hT0 ⊢
  generalize P.pow t n = X at *
  have key : d * ((m + 1) * (a + b * X + c * X ^ 2) + (p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2))) = a * (m + 1) * (d + f * X ^ 2) := by
    linear_combination (b * d * X + 2 * c * d * X ^ 2) * h1 - (m + 1) * X ^ 2 * h2
  trans W * U * (d * ((m + 1) * (a + b * X + c * X ^ 2) + (p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2)))) / (a * (m + 1))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi1236r4Nondeg_holdsF_real : IntegrationNum1.rubi1236r4Nondeg.HoldsF .real :=
  rubi1236r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1236r4Nondeg_holdsF_complex : IntegrationNum1.rubi1236r4Nondeg.HoldsF .complex :=
  rubi1236r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

/-- 1.3.2 #1: `27 a^2 (a + b x + d x^3) = (3 a - b x) (3 a + 2 b x)^2` when `4 b^3 + 27 a^2 d = 0`.
  -/
private theorem rubi132r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec116.rubi132r1Nondeg.conditions
      IntegrationRec116.rubi132r1Nondeg.body
      IntegrationRec116.rubi132r1Nondeg.result IntegrationRec116.rubi132r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec116.rubi132r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hrel, ⟨k, hk⟩, ⟨h3, h2⟩, hp3, hpa⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hX, hA⟩ := hF
  have ha := K.ne_zero _ _ h2
  have e2 : 2 * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have e5 : 3 * (k : 𝕜) = ((3 * k : ℤ) : 𝕜) := by push_cast; ring
  have eA (x : 𝕜) : 27 * a ^ 2 * (a + b * x + d * x ^ 3) =
      (3 * a + -(b * x)) * (3 * a + 2 * b * x) ^ 2 := by
    linear_combination x ^ 3 * hrel
  have h27 : (27 * a ^ 2 : 𝕜) ≠ 0 := by simp [ha]
  have hA' := hA.mono fun x h => mul_ne_zero_iff.1 (eA x ▸ mul_ne_zero h27 (K.ne_zero _ _ h))
  refine ⟨⟨⟨hX, hA'.mono fun x h => K.int_defined _ k h.1⟩, hA'.mono fun x h =>
    e2 ▸ K.int_defined _ _ (pow_ne_zero_iff two_ne_zero |>.1 h.2)⟩, fun Φ h1 =>
      ⟨⟨⟨h3, h2⟩, Or.inl ⟨hp3, hpa⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [e2, e5] at *
  simp only [K.pow_int] at *
  have h6 := congrArg (· ^ k) (eA t)
  have h7 (z : 𝕜) : z ^ (2 * k) = (z ^ 2) ^ k := by rw [zpow_mul]; norm_cast
  have h8 : (3 : 𝕜) ^ (3 * k) = 27 ^ k := by rw [zpow_mul]; norm_num
  simp only [mul_zpow] at h6
  rw [h7, h8] at *
  rw [h7]
  generalize (3 * a + -(b * t)) ^ k = A at h6 ⊢
  generalize ((3 * a + 2 * b * t) ^ 2) ^ k = B at h6 ⊢
  generalize (a + b * t + d * t ^ 3) ^ k = C at h6 ⊢
  field_simp
  linear_combination -P.pow (e + f * t) m * h6

theorem rubi132r1Nondeg_holdsF_real : IntegrationRec116.rubi132r1Nondeg.HoldsF .real :=
  rubi132r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi132r1Nondeg_holdsF_complex : IntegrationRec116.rubi132r1Nondeg.HoldsF .complex :=
  rubi132r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.1 #47: `(a1 + b1 x^n)^p (a2 + b2 x^n)^p = (a1 a2 + b1 b2 x^(2 n))^p` when
`a2 b1 + a1 b2 = 0`. -/
private theorem r1131c47_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" Lp40Algebra.r1131c47.conditions Lp40Algebra.r1131c47.body
      Lp40Algebra.r1131c47.result Lp40Algebra.r1131c47.integrals := by
  intro env hcs t hF
  simp [Lp40Algebra.r1131c47, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "n" = n, env "p" = p
    at *
  obtain ⟨hr, h1, h2⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have hd (x : 𝕜) (h : P.powDefined x n) := double combine h
  have e1 (y : 𝕜) : (a1 + b1 * y) * (a2 + b2 * y) = a1 * a2 + b1 * b2 * y ^ 2 := by
    linear_combination y * hr
  have hp (x : 𝕜) (h3 : P.powDefined (a1 + b1 * P.pow x n) p)
      (h4 : P.powDefined (a2 + b2 * P.pow x n) p) := product a1 a2 b1 b2 (P.pow x n) p h1 h2 hr h3
        h4
  simp only [e1] at hp
  refine ⟨⟨hN.mono fun x h => (hd x h).1, ((hN.and hA).and hC).mono fun x h => ?_⟩, fun Φ h3 => ?_⟩
  · rw [(hd x h.1.1).2]
    exact (hp x h.1.2 h.2).1
  · convert h3 using 1
    rw [(hd t hN.self_of_nhds).2]
    exact (hp t hA.self_of_nhds hC.self_of_nhds).2.symm

theorem r1131c47_holdsF_real : Lp40Algebra.r1131c47.HoldsF .real :=
  r1131c47_holdsF Interp.real PowerExt.real PowerCalc.real real_combine real_product

theorem r1131c47_holdsF_complex : Lp40Algebra.r1131c47.HoldsF .complex :=
  r1131c47_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine complex_product

omit [CharZero 𝕜] in
/-- 1.1.3.1 #56: the substitution `u = 1 / x`. -/
private theorem r1131c56_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp40Algebra.r1131c56.conditions Lp40Algebra.r1131c56.body
      Lp40Algebra.r1131c56.result Lp40Algebra.r1131c56.integrals Lp40Algebra.r1131c56.substs := by
  intro env hcs t hF
  simp [Lp40Algebra.r1131c56, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hX, hD⟩, hA⟩ := hF
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have e1 (x : 𝕜) : P.pow x (-(k : 𝕜)) = P.pow x⁻¹ k := by
    rw [← Int.cast_neg, K.pow_int, K.pow_int, zpow_neg, inv_zpow]
  have hi {q : 𝕜 → Prop} (h : ∀ᶠ x in 𝓝 t, q x) : ∀ᶠ x in 𝓝 t⁻¹, q x⁻¹ :=
    (continuousAt_inv₀ (inv_ne_zero ht)).eventually (by rwa [inv_inv])
  have h0 : ∀ᶠ x in 𝓝 t⁻¹, x ≠ 0 := eventually_ne_nhds (inv_ne_zero ht)
  refine ⟨⟨(eventually_ne_nhds ht).mono fun v h => Or.inl h, ⟨⟨h0.mono fun x h => ?_,
    (hi hD).mono fun x h => ?_⟩, (hi hA).mono fun x h => ?_⟩,
      h0.mono fun x h => Or.inl (pow_ne_zero 2 h)⟩, fun Φ h1 => ?_⟩
  · exact_mod_cast K.int_defined x (-k) h
  · rwa [e1]
  · rwa [e1]
  · refine (h1.comp t (hasDerivAt_inv ht)).neg.congr_deriv ?_
    rw [e1, inv_inv]
    field_simp

theorem r1131c56_holdsF_real : Lp40Algebra.r1131c56.HoldsF .real :=
  r1131c56_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1131c56_holdsF_complex : Lp40Algebra.r1131c56.HoldsF .complex :=
  r1131c56_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end OSR.Rubi.Section1_1_3_1
