module

public import OSR.FractionalPower.Toolkit
public import OSR.Integration

@[expose] public section

/-!
# Fractional powers: products of three affine powers

Recurrences for `(a + b x)^m (c + d x)^n (e + f x)^p` (RUBI 1.1.1.3) and its first-power
specialization: each residual integral stands for any local primitive.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi_1_1_1_3_r24_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1113r24Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1113r24Nondeg.conditions IntegrationNum1.rubi1113r24Nondeg.body
      IntegrationNum1.rubi1113r24Nondeg.result IntegrationNum1.rubi1113r24Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1113r24Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb, hm⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds; have hE0 := hE.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0; have hEn := K.ne_zero _ _ hE0
  refine ⟨⟨⟨hA.mono fun v hv => K.defined_add_one hv, hC.mono fun v hv => K.defined_add_neg_one hv⟩,
    hE.mono fun v hv => K.defined_add_neg_one hv⟩, fun Φ hΦ => ⟨⟨⟨⟨hA.mono fun v hv => K.defined_add_one hv,
    hC⟩, hE⟩, Or.inl ⟨hb, hm⟩⟩, ?_⟩⟩
  convert ((((K.hasDerivAt_affine1 (K.defined_add_one hA0)).mul (K.hasDerivAt_affine1 hC0)).mul
    (K.hasDerivAt_affine1 hE0)).mul_const (P.pow (b * (m + 1)) (-1))).add
    ((hΦ.const_mul (P.pow (b * (m + 1)) (-1))).neg) using 1
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one m hAn, K.pow_eq_sub_one_mul n hCn, K.pow_eq_sub_one_mul p hEn]
  have hi := K.mul_pow_neg_one (mul_ne_zero hb hm)
  generalize P.pow (b * (m + 1)) (-1) = Di at hi ⊢
  generalize P.pow (a + b * t) m = X, P.pow (c + d * t) (n - 1) = Y, P.pow (e + f * t) (p - 1) = Z
  linear_combination (-(X * (Y * (c + d * t)) * (Z * (e + f * t)))) * hi

theorem rubi1113r24Nondeg_real : OSR.IntegrationNum1.rubi1113r24Nondeg.HoldsF .real :=
  rubi1113r24Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r24Nondeg_complex : OSR.IntegrationNum1.rubi1113r24Nondeg.HoldsF .complex :=
  rubi1113r24Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.rubi_1_1_1_3_r25_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1113r25Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationNum1.rubi1113r25Nondeg.conditions OSR.IntegrationNum1.rubi1113r25Nondeg.body
      OSR.IntegrationNum1.rubi1113r25Nondeg.result OSR.IntegrationNum1.rubi1113r25Nondeg.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationNum1.rubi1113r25Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hb, hD⟩, hm⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds; have hE0 := hE.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0; have hEn := K.ne_zero _ _ hE0
  refine ⟨⟨⟨hA.mono fun v hv => K.defined_add_one hv, hC.mono fun v hv => K.defined_add_neg_two hv⟩,
    hE⟩, fun Φ hΦ => ⟨⟨⟨⟨hA.mono fun v hv => K.defined_add_one hv, hC.mono fun v hv => K.defined_add_neg_one hv⟩,
      hE.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨hb, hD⟩, hm⟩⟩, ?_⟩⟩
  convert (((((K.hasDerivAt_affine1 (K.defined_add_one hA0)).const_mul (b * c + -(a * d))).mul
    (K.hasDerivAt_affine1 (K.defined_add_neg_one hC0))).mul
    (K.hasDerivAt_affine1 (K.defined_add_one hE0))).mul_const
    (P.pow (b * (b * e + -(a * f)) * (m + 1)) (-1))).add
    ((hΦ.const_mul (P.pow (b * (b * e + -(a * f)) * (m + 1)) (-1)))) using 1
  have hi := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hb hD) hm)
  generalize P.pow (b * (b * e + -(a * f)) * (m + 1)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg, sub_sub, one_add_one_eq_two]
  rw [K.pow_add_one m hAn, K.pow_eq_sub_two_mul n hCn, K.pow_add_one p hEn,
    show P.pow (c + d * t) (n - 1) = P.pow (c + d * t) (n - 2) * (c + d * t) by
      rw [← K.pow_add_one _ hCn]; ring_nf]
  generalize P.pow (a + b * t) m = X, P.pow (c + d * t) (n - 2) = Y, P.pow (e + f * t) p = Z
  linear_combination (-(X * (Y * (c + d * t) ^ 2) * Z)) * hi

theorem rubi1113r25Nondeg_real : OSR.IntegrationNum1.rubi1113r25Nondeg.HoldsF .real :=
  rubi1113r25Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r25Nondeg_complex : OSR.IntegrationNum1.rubi1113r25Nondeg.HoldsF .complex :=
  rubi1113r25Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.rubi_1_1_1_3_r26_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1113r26Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationNum1.rubi1113r26Nondeg.conditions OSR.IntegrationNum1.rubi1113r26Nondeg.body
      OSR.IntegrationNum1.rubi1113r26Nondeg.result OSR.IntegrationNum1.rubi1113r26Nondeg.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationNum1.rubi1113r26Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hm, hD⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds; have hE0 := hE.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0; have hEn := K.ne_zero _ _ hE0
  refine ⟨⟨⟨hA.mono fun v hv => K.defined_add_one hv, hC.mono fun v hv => K.defined_add_neg_one hv⟩,
    hE⟩, fun Φ hΦ => ⟨⟨⟨⟨hA.mono fun v hv => K.defined_add_one hv,
    hC⟩, hE.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨hm, hD⟩⟩, ?_⟩⟩
  convert ((((K.hasDerivAt_affine1 (K.defined_add_one hA0)).mul (K.hasDerivAt_affine1 hC0)).mul
    (K.hasDerivAt_affine1 (K.defined_add_one hE0))).mul_const (P.pow ((m + 1) * (b * e + -(a * f))) (-1))).add
    ((hΦ.const_mul (P.pow ((m + 1) * (b * e + -(a * f))) (-1))).neg) using 1
  have hi := K.mul_pow_neg_one (mul_ne_zero hm hD)
  generalize P.pow ((m + 1) * (b * e + -(a * f))) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one m hAn, K.pow_eq_sub_one_mul n hCn, K.pow_add_one p hEn]
  generalize P.pow (a + b * t) m = X, P.pow (c + d * t) (n - 1) = Y, P.pow (e + f * t) p = Z
  linear_combination (-(X * (Y * (c + d * t)) * Z)) * hi

theorem rubi1113r26Nondeg_real : OSR.IntegrationNum1.rubi1113r26Nondeg.HoldsF .real :=
  rubi1113r26Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r26Nondeg_complex : OSR.IntegrationNum1.rubi1113r26Nondeg.HoldsF .complex :=
  rubi1113r26Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.rubi_1_1_1_3_r27_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1113r27Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationNum1.rubi1113r27Nondeg.conditions OSR.IntegrationNum1.rubi1113r27Nondeg.body
      OSR.IntegrationNum1.rubi1113r27Nondeg.result OSR.IntegrationNum1.rubi1113r27Nondeg.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationNum1.rubi1113r27Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, -, ⟨hd, hf⟩, hs⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds; have hE0 := hE.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0; have hEn := K.ne_zero _ _ hE0
  refine ⟨⟨⟨hA.mono fun v hv => K.defined_add_neg_two hv, hC⟩, hE⟩,
    fun Φ hΦ => ⟨⟨⟨⟨hA.mono fun v hv => K.defined_add_neg_one hv, hC.mono fun v hv => K.defined_add_one hv⟩,
      hE.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨hd, hf⟩, hs⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hd hf) hs)
  convert (((((K.hasDerivAt_affine1 (K.defined_add_neg_one hA0)).const_mul b).mul
    (K.hasDerivAt_affine1 (K.defined_add_one hC0))).mul
    (K.hasDerivAt_affine1 (K.defined_add_one hE0))).mul_const (P.pow (d * f * (m + n + p + 1)) (-1))).add
    (hΦ.const_mul (P.pow (d * f * (m + n + p + 1)) (-1))) using 1
  generalize P.pow (d * f * (m + n + p + 1)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg, sub_sub, one_add_one_eq_two]
  rw [K.pow_shift hAn (m - 1) (m - 2) 1 (by push_cast; ring), K.pow_shift hAn m (m - 2) 2 (by push_cast; ring),
    K.pow_add_one n hCn, K.pow_add_one p hEn, K.pow_two]
  generalize P.pow (a + b * t) (m - 2) = X, P.pow (c + d * t) n = Y, P.pow (e + f * t) p = Z
  linear_combination (-(X * (a + b * t) ^ 2 * Y * Z)) * hi

theorem rubi1113r27Nondeg_real : OSR.IntegrationNum1.rubi1113r27Nondeg.HoldsF .real :=
  rubi1113r27Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r27Nondeg_complex : OSR.IntegrationNum1.rubi1113r27Nondeg.HoldsF .complex :=
  rubi1113r27Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.rubi_1_1_1_3_r28_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1113r28Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationNum1.rubi1113r28Nondeg.conditions OSR.IntegrationNum1.rubi1113r28Nondeg.body
      OSR.IntegrationNum1.rubi1113r28Nondeg.result OSR.IntegrationNum1.rubi1113r28Nondeg.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationNum1.rubi1113r28Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hf, hs⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds; have hE0 := hE.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0; have hEn := K.ne_zero _ _ hE0
  refine ⟨⟨⟨hA.mono fun v hv => K.defined_add_neg_one hv, hC.mono fun v hv => K.defined_add_neg_one hv⟩,
    hE⟩, fun Φ hΦ => ⟨⟨⟨⟨hA, hC⟩, hE.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨hf, hs⟩⟩, ?_⟩⟩
  convert ((((K.hasDerivAt_affine1 hA0).mul (K.hasDerivAt_affine1 hC0)).mul
    (K.hasDerivAt_affine1 (K.defined_add_one hE0))).mul_const (P.pow (f * (m + n + p + 1)) (-1))).add
    ((hΦ.const_mul (P.pow (f * (m + n + p + 1)) (-1))).neg) using 1
  have hi := K.mul_pow_neg_one (mul_ne_zero hf hs)
  generalize P.pow (f * (m + n + p + 1)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_eq_sub_one_mul m hAn, K.pow_eq_sub_one_mul n hCn, K.pow_add_one p hEn]
  generalize P.pow (a + b * t) (m - 1) = X, P.pow (c + d * t) (n - 1) = Y, P.pow (e + f * t) p = Z
  linear_combination (-(X * (a + b * t) * (Y * (c + d * t)) * Z)) * hi

theorem rubi1113r28Nondeg_real : OSR.IntegrationNum1.rubi1113r28Nondeg.HoldsF .real :=
  rubi1113r28Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r28Nondeg_complex : OSR.IntegrationNum1.rubi1113r28Nondeg.HoldsF .complex :=
  rubi1113r28Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.rubi_1_1_1_3_r30_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1113r30Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationNum1.rubi1113r30Nondeg.conditions OSR.IntegrationNum1.rubi1113r30Nondeg.body
      OSR.IntegrationNum1.rubi1113r30Nondeg.result OSR.IntegrationNum1.rubi1113r30Nondeg.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationNum1.rubi1113r30Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, -, -, -, -, ⟨hm, hbc⟩, hbe⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds; have hE0 := hE.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0; have hEn := K.ne_zero _ _ hE0
  refine ⟨⟨⟨hA.mono fun v hv => K.defined_add_one hv, hC⟩, hE⟩,
    fun Φ hΦ => ⟨⟨⟨⟨hA.mono fun v hv => K.defined_add_one hv, hC.mono fun v hv => K.defined_add_one hv⟩,
      hE.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨hm, hbc⟩, hbe⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hm hbc) hbe)
  convert (((((K.hasDerivAt_affine1 (K.defined_add_one hA0)).const_mul b).mul
    (K.hasDerivAt_affine1 (K.defined_add_one hC0))).mul
    (K.hasDerivAt_affine1 (K.defined_add_one hE0))).mul_const
      (P.pow ((m + 1) * (b * c + -(a * d)) * (b * e + -(a * f))) (-1))).add
    (hΦ.const_mul (P.pow ((m + 1) * (b * c + -(a * d)) * (b * e + -(a * f))) (-1))) using 1
  generalize P.pow ((m + 1) * (b * c + -(a * d)) * (b * e + -(a * f))) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one m hAn, K.pow_add_one n hCn, K.pow_add_one p hEn]
  generalize P.pow (a + b * t) m = X, P.pow (c + d * t) n = Y, P.pow (e + f * t) p = Z
  linear_combination (-(X * Y * Z)) * hi

theorem rubi1113r30Nondeg_real : OSR.IntegrationNum1.rubi1113r30Nondeg.HoldsF .real :=
  rubi1113r30Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r30Nondeg_complex : OSR.IntegrationNum1.rubi1113r30Nondeg.HoldsF .complex :=
  rubi1113r30Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.linear_times_two_powers_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem linTwoPowNondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationRec93.linTwoPowNondeg.conditions OSR.IntegrationRec93.linTwoPowNondeg.body
      OSR.IntegrationRec93.linTwoPowNondeg.result OSR.IntegrationRec93.linTwoPowNondeg.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationRec93.linTwoPowNondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨hd, hf⟩, hs⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  have hC0 := hC.self_of_nhds; have hE0 := hE.self_of_nhds
  have hCn := K.ne_zero _ _ hC0; have hEn := K.ne_zero _ _ hE0
  refine ⟨⟨hC, hE⟩, fun Φ hΦ => ⟨⟨⟨hC.mono fun v hv => K.defined_add_one hv,
      hE.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨hd, hf⟩, hs⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hd hf) hs)
  convert ((((K.hasDerivAt_affine1 (K.defined_add_one hC0)).const_mul b).mul
    (K.hasDerivAt_affine1 (K.defined_add_one hE0))).mul_const (P.pow (d * f * (n + p + 2)) (-1))).add
    (hΦ.const_mul ((a * d * f * (n + p + 2) + -(b * (d * e * (n + 1) + c * f * (p + 1)))) *
      P.pow (d * f * (n + p + 2)) (-1))) using 1
  generalize P.pow (d * f * (n + p + 2)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one n hCn, K.pow_add_one p hEn]
  generalize P.pow (c + d * t) n = Y, P.pow (e + f * t) p = Z
  linear_combination (-((a + b * t) * Y * Z)) * hi

theorem linTwoPowNondeg_real : OSR.IntegrationRec93.linTwoPowNondeg.HoldsF .real :=
  linTwoPowNondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem linTwoPowNondeg_complex : OSR.IntegrationRec93.linTwoPowNondeg.HoldsF .complex :=
  linTwoPowNondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.rubi_1_1_1_3_r19_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1113r19Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationNum1.rubi1113r19Nondeg.conditions OSR.IntegrationNum1.rubi1113r19Nondeg.body
      OSR.IntegrationNum1.rubi1113r19Nondeg.result OSR.IntegrationNum1.rubi1113r19Nondeg.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationNum1.rubi1113r19Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨hd, hf⟩, hN⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  refine ⟨⟨hC, hE⟩, fun Φ h1 => ⟨⟨⟨hC.mono fun v hv => K.defined_add_one hv,
    hE.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨hd, hf⟩, hN⟩⟩, ?_⟩⟩
  have hC0 := hC.self_of_nhds; have hE0 := hE.self_of_nhds
  have hCn := K.ne_zero _ _ hC0; have hEn := K.ne_zero _ _ hE0
  have hi := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hd hf) hN)
  have hL : HasDerivAt (fun v => b * (a + b * v)) (b * b) t := by
    simpa using (((hasDerivAt_id' t).const_mul b).const_add a).const_mul b
  convert ((((hL.mul (K.hasDerivAt_affine1 (K.defined_add_one hC0))).mul
    (K.hasDerivAt_affine1 (K.defined_add_one hE0))).mul_const (P.pow (d * f * (n + p + 3)) (-1))).add
    (h1.const_mul (P.pow (d * f * (n + p + 3)) (-1)))) using 1
  generalize P.pow (d * f * (n + p + 3)) (-1) = D at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right]
  rw [K.pow_add_one n hCn, K.pow_add_one p hEn]
  simp only [K.pow_two]
  generalize P.pow (c + d * t) n = X, P.pow (e + f * t) p = Y
  linear_combination (-(X * Y * (a + b * t) ^ 2)) * hi

theorem rubi1113r19Nondeg_real : OSR.IntegrationNum1.rubi1113r19Nondeg.HoldsF .real :=
  rubi1113r19Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r19Nondeg_complex : OSR.IntegrationNum1.rubi1113r19Nondeg.HoldsF .complex :=
  rubi1113r19Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

end OSR.FractionalPower
