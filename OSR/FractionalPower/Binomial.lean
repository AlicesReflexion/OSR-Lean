module

public import OSR.FractionalPower.Toolkit
public import OSR.Integration

@[expose] public section

/-!
# Fractional powers: binomial products

Rules for products of powers of binomials `a + b x^n` (RUBI 1.1.3.2 and 1.1.3.5):
a change of scale, the splitting of a linear factor, and recurrences in the exponents.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi_1_1_3_2_r83_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1132r83Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" OSR.IntegrationNum1.rubi1132r83Nondeg.conditions OSR.IntegrationNum1.rubi1132r83Nondeg.body
      OSR.IntegrationNum1.rubi1132r83Nondeg.result OSR.IntegrationNum1.rubi1132r83Nondeg.integrals OSR.IntegrationNum1.rubi1132r83Nondeg.substs := by
  intro env hcs t hF
  simp [OSR.IntegrationNum1.rubi1132r83Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hD, hN, hA⟩ := hF
  simp only [K.pow_neg_one]
  have hT : Tendsto (fun u : 𝕜 => u * c⁻¹) (𝓝 (c * t)) (𝓝 t) := by
    have h : Tendsto (fun u : 𝕜 => u * c⁻¹) (𝓝 (c * t)) (𝓝 (c * t * c⁻¹)) :=
      tendsto_id.mul_const c⁻¹
    rwa [show c * t * c⁻¹ = t by field_simp] at h
  have hcu : ∀ u : 𝕜, c * (u * c⁻¹) = u := fun u => by field_simp
  refine ⟨⟨⟨Or.inl hcs, (hT.eventually hD).mono fun u hu => by rwa [mul_assoc]⟩,
    (hT.eventually hN).mono fun u hu => by rwa [hcu] at hu,
    (hT.eventually hA).mono fun u hu => by rwa [hcu] at hu⟩, fun Φ hΦ => ⟨Or.inl hcs, ?_⟩⟩
  convert (hΦ.comp t ((hasDerivAt_id' t).const_mul c)).const_mul c⁻¹ using 1
  · rfl
  rw [show d * (c * t) * c⁻¹ = d * t by field_simp]
  field_simp

theorem rubi1132r83Nondeg_real : OSR.IntegrationNum1.rubi1132r83Nondeg.HoldsF .real :=
  rubi1132r83Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1132r83Nondeg_complex : OSR.IntegrationNum1.rubi1132r83Nondeg.HoldsF .complex :=
  rubi1132r83Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.power_binomial_times_linear_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem binomPowLinNondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationNum1.binomPowLinNondeg.conditions OSR.IntegrationNum1.binomPowLinNondeg.body
      OSR.IntegrationNum1.binomPowLinNondeg.result OSR.IntegrationNum1.binomPowLinNondeg.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationNum1.binomPowLinNondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, ⟨⟨hb, he⟩, hQ⟩, -, -⟩ := hcs
  obtain ⟨⟨hE, hN, hA⟩, -⟩ := hF
  have hE0 := hE.self_of_nhds; have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds
  have hEn := K.ne_zero _ _ hE0; have ht := K.ne_zero _ _ hN0; have hAn := K.ne_zero _ _ hA0
  refine ⟨⟨hE, hN, hA⟩, fun Φ hΦ => ⟨⟨⟨⟨hE.mono fun v hv => K.defined_add_one hv, hN,
    hA.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨hb, he⟩, hQ⟩⟩, Or.inl ⟨hb, hQ⟩⟩, ?_⟩⟩
  have hi1 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hb he) hQ)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero hb hQ)
  convert ((((K.hasDerivAt_scale1 (K.defined_add_one hE0)).const_mul d).mul
    (K.hasDerivAt_binomial1 hN0 (K.defined_add_one hA0))).mul_const
      (P.pow (b * e * (m + n * (p + 1) + 1)) (-1))).add
    (hΦ.const_mul ((b * c * (m + n * (p + 1) + 1) + -(a * d * (m + 1))) *
      P.pow (b * (m + n * (p + 1) + 1)) (-1))) using 1
  generalize P.pow (b * e * (m + n * (p + 1) + 1)) (-1) = Di1 at hi1 ⊢
  generalize P.pow (b * (m + n * (p + 1) + 1)) (-1) = Di2 at hi2 ⊢
  simp only [add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one m hEn, K.pow_add_one p hAn]
  rw [K.pow_eq_sub_one_mul n ht]
  generalize P.pow (e * t) m = U, P.pow (a + b * (P.pow t (n - 1) * t)) p = W
  generalize P.pow t (n - 1) = T
  linear_combination (-(d * U * W * ((m + 1) * a + b * (T * t) * (m + n * (p + 1) + 1))) * Di2) * hi1 +
    (d * U * W * ((m + 1) * a + b * (T * t) * (m + n * (p + 1) + 1)) * e * Di1 -
      U * W * (c + d * (T * t))) * hi2

theorem binomPowLinNondeg_real : OSR.IntegrationNum1.binomPowLinNondeg.HoldsF .real :=
  binomPowLinNondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem binomPowLinNondeg_complex : OSR.IntegrationNum1.binomPowLinNondeg.HoldsF .complex :=
  binomPowLinNondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.split_linear_factor_binomial` in the extension, for any domain satisfying `PowerCalc`. -/
theorem splitBinomial_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationRec.splitBinomial.conditions OSR.IntegrationRec.splitBinomial.body
      OSR.IntegrationRec.splitBinomial.result OSR.IntegrationRec.splitBinomial.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationRec.splitBinomial, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  refine ⟨⟨⟨hN, hA⟩, hN, hC⟩, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul e).add (h2.const_mul f) using 1
  ring

theorem splitBinomial_real : OSR.IntegrationRec.splitBinomial.HoldsF .real :=
  splitBinomial_holds Interp.real PowerExt.real PowerCalc.real

theorem splitBinomial_complex : OSR.IntegrationRec.splitBinomial.HoldsF .complex :=
  splitBinomial_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.rubi_1_1_3_5_r7_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1135r7Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationNum1.rubi1135r7Nondeg.conditions OSR.IntegrationNum1.rubi1135r7Nondeg.body
      OSR.IntegrationNum1.rubi1135r7Nondeg.result OSR.IntegrationNum1.rubi1135r7Nondeg.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationNum1.rubi1135r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨-, ⟨⟨ha, hn⟩, hbc⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have ht := K.ne_zero _ _ hN0; have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, hN, hC⟩, hN⟩,
    fun Φ hΦ => ⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, hN,
      hC.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨⟨ha, hn⟩, hbc⟩, hp⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hn) hbc) hp)
  convert (((((hasDerivAt_id' t).const_mul (a * f + -(b * e))).mul
    (K.hasDerivAt_binomial1 hN0 (K.defined_add_one hA0))).mul
    (K.hasDerivAt_binomial1 hN0 (K.defined_add_one hC0))).mul_const
      (P.pow (a * n * (b * c + -(a * d)) * (p + 1)) (-1))).add
    (hΦ.const_mul (P.pow (a * n * (b * c + -(a * d)) * (p + 1)) (-1))) using 1
  generalize P.pow (a * n * (b * c + -(a * d)) * (p + 1)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one p hAn, K.pow_add_one q hCn]
  rw [K.pow_eq_sub_one_mul n ht]
  generalize P.pow (a + b * (P.pow t (n - 1) * t)) p = W, P.pow (c + d * (P.pow t (n - 1) * t)) q = Y
  generalize P.pow t (n - 1) = T
  linear_combination (-(W * Y * (e + f * (T * t)))) * hi

theorem rubi1135r7Nondeg_real : OSR.IntegrationNum1.rubi1135r7Nondeg.HoldsF .real :=
  rubi1135r7Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r7Nondeg_complex : OSR.IntegrationNum1.rubi1135r7Nondeg.HoldsF .complex :=
  rubi1135r7Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.rubi_1_1_3_5_r8_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1135r8Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationNum1.rubi1135r8Nondeg.conditions OSR.IntegrationNum1.rubi1135r8Nondeg.body
      OSR.IntegrationNum1.rubi1135r8Nondeg.result OSR.IntegrationNum1.rubi1135r8Nondeg.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationNum1.rubi1135r8Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨-, -, hb, hs⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have ht := K.ne_zero _ _ hN0; have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨hN, hA⟩, hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩, hN⟩,
    fun Φ hΦ => ⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, hN, hC⟩, Or.inl ⟨hb, hs⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero hb hs)
  convert (((((hasDerivAt_id' t).const_mul f).mul
    (K.hasDerivAt_binomial1 hN0 (K.defined_add_one hA0))).mul
    (K.hasDerivAt_binomial1 hN0 hC0)).mul_const (P.pow (b * (n * (p + q + 1) + 1)) (-1))).add
    (hΦ.const_mul (P.pow (b * (n * (p + q + 1) + 1)) (-1))) using 1
  generalize P.pow (b * (n * (p + q + 1) + 1)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one p hAn, K.pow_eq_sub_one_mul q hCn]
  rw [K.pow_eq_sub_one_mul n ht]
  generalize P.pow (a + b * (P.pow t (n - 1) * t)) p = W, P.pow (c + d * (P.pow t (n - 1) * t)) (q - 1) = Y
  generalize P.pow t (n - 1) = T
  linear_combination (-(W * (Y * (c + d * (T * t))) * (e + f * (T * t)))) * hi

theorem rubi1135r8Nondeg_real : OSR.IntegrationNum1.rubi1135r8Nondeg.HoldsF .real :=
  rubi1135r8Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r8Nondeg_complex : OSR.IntegrationNum1.rubi1135r8Nondeg.HoldsF .complex :=
  rubi1135r8Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.rubi_1_1_3_5_r30_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1135r30Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationNum1.rubi1135r30Nondeg.conditions OSR.IntegrationNum1.rubi1135r30Nondeg.body
      OSR.IntegrationNum1.rubi1135r30Nondeg.result OSR.IntegrationNum1.rubi1135r30Nondeg.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationNum1.rubi1135r30Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨-, -, -, hb⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, ⟨hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩⟩,
    ⟨hN, hE⟩⟩, ⟨⟨⟨hN, hA⟩, ⟨hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩⟩, ⟨hN, hE⟩⟩⟩,
    fun Φ h1 h2 => ⟨Or.inl hb, ?_⟩⟩
  have hi := K.mul_pow_neg_one hb
  convert (h1.const_mul (d * P.pow b (-1))).add (h2.const_mul ((b * c + -(a * d)) * P.pow b (-1))) using 1
  generalize P.pow b (-1) = Di at hi ⊢
  simp only [← sub_eq_add_neg]
  rw [K.pow_add_one p hAn, K.pow_eq_sub_one_mul q hCn]
  generalize P.pow (a + b * P.pow t n) p = W, P.pow (c + d * P.pow t n) (q - 1) = Y,
    P.pow (e + f * P.pow t n) r = Z
  linear_combination (-(W * Y * Z * (c + d * P.pow t n))) * hi

theorem rubi1135r30Nondeg_real : OSR.IntegrationNum1.rubi1135r30Nondeg.HoldsF .real :=
  rubi1135r30Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r30Nondeg_complex : OSR.IntegrationNum1.rubi1135r30Nondeg.HoldsF .complex :=
  rubi1135r30Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.rubi_1_1_3_5_r31_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1135r31Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationNum1.rubi1135r31Nondeg.conditions OSR.IntegrationNum1.rubi1135r31Nondeg.body
      OSR.IntegrationNum1.rubi1135r31Nondeg.result OSR.IntegrationNum1.rubi1135r31Nondeg.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationNum1.rubi1135r31Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨-, -, -, hD⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨⟨hN, hA⟩, ⟨hN, hC.mono fun v hv => K.defined_add_one hv⟩⟩, ⟨hN, hE⟩⟩,
    ⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, ⟨hN, hC⟩⟩, ⟨hN, hE⟩⟩⟩, fun Φ h1 h2 => ⟨Or.inl hD, ?_⟩⟩
  have hi := K.mul_pow_neg_one hD
  convert (h1.const_mul (b * P.pow (b * c + -(a * d)) (-1))).add
    ((h2.const_mul (d * P.pow (b * c + -(a * d)) (-1))).neg) using 1
  generalize P.pow (b * c + -(a * d)) (-1) = Di at hi ⊢
  rw [K.pow_add_one p hAn, K.pow_add_one q hCn]
  generalize P.pow (a + b * P.pow t n) p = W, P.pow (c + d * P.pow t n) q = Y,
    P.pow (e + f * P.pow t n) r = Z
  linear_combination (-(W * Y * Z)) * hi

theorem rubi1135r31Nondeg_real : OSR.IntegrationNum1.rubi1135r31Nondeg.HoldsF .real :=
  rubi1135r31Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r31Nondeg_complex : OSR.IntegrationNum1.rubi1135r31Nondeg.HoldsF .complex :=
  rubi1135r31Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.rubi_1_1_3_3_r15_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1133r15Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationNum1.rubi1133r15Nondeg.conditions OSR.IntegrationNum1.rubi1133r15Nondeg.body
      OSR.IntegrationNum1.rubi1133r15Nondeg.result OSR.IntegrationNum1.rubi1133r15Nondeg.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationNum1.rubi1133r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨-, -, hb, hN⟩ := hcs
  obtain ⟨⟨hX, hA⟩, -⟩ := hF
  refine ⟨⟨hX, hA⟩, fun Φ h1 => ⟨⟨⟨hX, hA.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨hb, hN⟩⟩, ?_⟩⟩
  have hX0 := hX.self_of_nhds; have hA0 := hA.self_of_nhds
  have hTn := K.ne_zero _ _ hX0; have hAn := K.ne_zero _ _ hA0
  have hi := K.mul_pow_neg_one (mul_ne_zero hb hN)
  have hB := K.hasDerivAt_binomial1 hX0 (K.defined_add_one hA0)
  convert ((((hasDerivAt_id' t).const_mul d).mul hB).mul_const (P.pow (b * (n * (p + 1) + 1)) (-1))).add
    (h1.const_mul ((b * c * (n * (p + 1) + 1) + -(a * d)) * P.pow (b * (n * (p + 1) + 1)) (-1))) using 1
  generalize P.pow (b * (n * (p + 1) + 1)) (-1) = D at hi ⊢
  simp only [add_sub_cancel_right]
  rw [K.pow_add_one p hAn]
  generalize P.pow (a + b * P.pow t n) p = X
  rw [K.pow_eq_sub_one_mul n hTn]
  generalize P.pow t (n - 1) = Y
  linear_combination (-(X * (c + d * (Y * t)))) * hi

theorem rubi1133r15Nondeg_real : OSR.IntegrationNum1.rubi1133r15Nondeg.HoldsF .real :=
  rubi1133r15Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1133r15Nondeg_complex : OSR.IntegrationNum1.rubi1133r15Nondeg.HoldsF .complex :=
  rubi1133r15Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

end OSR.FractionalPower
