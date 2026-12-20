module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp40Algebra
public import OSR.Handoff.NumeratorReduction
public import OSR.IntegrationNum1.BinomialProducts
public import OSR.IntegrationRec39
public import OSR.IntegrationRec96
public import OSR.IntegrationRec109

@[expose] public section

/-! # RUBI 4.17.3.0 §1.1.3.3: `(a + b x^n)^p (c + d x^n)^q`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. -/

namespace OSR.Rubi.Section1_1_3_3

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] AffineTransfer.ratio AffineTransfer.offset AffineTransfer.combine
  AffineTransfer.increment BinomialSplit.monomial BinomialSplit.factor

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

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

omit [CharZero 𝕜] in
/-- #10: one antiderivative factor, when the remaining integral vanishes. -/
private theorem rubi1133r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec39.rubi1133r10Nondeg.conditions
      IntegrationRec39.rubi1133r10Nondeg.body
      IntegrationRec39.rubi1133r10Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec39.rubi1133r10Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, ha⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, ?_⟩
  have h := ((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).const_mul (c * a⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_add_one p hA0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (U * y) * hrel

theorem rubi1133r10Nondeg_holdsF_real : IntegrationRec39.rubi1133r10Nondeg.HoldsF .real :=
  rubi1133r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1133r10Nondeg_holdsF_complex : IntegrationRec39.rubi1133r10Nondeg.HoldsF .complex :=
  rubi1133r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #8: one antiderivative factor, when `n (p + q + 2) + 1 = 0`. -/
private theorem rubi1133r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1133r8Nondeg.conditions
      IntegrationNum1.rubi1133r8Nondeg.body
      IntegrationNum1.rubi1133r8Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1133r8Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, h1, h2, ⟨ha, hc⟩⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, ?_⟩
  have h := (((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul ((a * c)⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-U * V * (y * (a * d + b * c) + y ^ 2 * b * d)) * h1 + (U * V * n * y) * h2

theorem rubi1133r8Nondeg_holdsF_real : IntegrationNum1.rubi1133r8Nondeg.HoldsF .real :=
  rubi1133r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1133r8Nondeg_holdsF_complex : IntegrationNum1.rubi1133r8Nondeg.HoldsF .complex :=
  rubi1133r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #5: raising the exponent of `a + b x^n`, when `n (p + q + 1) + 1 = 0`. -/
private theorem rubi1133r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec109.rubi1133r5Nondeg.conditions
      IntegrationRec109.rubi1133r5Nondeg.body
      IntegrationRec109.rubi1133r5Nondeg.result IntegrationRec109.rubi1133r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec109.rubi1133r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, -, -, ⟨⟨ha, hn0⟩, hp⟩, -⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hC.self_of_nhds)).const_mul (-(a * n * (p + 1))⁻¹)).add
    (h1.const_mul (-(c * q * (a * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_neg_one q hC0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (U * V * (a + b * y) * (c + d * y)) * hrel

theorem rubi1133r5Nondeg_holdsF_real : IntegrationRec109.rubi1133r5Nondeg.HoldsF .real :=
  rubi1133r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1133r5Nondeg_holdsF_complex : IntegrationRec109.rubi1133r5Nondeg.HoldsF .complex :=
  rubi1133r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #9: raising the exponent of `a + b x^n`, when `n (p + q + 2) + 1 = 0`. -/
private theorem rubi1133r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1133r9Nondeg.conditions
      IntegrationNum1.rubi1133r9Nondeg.body
      IntegrationNum1.rubi1133r9Nondeg.result IntegrationNum1.rubi1133r9Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1133r9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, -, -, ⟨⟨ha, hn0⟩, hp⟩, hr⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (-(b * (a * n * (p + 1) * (b * c + -(a * d)))⁻¹))).add (h1.const_mul
    ((b * c + n * (p + 1) * (b * c + -(a * d))) * (a * n * (p + 1) * (b * c + -(a * d)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  linear_combination (U * V * b * d * y * (a + b * y)) * hrel

theorem rubi1133r9Nondeg_holdsF_real : IntegrationNum1.rubi1133r9Nondeg.HoldsF .real :=
  rubi1133r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1133r9Nondeg_holdsF_complex : IntegrationNum1.rubi1133r9Nondeg.HoldsF .complex :=
  rubi1133r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #18: one division step by `c + d x^n`. -/
private theorem rubi1133r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec96.rubi1133r18Nondeg.conditions
      IntegrationRec96.rubi1133r18Nondeg.body
      IntegrationRec96.rubi1133r18Nondeg.result IntegrationRec96.rubi1133r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec96.rubi1133r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, hd, -⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have hC0 := K.ne_of_closed_neg_one hC.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b * d⁻¹)).add (h2.const_mul (-((b * c + -(a * d)) * d⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_one p hA0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rubi1133r18Nondeg_holdsF_real : IntegrationRec96.rubi1133r18Nondeg.HoldsF .real :=
  rubi1133r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1133r18Nondeg_holdsF_complex : IntegrationRec96.rubi1133r18Nondeg.HoldsF .complex :=
  rubi1133r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #11: two binomials in `x^(n / 2)` with product `a1 a2 + b1 b2 x^n`, when the remaining integral
vanishes. -/
private theorem rubi1133r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1133r11Nondeg.conditions
      IntegrationNum1.rubi1133r11Nondeg.body
      IntegrationNum1.rubi1133r11Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1133r11Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d,
    env "n" = n, env "p" = p, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha1, ha2⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hF⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hDi
  have hFi := hF.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hFi
  have hy : P.pow t (2 * N) = P.pow t N ^ 2 := by
    have h := (combine t N N 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h
    rw [h, zpow_one, sq]
  refine ⟨by tauto, ?_⟩
  have h := (((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hDi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hFi.self_of_nhds)).const_mul
    (c * (a1 * a2)⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hy, K.pow_add_one p hD0, K.pow_add_one p hF0]
  generalize P.pow (a1 + b1 * P.pow t N) p = U
  generalize P.pow (a2 + b2 * P.pow t N) p = V
  generalize P.pow t N = y at *
  generalize hzD : a1 + b1 * y = Dz at hD0 ⊢
  generalize hzF : a2 + b2 * y = Fz at hF0 ⊢
  field_simp
  rw [← hzD, ← hzF]
  linear_combination (U * V * y ^ 2) * h2 - (U * V * c * y * (1 + (p + 1) * N)) * h1

theorem rubi1133r11Nondeg_holdsF_real : IntegrationNum1.rubi1133r11Nondeg.HoldsF .real :=
  rubi1133r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1133r11Nondeg_holdsF_complex : IntegrationNum1.rubi1133r11Nondeg.HoldsF .complex :=
  rubi1133r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

/-- #16: two binomials in `x^(n / 2)` with product `a1 a2 + b1 b2 x^n`. -/
private theorem rubi1133r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1133r16Nondeg.conditions
      IntegrationNum1.rubi1133r16Nondeg.body
      IntegrationNum1.rubi1133r16Nondeg.result IntegrationNum1.rubi1133r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1133r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d,
    env "n" = n, env "p" = p, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, -, ⟨hb1, hb2⟩, hs⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hF⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hDi
  have hFi := hF.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hFi
  have hy : P.pow t (2 * N) = P.pow t N ^ 2 := by
    have h := (combine t N N 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h
    rw [h, zpow_one, sq]
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hDi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hFi.self_of_nhds)).const_mul
    (d * (b1 * b2 * (2 * N * (p + 1) + 1))⁻¹)).add (hΦ.const_mul
    ((b1 * b2 * c * (2 * N * (p + 1) + 1) + -(a1 * a2 * d)) * (b1 * b2 * (2 * N * (p + 1) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hy, K.pow_add_one p hD0, K.pow_add_one p hF0]
  generalize P.pow (a1 + b1 * P.pow t N) p = U
  generalize P.pow (a2 + b2 * P.pow t N) p = V
  generalize P.pow t N = y at *
  generalize hzD : a1 + b1 * y = Dz at hD0 ⊢
  generalize hzF : a2 + b2 * y = Fz at hF0 ⊢
  generalize hs' : 2 * N * (p + 1) + 1 = s at hs ⊢
  field_simp
  rw [← hzD, ← hzF, ← hs']
  linear_combination (-U * V * d * y * (1 + (p + 1) * N)) * h1

theorem rubi1133r16Nondeg_holdsF_real : IntegrationNum1.rubi1133r16Nondeg.HoldsF .real :=
  rubi1133r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1133r16Nondeg_holdsF_complex : IntegrationNum1.rubi1133r16Nondeg.HoldsF .complex :=
  rubi1133r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #15: `c + d x^n = (c - a d / b) + (d / b) (a + b x^n)`. -/
private theorem pureTransfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" NumeratorReduction.pureTransfer.conditions
      NumeratorReduction.pureTransfer.body
      NumeratorReduction.pureTransfer.result NumeratorReduction.pureTransfer.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [NumeratorReduction.pureTransfer])
  simp [CondF, DefinedF, evalF] at hb
  simp [NumeratorReduction.pureTransfer, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hN, hA⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (c - a * (d * b⁻¹))).add (h2.const_mul (d * b⁻¹)) using 1
  rw [K.pow_add_one p hA0]
  field_simp
  ring

theorem pureTransfer_holdsF_real : NumeratorReduction.pureTransfer.HoldsF .real :=
  pureTransfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem pureTransfer_holdsF_complex : NumeratorReduction.pureTransfer.HoldsF .complex :=
  pureTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #3: the substitution `u = 1 / x`. -/
private theorem r1133c3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp40Algebra.r1133c3.conditions Lp40Algebra.r1133c3.body
      Lp40Algebra.r1133c3.result Lp40Algebra.r1133c3.integrals Lp40Algebra.r1133c3.substs := by
  intro env hcs t hF
  simp [Lp40Algebra.r1133c3, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨N, hn⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  simp only [e1, K.pow_int] at *
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have near {a b p : 𝕜} (h : P.powDefined (a + b * t ^ N) p) :
      ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + b * x ^ (-N)) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul b).const_add a
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using h))
  have hA' := near hA.self_of_nhds
  have hC' := near hC.self_of_nhds
  have i1 := K.int_defined_nhds hi (-N)
  push_cast at i1
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ 2 = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => pow_ne_zero 2 hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  field_simp

theorem r1133c3_holdsF_real : Lp40Algebra.r1133c3.HoldsF .real :=
  r1133c3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1133c3_holdsF_complex : Lp40Algebra.r1133c3.HoldsF .complex :=
  r1133c3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end OSR.Rubi.Section1_1_3_3
