module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp41Algebra
public import OSR.Handoff.Lp44Algebra
public import OSR.Handoff.Lp46Algebra
public import OSR.Handoff.MixedTransfer
public import OSR.IntegrationNum1.BinomialProducts
public import OSR.IntegrationRec39
public import OSR.IntegrationRec203
public import OSR.IntegrationRec204
public import OSR.IntegrationRec205
public import OSR.IntegrationRec206

@[expose] public section

/-! # RUBI 4.17.3.0 §1.1.3.4: `(e x)^m (a + b x^n)^p (c + d x^n)^q`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only, and
counterexamples to order-free rules whose results contain `e^n` or `(e x)^(m + n)`. -/

namespace OSR.Rubi.Section1_1_3_4_Full

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] AffineTransfer.ratio AffineTransfer.offset AffineTransfer.combine
  AffineTransfer.increment BinomialSplit.monomial BinomialSplit.factor MixedTransfer.scaled
  MixedTransfer.binomialBody MixedTransfer.binomialInts IntegrationNum1.rubi1134r16Nondeg
  IntegrationNum1.rubi1134r27Nondeg IntegrationNum1.rubi1134r28Nondeg
  IntegrationNum1.rubi1134r29Nondeg IntegrationRec203.rubi1134r16Denominator
  IntegrationRec203.rubi1134r16ExponentCondition IntegrationRec204.rubi1134r27Denominator
  IntegrationRec205.rubi1134r28Denominator IntegrationRec206.rubi1134r29Denominator
  Lp44Algebra.r1134c55

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
private theorem scale_int {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) {e x m n : 𝕜} {k : ℤ}
    (he : e ≠ 0) (hn : n = k) (hx : P.powDefined x n) (hm : P.powDefined (e * x) m) :
    P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.powDefined (e * x) (m + n) ∧
      P.pow (e * x) (m + n) = P.pow (e * x) m * (P.pow e n * P.pow x n) := by
  subst hn
  rw [K.pow_add_int _ _ _ (mul_ne_zero he (K.ne_zero _ _ hx)), K.pow_int, K.pow_int, mul_zpow]
  exact ⟨K.int_defined _ _ he, zpow_ne_zero _ he, K.shift_defined _ _ _ hm, rfl⟩

private theorem real_scale' (e x m n : ℝ) (he : PowerExt.real.powDefined e n)
    (hx : PowerExt.real.powDefined x n) (hm : PowerExt.real.powDefined (e * x) m) :
    PowerExt.real.powDefined e n ∧ PowerExt.real.pow e n ≠ 0 ∧
      PowerExt.real.powDefined (e * x) (m + n) ∧ PowerExt.real.pow (e * x) (m + n) =
        PowerExt.real.pow (e * x) m * (PowerExt.real.pow e n * PowerExt.real.pow x n) := by
  have he0 := PowerCalc.real.ne_zero _ _ he
  rcases he with he | ⟨-, k, hk⟩
  · rcases hx with hx | ⟨hx0, k, hk⟩
    · have h := mul_pos he hx
      exact ⟨Or.inl he, (Real.rpow_pos_of_pos he n).ne', Or.inl h,
        (Real.rpow_add h m n).trans (congrArg _ (Real.mul_rpow he.le hx.le))⟩
    · exact scale_int PowerCalc.real he0 hk (Or.inr ⟨hx0, k, hk⟩) hm
  · exact scale_int PowerCalc.real he0 hk hx hm

private theorem real_scale (e x m n : ℝ) (he : Interp.real.lt 0 e)
    (hx : PowerExt.real.powDefined x n) (hm : PowerExt.real.powDefined (e * x) m) :
    PowerExt.real.powDefined e n ∧ PowerExt.real.pow e n ≠ 0 ∧
      PowerExt.real.powDefined (e * x) (m + n) ∧ PowerExt.real.pow (e * x) (m + n) =
        PowerExt.real.pow (e * x) m * (PowerExt.real.pow e n * PowerExt.real.pow x n) :=
  real_scale' e x m n (Or.inl he) hx hm

private theorem complex_scale (e x m n : ℂ) (he : Interp.complex.lt 0 e)
    (hx : PowerExt.complex.powDefined x n) (hm : PowerExt.complex.powDefined (e * x) m) :
    PowerExt.complex.powDefined e n ∧ PowerExt.complex.pow e n ≠ 0 ∧
      PowerExt.complex.powDefined (e * x) (m + n) ∧ PowerExt.complex.pow (e * x) (m + n) =
        PowerExt.complex.pow (e * x) m * (PowerExt.complex.pow e n * PowerExt.complex.pow x n) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ e = r := by
    simp only [Interp.complex] at he
    exact ⟨e.re, he.2.2, Complex.ext rfl he.2.1⟩
  have he0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rcases hx with hx | ⟨hx0, k, hk⟩
  · have hx0 := Complex.slitPlane_ne_zero hx
    have hs : (r : ℂ) * x ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hx ⊢
      simpa [hr, hr.ne'] using hx
    refine ⟨Or.inl (by simpa using hr), ?_, Or.inl hs, ?_⟩
    · exact fun h => he0 (Complex.cpow_eq_zero_iff _ _ |>.1 h).1
    · refine (Complex.cpow_add _ _ (mul_ne_zero he0 hx0)).trans (congrArg _ ?_)
      simp only [PowerExt.complex]
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero he0 hx0), Complex.cpow_def_of_ne_zero he0,
        Complex.cpow_def_of_ne_zero hx0, Complex.log_ofReal_mul hr hx0, Complex.ofReal_log hr.le,
        ← Complex.exp_add]
      ring_nf
  · exact scale_int PowerCalc.complex he0 hk (Or.inr ⟨hx0, k, hk⟩) hm

private theorem real_root (u : ℝ) (hu : Interp.real.rootDefined u 2) :
    Interp.real.root u 2 ^ 2 = u := Real.sq_sqrt hu.2

private theorem complex_root (u : ℂ) (_ : Interp.complex.rootDefined u 2) :
    Interp.complex.root u 2 ^ 2 = u := Complex.cpow_ofNat_inv_pow _ 2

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
/-- #14: one antiderivative factor, when the remaining integral vanishes. -/
private theorem rubi1134r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec39.rubi1134r14Nondeg.conditions
      IntegrationRec39.rubi1134r14Nondeg.body
      IntegrationRec39.rubi1134r14Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec39.rubi1134r14Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, -, ⟨ha, -⟩, hm⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, ?_⟩
  have h := ((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).const_mul (c * (a * e * (m + 1))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (X * U * y) * hrel

theorem rubi1134r14Nondeg_holdsF_real : IntegrationRec39.rubi1134r14Nondeg.HoldsF .real :=
  rubi1134r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1134r14Nondeg_holdsF_complex : IntegrationRec39.rubi1134r14Nondeg.HoldsF .complex :=
  rubi1134r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #17: raising the exponent of `a + b x^n`, when `m + n (p + 1) + 1 = 0`. -/
private theorem rubi1134r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1134r17Nondeg.conditions
      IntegrationNum1.rubi1134r17Nondeg.body
      IntegrationNum1.rubi1134r17Nondeg.result IntegrationNum1.rubi1134r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1134r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, -, ⟨⟨⟨ha, hb⟩, -⟩, hm⟩, -⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).const_mul
      ((b * c + -(a * d)) * (a * b * e * (m + 1))⁻¹)).add
    (h1.const_mul (d * b⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (-X * U * b * y * (b * c + -(a * d))) * hrel

theorem rubi1134r17Nondeg_holdsF_real : IntegrationNum1.rubi1134r17Nondeg.HoldsF .real :=
  rubi1134r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1134r17Nondeg_holdsF_complex : IntegrationNum1.rubi1134r17Nondeg.HoldsF .complex :=
  rubi1134r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #28: raising the exponent of `a + b x^n`. -/
private theorem rubi1134r28OrderFree_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec205.rubi1134r28OrderFree.conditions
      IntegrationRec205.rubi1134r28OrderFree.body
      IntegrationRec205.rubi1134r28OrderFree.result
        IntegrationRec205.rubi1134r28OrderFree.integrals := by
  intro env hcs t hF
  simp [IntegrationRec205.rubi1134r28OrderFree, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨ha, hb2⟩, -⟩, hn⟩, hp⟩ := hcs
  have hb : b ≠ 0 := fun h => hb2 (by simp [h])
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).const_mul
    (-((b * c + -(a * d)) ^ 2 * (a * b ^ 2 * e * n * (p + 1))⁻¹))).add
    (h1.const_mul ((a * b ^ 2 * n * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  ring

theorem rubi1134r28OrderFree_holdsF_real : IntegrationRec205.rubi1134r28OrderFree.HoldsF .real :=
  rubi1134r28OrderFree_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1134r28OrderFree_holdsF_complex : IntegrationRec205.rubi1134r28OrderFree.HoldsF
  .complex :=
  rubi1134r28OrderFree_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #16: raising the exponent of `e x`, when `m + n (p + 1) + 1 = 0`. -/
private theorem rubi1134r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (scale : ∀ e x m n : 𝕜, I.lt 0 e → P.powDefined x n → P.powDefined (e * x) m →
      P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.powDefined (e * x) (m + n) ∧
        P.pow (e * x) (m + n) = P.pow (e * x) m * (P.pow e n * P.pow x n)) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1134r16Nondeg.conditions
      IntegrationNum1.rubi1134r16Nondeg.body
      IntegrationNum1.rubi1134r16Nondeg.result IntegrationNum1.rubi1134r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1134r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, hor, -, -, -, -, ⟨ha, -⟩, hm⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hs (x : 𝕜) (h₁ : P.powDefined x n) (h₂ : P.powDefined (e * x) m) :=
    hor.elim (fun ⟨k, hk⟩ => scale_int K he0 ((I.toInt?_eq _ _).1 hk) h₁ h₂)
      fun h => scale e x m n h h₁ h₂
  have hXn := (hN.and hX).mono fun x hx => (hs x hx.1 hx.2).2.2.1
  obtain ⟨hen, hen0, -, hXn1⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).const_mul
      (c * (a * e * (m + 1))⁻¹)).add
    (h1.const_mul (d * (P.pow e n)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [hXn1, K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow e n = en at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (-X * U * b * c * y) * hrel

theorem rubi1134r16Nondeg_holdsF_real : IntegrationNum1.rubi1134r16Nondeg.HoldsF .real :=
  rubi1134r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_scale

theorem rubi1134r16Nondeg_holdsF_complex : IntegrationNum1.rubi1134r16Nondeg.HoldsF .complex :=
  rubi1134r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_scale

omit [CharZero 𝕜] in
/-- #29 over `ℝ`: lowering the degree in `x^n`. -/
private theorem rubi1134r29OrderFree_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (scale : ∀ e x m n : 𝕜, P.powDefined e n → P.powDefined x n → P.powDefined (e * x) m →
      P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.powDefined (e * x) (m + n) ∧
        P.pow (e * x) (m + n) = P.pow (e * x) m * (P.pow e n * P.pow x n)) :
    AntiderivRecHoldsF I P "x" IntegrationRec206.rubi1134r29OrderFree.conditions
      IntegrationRec206.rubi1134r29OrderFree.body
      IntegrationRec206.rubi1134r29OrderFree.result
        IntegrationRec206.rubi1134r29OrderFree.integrals := by
  intro env hcs t hF
  simp [IntegrationRec206.rubi1134r29OrderFree, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨hn1, hd⟩⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hen : P.powDefined e n := by simpa using K.defined_add_neg_one hn1
  obtain ⟨⟨hb, hen1⟩, hs0⟩ := hd
  have hs (x : 𝕜) (h₁ : P.powDefined x n) (h₂ : P.powDefined (e * x) m) := scale e x m n hen h₁ h₂
  have hXn := (hN.and hX).mono fun x hx => K.defined_add_one (hs x hx.1 hx.2).2.2.1
  obtain ⟨-, hen0, -, hXn1⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXn.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).const_mul
    (d ^ 2 * (b * P.pow e (n + 1) * (m + n * (p + 2) + 1))⁻¹)).add
    (h1.const_mul ((b * (m + n * (p + 2) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_one (m + n) hX0, hXn1, K.pow_add_one n he0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow e n = en at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hs' : m + n * (p + 2) + 1 = s at hs0 ⊢
  field_simp
  rw [← hzA, ← hs']
  ring

theorem rubi1134r29OrderFree_holdsF_real : IntegrationRec206.rubi1134r29OrderFree.HoldsF .real :=
  rubi1134r29OrderFree_holdsF Interp.real PowerExt.real PowerCalc.real real_scale'

/-- #15: two binomials in `x^(n / 2)` with product `a1 a2 + b1 b2 x^n`, when the remaining integral
vanishes. -/
private theorem rubi1134r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1134r15Nondeg.conditions
      IntegrationNum1.rubi1134r15Nondeg.body
      IntegrationNum1.rubi1134r15Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1134r15Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d,
    env "e" = e, env "m" = m, env "n" = n, env "p" = p, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨⟨ha1, ha2⟩, -⟩, hm⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨⟨hX, hN, hD⟩, -, hF⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hDi := hD.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hDi
  have hFi := hF.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hFi
  have hy : P.pow t (2 * N) = P.pow t N ^ 2 := by
    have h := (combine t N N 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h
    rw [h, zpow_one, sq]
  refine ⟨by tauto, ?_⟩
  have h := (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hDi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hFi.self_of_nhds)).const_mul
    (c * (a1 * a2 * e * (m + 1))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hy, K.pow_add_one m hX0, K.pow_add_one p hD0, K.pow_add_one p hF0]
  generalize P.pow (e * t) m = X
  generalize P.pow (a1 + b1 * P.pow t N) p = U
  generalize P.pow (a2 + b2 * P.pow t N) p = V
  generalize P.pow t N = y at *
  generalize hzD : a1 + b1 * y = Dz at hD0 ⊢
  generalize hzF : a2 + b2 * y = Fz at hF0 ⊢
  field_simp
  rw [← hzD, ← hzF]
  linear_combination (X * U * V * y ^ 2) * h2 - (X * U * V * c * y * (m + 1 + (p + 1) * N)) * h1

theorem rubi1134r15Nondeg_holdsF_real : IntegrationNum1.rubi1134r15Nondeg.HoldsF .real :=
  rubi1134r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1134r15Nondeg_holdsF_complex : IntegrationNum1.rubi1134r15Nondeg.HoldsF .complex :=
  rubi1134r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

/-- #25: two binomials in `x^(n / 2)` with product `a1 a2 + b1 b2 x^n`. -/
private theorem rubi1134r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1134r25Nondeg.conditions
      IntegrationNum1.rubi1134r25Nondeg.body
      IntegrationNum1.rubi1134r25Nondeg.result IntegrationNum1.rubi1134r25Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1134r25Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d,
    env "e" = e, env "m" = m, env "n" = n, env "p" = p, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, -, ⟨⟨⟨hb1, hb2⟩, -⟩, hs⟩, -⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨⟨hX, hN, hD⟩, -, hF⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hDi := hD.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hDi
  have hFi := hF.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hFi
  have hy : P.pow t (2 * N) = P.pow t N ^ 2 := by
    have h := (combine t N N 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h
    rw [h, zpow_one, sq]
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hDi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hFi.self_of_nhds)).const_mul
    (d * (b1 * b2 * e * (m + 2 * N * (p + 1) + 1))⁻¹)).add (hΦ.const_mul
    ((b1 * b2 * c * (m + 2 * N * (p + 1) + 1) + -(a1 * a2 * d * (m + 1))) *
      (b1 * b2 * (m + 2 * N * (p + 1) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hy, K.pow_add_one m hX0, K.pow_add_one p hD0, K.pow_add_one p hF0]
  generalize P.pow (e * t) m = X
  generalize P.pow (a1 + b1 * P.pow t N) p = U
  generalize P.pow (a2 + b2 * P.pow t N) p = V
  generalize P.pow t N = y at *
  generalize hzD : a1 + b1 * y = Dz at hD0 ⊢
  generalize hzF : a2 + b2 * y = Fz at hF0 ⊢
  generalize hs' : m + 2 * N * (p + 1) + 1 = s at hs ⊢
  field_simp
  rw [← hzD, ← hzF, ← hs']
  linear_combination (-X * U * V * d * y * (m + 1 + (p + 1) * N)) * h1

theorem rubi1134r25Nondeg_holdsF_real : IntegrationNum1.rubi1134r25Nondeg.HoldsF .real :=
  rubi1134r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1134r25Nondeg_holdsF_complex : IntegrationNum1.rubi1134r25Nondeg.HoldsF .complex :=
  rubi1134r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #9: the substitution `u = x^n` for `m = n - 1`. -/
private theorem rubi1134r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi1134r9Nondeg.conditions
      IntegrationNum1.rubi1134r9Nondeg.body
      IntegrationNum1.rubi1134r9Nondeg.result IntegrationNum1.rubi1134r9Nondeg.integrals
        IntegrationNum1.rubi1134r9Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1134r9Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hm, hn0⟩ := hcs
  obtain rfl : m = n + -1 := by linear_combination hm
  obtain ⟨⟨-, hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  refine ⟨⟨hN, K.defined_affine_nhds hA.self_of_nhds, K.defined_affine_nhds hC.self_of_nhds⟩,
    fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  convert (hΦ.comp t (K.hasDerivAt_var hN.self_of_nhds)).const_mul n⁻¹ using 1
  · rfl
  rw [K.pow_add_neg_one n ht]
  field_simp

theorem rubi1134r9Nondeg_holdsF_real : IntegrationNum1.rubi1134r9Nondeg.HoldsF .real :=
  rubi1134r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1134r9Nondeg_holdsF_complex : IntegrationNum1.rubi1134r9Nondeg.HoldsF .complex :=
  rubi1134r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #57: the substitution `u = 1 / x`. -/
private theorem r1134c57_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp41Algebra.r1134c57.conditions Lp41Algebra.r1134c57.body
      Lp41Algebra.r1134c57.result Lp41Algebra.r1134c57.integrals Lp41Algebra.r1134c57.substs := by
  intro env hcs t hF
  simp [Lp41Algebra.r1134c57, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨N, hn⟩, -, ⟨M, hm⟩⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  obtain rfl := (I.toInt?_eq _ _).1 hm
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x ((M : 𝕜) + 2) = x ^ (M + 2) := by exact_mod_cast K.pow_int x (M + 2)
  simp only [e1, e2, K.pow_int] at *
  obtain ⟨⟨hX, hN, hA⟩, -, hC⟩ := hF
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
  have i2 := K.int_defined_nhds hi (M + 2)
  push_cast at i1 i2
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ (M + 2) = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => zpow_ne_zero _ hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, i2, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  rw [inv_zpow, inv_inv, zpow_add₀ ht, zpow_ofNat]
  field_simp

theorem r1134c57_holdsF_real : Lp41Algebra.r1134c57.HoldsF .real :=
  r1134c57_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1134c57_holdsF_complex : Lp41Algebra.r1134c57.HoldsF .complex :=
  r1134c57_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #70: partial fractions in `x^n`. -/
private theorem r1134c70_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" Lp46Algebra.r1134c70.conditions Lp46Algebra.r1134c70.body
      Lp46Algebra.r1134c70.result Lp46Algebra.r1134c70.integrals := by
  intro env hcs t hF
  simp [Lp46Algebra.r1134c70, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hr, hm⟩ := hcs
  obtain ⟨-, hN, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, a + b * P.pow x n ≠ 0 ∧ c + d * P.pow x n ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  have hp (x : 𝕜) (h : P.powDefined x n) :
      P.powDefined x (m + -n) ∧ P.pow x m = P.pow x (m + -n) * P.pow x n := by
    have hx := K.ne_zero _ _ h
    rcases hm with rfl | rfl
    · have h0 := K.int_defined x 0 hx
      have h1 := K.pow_int x 0
      rw [Int.cast_zero] at h0 h1
      rw [add_neg_cancel, h1, zpow_zero, one_mul]
      exact ⟨h0, rfl⟩
    · rw [show 2 * n + -1 + -n = n + -1 by ring, show 2 * n + -1 = n + n * ((1 : ℤ) : 𝕜) + -1 by
        push_cast; ring, K.pow_add_neg_one _ hx, K.pow_add_neg_one _ hx, (combine x n n 1 h h).2,
        zpow_one]
      exact ⟨K.defined_add_neg_one h, by ring⟩
  have hM := hN.mono fun x h => (hp x h).1
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨hM, hN, hz.mono fun x h => Or.inl h.1⟩, hM, hN, hz.mono fun x h => Or.inl h.2⟩,
    fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (-(a * (b * c + -(a * d))⁻¹))).add (h2.const_mul (c * (b * c + -(a * d))⁻¹))
    using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [(hp t hN.self_of_nhds).2]
  generalize P.pow t (m + -n) = X
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  ring

theorem r1134c70_holdsF_real : Lp46Algebra.r1134c70.HoldsF .real :=
  r1134c70_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem r1134c70_holdsF_complex : Lp46Algebra.r1134c70.HoldsF .complex :=
  r1134c70_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- Release #19: `c + d x^n = (c - a d / b) + (d / b) (a + b x^n)`. -/
private theorem releaseBinomialTransfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" MixedTransfer.releaseBinomialTransfer.conditions
      MixedTransfer.releaseBinomialTransfer.body
      MixedTransfer.releaseBinomialTransfer.result
      MixedTransfer.releaseBinomialTransfer.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [MixedTransfer.releaseBinomialTransfer])
  simp [CondF, DefinedF, evalF] at hb
  simp [MixedTransfer.releaseBinomialTransfer, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (c - a * (d * b⁻¹))).add (h2.const_mul (d * b⁻¹)) using 1
  rw [K.pow_add_one p hA0]
  field_simp
  ring

theorem releaseBinomialTransfer_holdsF_real : MixedTransfer.releaseBinomialTransfer.HoldsF .real :=
  releaseBinomialTransfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem releaseBinomialTransfer_holdsF_complex : MixedTransfer.releaseBinomialTransfer.HoldsF
  .complex :=
  releaseBinomialTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #55: `x^4 = ((a + b x^4) - a) / b` next to two square roots. -/
private theorem r1134c55Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ^ 2 = u) :
    AntiderivRecHoldsF I P "x" Lp44Algebra.r1134c55Nondeg.conditions Lp44Algebra.r1134c55Nondeg.body
      Lp44Algebra.r1134c55Nondeg.result Lp44Algebra.r1134c55Nondeg.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [Lp44Algebra.r1134c55Nondeg])
  simp [CondF, DefinedF, evalF] at hb
  simp [Lp44Algebra.r1134c55Nondeg, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hR, hQ⟩, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, I.root (a + b * x ^ 4) 2 ≠ 0 ∧ I.root (c + d * x ^ 4) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hR0, hQ0⟩ := hz.self_of_nhds
  have hR2 := root _ hR.self_of_nhds
  refine ⟨⟨⟨hR, hQ, hz.mono fun x h => Or.inl h.2⟩, ⟨hR, hQ⟩, hD⟩, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul b⁻¹).add (h2.const_mul (-(a * b⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize I.root (a + b * t ^ 4) 2 = R at *
  generalize I.root (c + d * t ^ 4) 2 = Q at *
  field_simp
  linear_combination -hR2

theorem r1134c55Nondeg_holdsF_real : Lp44Algebra.r1134c55Nondeg.HoldsF .real :=
  r1134c55Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_root

theorem r1134c55Nondeg_holdsF_complex : Lp44Algebra.r1134c55Nondeg.HoldsF .complex :=
  r1134c55Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_root

private theorem not_int {x : 𝕜} (q d : ℤ) (hx : (d : 𝕜) * x = q) (hd : ¬d ∣ q) :
    ¬∃ k : ℤ, x = k := by
  rintro ⟨k, rfl⟩
  exact hd ⟨k, by exact_mod_cast hx.symm⟩

/-- #16 without order conditions: at `a = 1`, `e = -1`, `n = 1/2`, `p = -3`, `b = c = d = m = 0`
and `x = 1` the integrand is defined, but the integral contains `(-x)^(1/2)`. -/
theorem rubi1134r16OrderFree_counterexample_holdsF_real :
    ¬IntegrationRec203.rubi1134r16OrderFree.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "e" then -1 else if s = "n" then
    1/2 else if s = "p" then -3 else 0
  have hcs : ∀ c ∈ IntegrationRec203.rubi1134r16OrderFree.conditions,
      CondF Interp.real PowerExt.real env c := by
    simp [IntegrationRec203.rubi1134r16OrderFree, CondF, DefinedF, evalF, env, PowerExt.real,
      Interp.real]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      IntegrationRec203.rubi1134r16OrderFree.body := by
    simp [IntegrationRec203.rubi1134r16OrderFree, DefinedF, evalF, env, PowerExt.real, Interp.real,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds (by norm_num)
    exact ⟨h0.mono fun x h => Or.inr ⟨h.ne', 0, by simp⟩, h0.mono fun x h => Or.inl h⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [IntegrationRec203.rubi1134r16OrderFree, DefinedF, evalF, env, PowerExt.real, Interp.real,
    Function.update] at hI
  exact hI.elim (by norm_num) (not_int 1 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi1134r16OrderFree_counterexample_holdsF_complex :
    ¬IntegrationRec203.rubi1134r16OrderFree.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "e" then -1 else if s = "n" then
    1/2 else if s = "p" then -3 else 0
  have hcs : ∀ c ∈ IntegrationRec203.rubi1134r16OrderFree.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [IntegrationRec203.rubi1134r16OrderFree, CondF, DefinedF, evalF, env, PowerExt.complex,
      Interp.complex]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      IntegrationRec203.rubi1134r16OrderFree.body := by
    simp [IntegrationRec203.rubi1134r16OrderFree, DefinedF, evalF, env, PowerExt.complex,
      Interp.complex, Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    exact ⟨h0.mono fun x h => Or.inr ⟨Complex.slitPlane_ne_zero h, 0, by simp⟩, h0.mono fun x h =>
      Or.inl h⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [IntegrationRec203.rubi1134r16OrderFree, DefinedF, evalF, env, PowerExt.complex,
    Interp.complex, Function.update] at hI
  exact hI.elim (by norm_num [Complex.mem_slitPlane_iff]) (not_int 1 2 (by norm_num) (by norm_num))

/-- #27 without order conditions: at `a = 1`, `e = -1`, `n = 1/2`, all other constants `0` and `x
= 1` the integrand is defined, but the integral contains `(-x)^(1/2)`. -/
theorem rubi1134r27OrderFree_counterexample_holdsF_real :
    ¬IntegrationRec204.rubi1134r27OrderFree.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "e" then -1 else if s = "n" then
    1/2 else 0
  have hcs : ∀ c ∈ IntegrationRec204.rubi1134r27OrderFree.conditions,
      CondF Interp.real PowerExt.real env c := by
    simp [IntegrationRec204.rubi1134r27OrderFree, CondF, DefinedF, evalF, env, PowerExt.real,
      Interp.real]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      IntegrationRec204.rubi1134r27OrderFree.body := by
    simp [IntegrationRec204.rubi1134r27OrderFree, DefinedF, evalF, env, PowerExt.real, Interp.real,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds (by norm_num)
    exact ⟨⟨h0.mono fun x h => Or.inr ⟨h.ne', 0, by simp⟩, h0.mono fun x h => Or.inl h⟩,
      h0.mono fun x h => Or.inl h, 2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [IntegrationRec204.rubi1134r27OrderFree, DefinedF, evalF, env, PowerExt.real, Interp.real,
    Function.update] at hI
  exact hI.elim (by norm_num) (not_int 1 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi1134r27OrderFree_counterexample_holdsF_complex :
    ¬IntegrationRec204.rubi1134r27OrderFree.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "e" then -1 else if s = "n" then
    1/2 else 0
  have hcs : ∀ c ∈ IntegrationRec204.rubi1134r27OrderFree.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [IntegrationRec204.rubi1134r27OrderFree, CondF, DefinedF, evalF, env, PowerExt.complex,
      Interp.complex]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      IntegrationRec204.rubi1134r27OrderFree.body := by
    simp [IntegrationRec204.rubi1134r27OrderFree, DefinedF, evalF, env, PowerExt.complex,
      Interp.complex, Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    exact ⟨⟨h0.mono fun x h => Or.inr ⟨Complex.slitPlane_ne_zero h, 0, by simp⟩, h0.mono fun x h =>
      Or.inl h⟩,
      h0.mono fun x h => Or.inl h, 2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [IntegrationRec204.rubi1134r27OrderFree, DefinedF, evalF, env, PowerExt.complex,
    Interp.complex, Function.update] at hI
  exact hI.elim (by norm_num [Complex.mem_slitPlane_iff]) (not_int 1 2 (by norm_num) (by norm_num))

/-- #29 without order conditions over `ℂ`: at `a = b = 1`, `e = i`, `n = 1/2`, all other constants
`0` and `x = i` the integrand is defined, but the result contains `(-1)^(3/2)`. -/
theorem rubi1134r29OrderFree_counterexample_holdsF_complex :
    ¬IntegrationRec206.rubi1134r29OrderFree.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "e" then
    Complex.I else if s = "n" then 1/2 else 0
  have hcs : ∀ c ∈ IntegrationRec206.rubi1134r29OrderFree.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [IntegrationRec206.rubi1134r29OrderFree, CondF, DefinedF, evalF, env, PowerExt.complex,
      Interp.complex]
    exact Or.inl (by simp [Complex.mem_slitPlane_iff])
  have hF : ∀ᶠ v in 𝓝 (Complex.I : ℂ), DefinedF Interp.complex PowerExt.complex
    (Function.update env "x" v)
      IntegrationRec206.rubi1134r29OrderFree.body := by
    simp [IntegrationRec206.rubi1134r29OrderFree, DefinedF, evalF, env, PowerExt.complex,
      Interp.complex, Function.update]
    have h0 : ∀ᶠ x in 𝓝 Complex.I, x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.mem_slitPlane_iff])
    have h1 : ∀ᶠ x in 𝓝 Complex.I, x ≠ 1 :=
      eventually_ne_nhds fun h => by simpa using congrArg Complex.re h
    refine ⟨⟨h0.mono fun x h => Or.inr ⟨Complex.slitPlane_ne_zero h, 0, by simp⟩,
      h0.mono fun x h => Or.inl h, h1.mono fun x h => Or.inr ⟨fun h' => h ?_, 0, by simp⟩⟩,
      h0.mono fun x h => Or.inl h, 2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
    rw [← Complex.cpow_ofNat_inv_pow x 2, eq_neg_of_add_eq_zero_right h']
    norm_num
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ IntegrationRec206.rubi1134r29OrderFree.integrals,
      HasDerivAt (Φ i.1) (evalF Interp.complex PowerExt.complex
        (Function.update env "x" Complex.I) i.2) Complex.I := by
    refine ⟨fun _ v => evalF Interp.complex PowerExt.complex (Function.update env "x" Complex.I)
      ((IntegrationRec206.rubi1134r29OrderFree.integrals.map Prod.snd).headD (.int 0)) * v, fun i
        hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs Complex.I hF).2 Φ hΦ).1.self_of_nhds
  simp [IntegrationRec206.rubi1134r29OrderFree, DefinedF, evalF, recEnv, env, PowerExt.complex,
    Interp.complex,
    Function.update] at hG
  exact hG.1.1.1.2.elim (by norm_num [Complex.mem_slitPlane_iff])
    (not_int 3 2 (by norm_num) (by norm_num))

end OSR.Rubi.Section1_1_3_4_Full
