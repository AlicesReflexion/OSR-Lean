module

public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.IntegrationRec104
public import OSR.IntegrationRec166
public import OSR.IntegrationRec170
public import OSR.IntegrationRec29
public import OSR.IntegrationRec30
public import OSR.IntegrationRec43

@[expose] public section

/-! # RUBI 4.16.1 §1.2.3.2 and 1.2.3.5: trinomials in `x^n`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. Rubi
  4.16.1 numbers. -/

namespace OSR.Rubi.Section1_2_3_2

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] IntegrationRec29.rubi1232r10 IntegrationRec29.rubi1232r18
  IntegrationRec170.rubi1232r13 IntegrationRec166.rubi1232r16 IntegrationRec29.rubi1235r2
  IntegrationRec29.rubi1235r3 IntegrationRec30.rubi1235r6 IntegrationRec30.rubi1235r7
  IntegrationRec30.rubi1235r8 IntegrationRec30.rubi1235r9

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The exponents ruled out by the order conditions. -/
private theorem real_signs (p : ℝ) : (Interp.real.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
    (Interp.real.lt p (-1) → p + 1 ≠ 0) := by
  simp only [Interp.real]
  exact ⟨fun h => ⟨h.ne', by positivity, by positivity⟩,
    fun h h0 => by linarith⟩

private theorem complex_signs (p : ℂ) :
    (Interp.complex.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (Interp.complex.lt p (-1) → p + 1 ≠ 0) := by
  simp only [Interp.complex]
  refine ⟨fun h => ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩, fun h h0 => ?_⟩ <;>
    have h1 := congrArg Complex.re h0 <;> have h2 := h.2.2 <;> simp at h1 h2 <;> linarith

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

omit [CharZero 𝕜] in
/-- 1.2.3.5 #2: the integral of `(d + e x^n + f x^(2 n)) (a + b x^n + c x^(2 n))^p` has one term. -/
private theorem rubi1235r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationRec43.rubi1235r2Nondeg.conditions
      IntegrationRec43.rubi1235r2Nondeg.body
      IntegrationRec43.rubi1235r2Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec43.rubi1235r2Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha⟩ := hcs
  obtain ⟨⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hN, hN2⟩, hTi⟩, Or.inl ha⟩, ?_⟩
  refine ((((hasDerivAt_id' t).const_mul d).mul (hasDerivAt_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hT0]
  have hx2 := (double combine hN0).2
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = X at *
  have key : d * (a + b * X + c * X ^ 2 + (p + 1) * (b * (n * X) + c * (2 * n * X ^ 2))) = a *
    (d + e * X + f * X ^ 2) := by
    linear_combination -X * h1 - X ^ 2 * h2
  trans U * (d * (a + b * X + c * X ^ 2 + (p + 1) * (b * (n * X) + c * (2 * n * X ^ 2)))) / (a)
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi1235r2Nondeg_holdsF_real : IntegrationRec43.rubi1235r2Nondeg.HoldsF .real :=
  rubi1235r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1235r2Nondeg_holdsF_complex : IntegrationRec43.rubi1235r2Nondeg.HoldsF .complex :=
  rubi1235r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.5 #3: the same with `e = 0`. -/
private theorem rubi1235r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1235r3Nondeg.conditions
      IntegrationNum1.rubi1235r3Nondeg.body
      IntegrationNum1.rubi1235r3Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1235r3Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hN, hN2⟩, hTi⟩, Or.inl ha⟩, ?_⟩
  refine ((((hasDerivAt_id' t).const_mul d).mul (hasDerivAt_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hT0]
  have hx2 := (double combine hN0).2
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = X at *
  have key : d * (a + b * X + c * X ^ 2 + (p + 1) * (b * (n * X) + c * (2 * n * X ^ 2))) = a *
    (d + f * X ^ 2) := by
    linear_combination (b * d * X + 2 * c * d * X ^ 2) * h1 - X ^ 2 * h2
  trans U * (d * (a + b * X + c * X ^ 2 + (p + 1) * (b * (n * X) + c * (2 * n * X ^ 2)))) / (a)
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi1235r3Nondeg_holdsF_real : IntegrationNum1.rubi1235r3Nondeg.HoldsF .real :=
  rubi1235r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1235r3Nondeg_holdsF_complex : IntegrationNum1.rubi1235r3Nondeg.HoldsF .complex :=
  rubi1235r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.5 #6: the integral of a cubic in `x^n` times `(a + b x^n + c x^(2 n))^p` has one term. -/
private theorem rubi1235r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1235r6Nondeg.conditions
      IntegrationNum1.rubi1235r6Nondeg.body
      IntegrationNum1.rubi1235r6Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1235r6Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, rfl, -, h1, h2, ha, hn⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨ha, hn⟩⟩, ?_⟩
  refine ((((hasDerivAt_id' t).mul (((K.hasDerivAt_var hN0).const_mul _).const_add _)).mul
    (hasDerivAt_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  have ha1 : a ≠ 0 := fun h => ha (by rw [h]; ring)
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hT0]
  have hx2 := (double combine hN0).2
  have hx3 := triple combine hN0
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  rw [hx3]
  generalize P.pow t n = X at *
  have key : (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    (a + b * X + c * X ^ 2) + (a * e + -(b * d * (n * (p + 1) + 1))) * (n * X) *
    (a + b * X + c * X ^ 2) + (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    ((p + 1) * (b * (n * X) + c * (2 * n * X ^ 2))) = (a ^ 2 * (n + 1)) *
    (d + e * X + f * X ^ 2 + g * X ^ 3) := by
    linear_combination -X ^ 3 * h1 - X ^ 2 * h2
  trans U * ((a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    (a + b * X + c * X ^ 2) + (a * e + -(b * d * (n * (p + 1) + 1))) * (n * X) *
    (a + b * X + c * X ^ 2) + (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    ((p + 1) * (b * (n * X) + c * (2 * n * X ^ 2)))) / ((a ^ 2 * (n + 1)))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi1235r6Nondeg_holdsF_real : IntegrationNum1.rubi1235r6Nondeg.HoldsF .real :=
  rubi1235r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1235r6Nondeg_holdsF_complex : IntegrationNum1.rubi1235r6Nondeg.HoldsF .complex :=
  rubi1235r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.5 #8: the same with `f = 0`. -/
private theorem rubi1235r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1235r8Nondeg.conditions
      IntegrationNum1.rubi1235r8Nondeg.body
      IntegrationNum1.rubi1235r8Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1235r8Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, rfl, -, h1, h2, ha, hn⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨ha, hn⟩⟩, ?_⟩
  refine ((((hasDerivAt_id' t).mul (((K.hasDerivAt_var hN0).const_mul _).const_add _)).mul
    (hasDerivAt_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  have ha1 : a ≠ 0 := fun h => ha (by rw [h]; ring)
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hT0]
  have hx2 := (double combine hN0).2
  have hx3 := triple combine hN0
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  rw [hx3]
  generalize P.pow t n = X at *
  have key : (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    (a + b * X + c * X ^ 2) + (a * e + -(b * d * (n * (p + 1) + 1))) * (n * X) *
    (a + b * X + c * X ^ 2) + (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    ((p + 1) * (b * (n * X) + c * (2 * n * X ^ 2))) = (a ^ 2 * (n + 1)) * (d + e * X + g * X ^ 3) := by
    linear_combination -X ^ 3 * h1 + X ^ 2 * h2
  trans U * ((a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    (a + b * X + c * X ^ 2) + (a * e + -(b * d * (n * (p + 1) + 1))) * (n * X) *
    (a + b * X + c * X ^ 2) + (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    ((p + 1) * (b * (n * X) + c * (2 * n * X ^ 2)))) / ((a ^ 2 * (n + 1)))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi1235r8Nondeg_holdsF_real : IntegrationNum1.rubi1235r8Nondeg.HoldsF .real :=
  rubi1235r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1235r8Nondeg_holdsF_complex : IntegrationNum1.rubi1235r8Nondeg.HoldsF .complex :=
  rubi1235r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.5 #7: the same with `e = 0`. -/
private theorem rubi1235r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1235r7Nondeg.conditions
      IntegrationNum1.rubi1235r7Nondeg.body
      IntegrationNum1.rubi1235r7Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1235r7Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, rfl, -, h1, h2, ha, hn⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨ha, hn⟩⟩, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul d).mul
    (((K.hasDerivAt_var hN0).const_mul _).neg.const_add _)).mul
      (hasDerivAt_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  have ha1 : a ≠ 0 := fun h => ha (by rw [h]; ring)
  simp only [Pi.mul_apply, Pi.neg_apply]
  rw [K.pow_add_one p hT0]
  have hx2 := (double combine hN0).2
  have hx3 := triple combine hN0
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  rw [hx3]
  generalize P.pow t n = X at *
  have key : d * ((a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * (a + b * X + c * X ^ 2) +
    (-(b * (n * (p + 1) + 1))) * (n * X) * (a + b * X + c * X ^ 2) +
    (a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * ((p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2)))) = (a ^ 2 * (n + 1)) * (d + f * X ^ 2 + g * X ^ 3) := by
    linear_combination -X ^ 3 * h1 - X ^ 2 * h2
  trans U * (d * ((a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * (a + b * X + c * X ^ 2) +
    (-(b * (n * (p + 1) + 1))) * (n * X) * (a + b * X + c * X ^ 2) +
    (a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * ((p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2))))) / ((a ^ 2 * (n + 1)))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi1235r7Nondeg_holdsF_real : IntegrationNum1.rubi1235r7Nondeg.HoldsF .real :=
  rubi1235r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1235r7Nondeg_holdsF_complex : IntegrationNum1.rubi1235r7Nondeg.HoldsF .complex :=
  rubi1235r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.5 #9: the same with `e = f = 0`. -/
private theorem rubi1235r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi1235r9Nondeg.conditions
      IntegrationNum1.rubi1235r9Nondeg.body
      IntegrationNum1.rubi1235r9Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1235r9Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, rfl, -, h1, h2, ha, hn⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨ha, hn⟩⟩, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul d).mul
    (((K.hasDerivAt_var hN0).const_mul _).neg.const_add _)).mul
      (hasDerivAt_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  have ha1 : a ≠ 0 := fun h => ha (by rw [h]; ring)
  simp only [Pi.mul_apply, Pi.neg_apply]
  rw [K.pow_add_one p hT0]
  have hx2 := (double combine hN0).2
  have hx3 := triple combine hN0
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  rw [hx3]
  generalize P.pow t n = X at *
  have key : d * ((a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * (a + b * X + c * X ^ 2) +
    (-(b * (n * (p + 1) + 1))) * (n * X) * (a + b * X + c * X ^ 2) +
    (a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * ((p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2)))) = (a ^ 2 * (n + 1)) * (d + g * X ^ 3) := by
    linear_combination -X ^ 3 * h1 + X ^ 2 * h2
  trans U * (d * ((a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * (a + b * X + c * X ^ 2) +
    (-(b * (n * (p + 1) + 1))) * (n * X) * (a + b * X + c * X ^ 2) +
    (a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * ((p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2))))) / ((a ^ 2 * (n + 1)))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi1235r9Nondeg_holdsF_real : IntegrationNum1.rubi1235r9Nondeg.HoldsF .real :=
  rubi1235r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1235r9Nondeg_holdsF_complex : IntegrationNum1.rubi1235r9Nondeg.HoldsF .complex :=
  rubi1235r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.2 #10: lowering the exponent of the trinomial. -/
private theorem rubi1232r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationRec104.rubi1232r10Nondeg.conditions
      IntegrationRec104.rubi1232r10Nondeg.body
      IntegrationRec104.rubi1232r10Nondeg.result IntegrationRec104.rubi1232r10Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec104.rubi1232r10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, -, -, -, -, hs, hdd, -⟩ := hcs
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hx2 := (double combine hN0).2
  refine ⟨⟨⟨hX, hN⟩, ⟨hN, hN2⟩, hT.mono fun x h => K.defined_add_neg_one h⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, ⟨hN, hN2⟩, hT⟩, Or.inl ⟨hdd, hs⟩⟩, Or.inl hs⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_scale hXi.self_of_nhds).mul (hasDerivAt_trinomial K hN0
    hN2.self_of_nhds hT.self_of_nhds)).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_neg_one p hT0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = Y at *
  generalize P.pow (d * t) m = X
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  generalize hr : m + 2 * n * p + 1 = s at *
  field_simp
  subst hz hr
  ring

theorem rubi1232r10Nondeg_holdsF_real : IntegrationRec104.rubi1232r10Nondeg.HoldsF .real :=
  rubi1232r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1232r10Nondeg_holdsF_complex : IntegrationRec104.rubi1232r10Nondeg.HoldsF .complex :=
  rubi1232r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.2 #13: raising the exponent of the trinomial. -/
private theorem rubi1232r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1232r13Nondeg.conditions
      IntegrationNum1.rubi1232r13Nondeg.body
      IntegrationNum1.rubi1232r13Nondeg.result IntegrationNum1.rubi1232r13Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1232r13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, -, -, -, -, hk, hD⟩ := hcs
  obtain ⟨⟨⟨ha, hdd⟩, hn⟩, hp⟩ := id hk
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hTi := hT.mono fun x h => K.defined_add_one h
  have hx2 := (double combine hN0).2
  refine ⟨⟨⟨hX, ⟨hN, hN2⟩, hTi⟩, hN⟩, fun Φ h1 => ⟨⟨⟨⟨⟨hXi, hN⟩, ⟨hN, hN2⟩, hTi⟩,
    Or.inl ⟨hk, hD⟩⟩, Or.inl ⟨⟨⟨ha, hn⟩, hp⟩, hD⟩⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_scale hXi.self_of_nhds).mul (((K.hasDerivAt_var hN0).const_mul
    _).const_add _)).mul (hasDerivAt_trinomial K hN0 hN2.self_of_nhds
      hTi.self_of_nhds)).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hT0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = Y at *
  generalize P.pow (d * t) m = X
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  generalize hr : b ^ 2 + -(4 * a * c) = s at *
  field_simp
  subst hz hr
  ring

theorem rubi1232r13Nondeg_holdsF_real : IntegrationNum1.rubi1232r13Nondeg.HoldsF .real :=
  rubi1232r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1232r13Nondeg_holdsF_complex : IntegrationNum1.rubi1232r13Nondeg.HoldsF .complex :=
  rubi1232r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.2 #16: raising the exponent of `d x` by `n`. -/
private theorem rubi1232r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1232r16Nondeg.conditions
      IntegrationNum1.rubi1232r16Nondeg.body
      IntegrationNum1.rubi1232r16Nondeg.result IntegrationNum1.rubi1232r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1232r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, ⟨k, hk⟩, -, -, ⟨ha, hdd⟩, hm⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hT0 := K.ne_of_closed_neg_one hT.self_of_nhds
  have hx2 := (double combine hN0).2
  refine ⟨⟨⟨hX.mono fun x h => K.shift_defined _ _ k h, hN⟩, ⟨hN, hN2⟩, hT⟩, fun Φ h1 =>
    ⟨⟨⟨hXi, Or.inl ⟨⟨ha, hdd⟩, hm⟩⟩, K.int_defined d k hd, Or.inl ⟨ha, ?_⟩⟩, ?_⟩⟩
  · rw [K.pow_int]
    exact zpow_ne_zero k hd
  refine (((K.hasDerivAt_scale hXi.self_of_nhds).mul_const _).add
    (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_int _ _ k hX0]
  rw [hx2] at hT0 ⊢
  simp only [K.pow_int] at *
  rw [mul_zpow]
  have hD := zpow_ne_zero k hd
  generalize d ^ k = D at *
  generalize t ^ k = Y at *
  generalize P.pow (d * t) m = X
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  field_simp
  subst hz
  ring

theorem rubi1232r16Nondeg_holdsF_real : IntegrationNum1.rubi1232r16Nondeg.HoldsF .real :=
  rubi1232r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1232r16Nondeg_holdsF_complex : IntegrationNum1.rubi1232r16Nondeg.HoldsF .complex :=
  rubi1232r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.2 #18: lowering the exponent of `d x` by `2 n`. -/
private theorem rubi1232r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationRec104.rubi1232r18Nondeg.conditions
      IntegrationRec104.rubi1232r18Nondeg.body
      IntegrationRec104.rubi1232r18Nondeg.result IntegrationRec104.rubi1232r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec104.rubi1232r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, ⟨k, hk⟩, -, -, ⟨hc, hm⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hT0 := K.ne_of_closed_neg_one hT.self_of_nhds
  have hx2 := (double combine hN0).2
  have e1 : m + -(2 * (k : 𝕜)) = m + ((-(2 * k) : ℤ) : 𝕜) := by push_cast; ring
  have e2 : m + ((-(2 * k) : ℤ) : 𝕜) + 1 = m + ((-(2 * k) + 1 : ℤ) : 𝕜) := by push_cast; ring
  have e3 : 2 * (k : 𝕜) + -1 = ((2 * k + -1 : ℤ) : 𝕜) := by push_cast; ring
  have e4 : 2 * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hXi := hX.mono fun x h => K.shift_defined (d * x) m (-(2 * k)) h
  have hXj := hX.mono fun x h => e2 ▸ K.shift_defined (d * x) m (-(2 * k) + 1) h
  simp only [e1] at *
  refine ⟨⟨⟨hXi, hN⟩, ⟨hN, hN2⟩, hT⟩, fun Φ h1 => ⟨⟨⟨⟨e3 ▸ K.int_defined d _ hd, hXj⟩,
    Or.inl ⟨hc, hm⟩⟩, e4 ▸ K.int_defined d _ hd, Or.inl hc⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_scale hXj.self_of_nhds).const_mul _).mul_const _).add
    (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hX0, K.pow_add_int _ _ _ hX0]
  rw [hx2] at hT0 ⊢
  rw [e3, e4]
  simp only [K.pow_int] at *
  have h5 : (d * t) ^ (-(2 * k)) * d ^ (2 * k) * (t ^ k) ^ 2 = 1 := by
    rw [zpow_neg, mul_zpow, ← zpow_natCast, ← zpow_mul, mul_comm k]
    have := zpow_ne_zero (2 * k) hd
    have := zpow_ne_zero (2 * k) ht
    push_cast
    field_simp
  rw [zpow_add₀ hd, zpow_neg_one]
  generalize (d * t) ^ (-(2 * k)) = Z at *
  generalize d ^ (2 * k) = D at *
  generalize t ^ k = Y at *
  generalize P.pow (d * t) m = X
  generalize m + ((-(2 * k) : ℤ) : 𝕜) + 1 = s at *
  trans X * (Z * D * Y ^ 2) * (a + b * Y + c * Y ^ 2)⁻¹
  · generalize hz : a + b * Y + c * Y ^ 2 = z at *
    field_simp
    subst hz
    ring
  · rw [h5, mul_one]

theorem rubi1232r18Nondeg_holdsF_real : IntegrationRec104.rubi1232r18Nondeg.HoldsF .real :=
  rubi1232r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1232r18Nondeg_holdsF_complex : IntegrationRec104.rubi1232r18Nondeg.HoldsF .complex :=
  rubi1232r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

end OSR.Rubi.Section1_2_3_2
