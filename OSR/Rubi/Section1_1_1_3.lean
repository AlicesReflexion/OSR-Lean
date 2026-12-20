module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.LinearSplit
public import OSR.Handoff.LinearTransfer
public import OSR.Handoff.NumeratorReduction
public import OSR.Handoff.Lp40Algebra
public import OSR.IntegrationNum1.BinomialProducts
public import OSR.IntegrationRec41
public import OSR.IntegrationRec45
public import OSR.IntegrationRec115

@[expose] public section

/-! # RUBI 4.17.3.0 §1.1.1.3: `(a + b x)^m (c + d x)^n (e + f x)^p`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. -/

namespace OSR.Rubi.Section1_1_1_3

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] AffineTransfer.ratio AffineTransfer.offset AffineTransfer.combine
  AffineTransfer.increment AffineTransfer.decrement LinearParts.affine LinearParts.raised
  LinearParts.pair LinearParts.inverse LinearParts.primitive LinearParts.slope
  LinearParts.residual LinearParts.coeff LinearParts.rubi1113r30Parts LinearSplit.rest
  LinearSplit.result LinearSplit.residuals LinearTransfer.three LinearTransfer.lowerMiddle
  LinearTransfer.lowerFirst NumeratorReduction.numerator

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #2: a linear factor times two powers, when the remaining integral vanishes. -/
private theorem rubi1113r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec41.rubi1113r2Nondeg.conditions
      IntegrationRec41.rubi1113r2Nondeg.body
      IntegrationRec41.rubi1113r2Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec41.rubi1113r2Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, ⟨hd, hf⟩, hs⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hEi := hE.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hEi
  refine ⟨by tauto, ?_⟩
  have h := ((K.hasDerivAt_affine hCi.self_of_nhds).mul
    (K.hasDerivAt_affine hEi.self_of_nhds)).const_mul (b * (d * f * (n + p + 2))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_eq (1) hC0 (show n + 1 = n + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (1) hE0
    (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = U, P.pow (e + f * t) p = V
  simp only [zpow_ofNat]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzC, ← hzE]
  linear_combination (U * V) * hrel

theorem rubi1113r2Nondeg_holdsF_real : IntegrationRec41.rubi1113r2Nondeg.HoldsF .real :=
  rubi1113r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r2Nondeg_holdsF_complex : IntegrationRec41.rubi1113r2Nondeg.HoldsF .complex :=
  rubi1113r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #9: the square of a linear factor times two powers, when the remaining integral vanishes. -/
private theorem rubi1113r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec45.rubi1113r9Nondeg.conditions
      IntegrationRec45.rubi1113r9Nondeg.body
      IntegrationRec45.rubi1113r9Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec45.rubi1113r9Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hrel, ⟨⟨hd2, hf2⟩, hs⟩, hr⟩ := hcs
  have hd : d ≠ 0 := fun h => hd2 (by simp [h])
  have hf : f ≠ 0 := fun h => hf2 (by simp [h])
  obtain ⟨hC, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hEi := hE.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hEi
  refine ⟨by tauto, ?_⟩
  have hL := ((hasDerivAt_id' t).const_mul (b * d * f * (n + p + 2))).const_add
    (2 * a * d * f * (n + p + 3) - b * (d * e * (n + 2) + c * f * (p + 2)))
  have h := (((K.hasDerivAt_affine hCi.self_of_nhds).mul
    (K.hasDerivAt_affine hEi.self_of_nhds)).mul hL).const_mul
    (b * (d ^ 2 * f ^ 2 * (n + p + 2) * (n + p + 3))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (1) hC0 (show n + 1 = n + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (1) hE0
    (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = U, P.pow (e + f * t) p = V
  simp only [zpow_ofNat]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzC, ← hzE]
  linear_combination (U * V) * hrel

theorem rubi1113r9Nondeg_holdsF_real : IntegrationRec45.rubi1113r9Nondeg.HoldsF .real :=
  rubi1113r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r9Nondeg_holdsF_complex : IntegrationRec45.rubi1113r9Nondeg.HoldsF .complex :=
  rubi1113r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #13: one division step, lowering the exponent of `e + f x`. -/
private theorem rubi1113r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1113r13Nondeg.conditions
      IntegrationNum1.rubi1113r13Nondeg.body
      IntegrationNum1.rubi1113r13Nondeg.result IntegrationNum1.rubi1113r13Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1113r13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨⟨hb, hd⟩, hp⟩, -⟩ := hcs
  obtain ⟨hE, hD⟩ := hF
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hAC : a + b * t ≠ 0 ∧ c + d * t ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hAC
  have hEi := hE.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hEi
  have hEj := hE.mono fun x hx => K.defined_add_int (-2) hx
  push_cast at hEj
  refine ⟨by tauto, fun Φ h1 => ⟨by simp_all, ?_⟩⟩
  have h := ((K.hasDerivAt_affine hEi.self_of_nhds).const_mul (f * (b * d * (p + -1))⁻¹)).add
    (h1.const_mul ((b * d)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (-1) hE0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (-2) hE0
    (show p + -2 = p + ((-2 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (e + f * t) p = U
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzA, ← hzC, ← hzE]
  ring

theorem rubi1113r13Nondeg_holdsF_real : IntegrationNum1.rubi1113r13Nondeg.HoldsF .real :=
  rubi1113r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r13Nondeg_holdsF_complex : IntegrationNum1.rubi1113r13Nondeg.HoldsF .complex :=
  rubi1113r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #14: one division step, raising the exponent of `e + f x`. -/
private theorem rubi1113r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1113r14Nondeg.conditions
      IntegrationNum1.rubi1113r14Nondeg.body
      IntegrationNum1.rubi1113r14Nondeg.result IntegrationNum1.rubi1113r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1113r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨⟨hp, hr⟩, hs⟩, -⟩ := hcs
  obtain ⟨hE, hD⟩ := hF
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hAC : a + b * t ≠ 0 ∧ c + d * t ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hAC
  have hEi := hE.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hEi
  refine ⟨by tauto, fun Φ h1 => ⟨by simp_all, ?_⟩⟩
  have h := ((K.hasDerivAt_affine hEi.self_of_nhds).const_mul
    (f * ((p + 1) * (b * e + -(a * f)) * (d * e + -(c * f)))⁻¹)).add
    (h1.const_mul (((b * e + -(a * f)) * (d * e + -(c * f)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (1) hE0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (e + f * t) p = U
  simp only [zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  generalize hr' : b * e + -(a * f) = r at hr ⊢
  generalize hs' : d * e + -(c * f) = s at hs ⊢
  field_simp
  rw [← hzA, ← hzC, ← hzE, ← hr', ← hs']
  ring

theorem rubi1113r14Nondeg_holdsF_real : IntegrationNum1.rubi1113r14Nondeg.HoldsF .real :=
  rubi1113r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r14Nondeg_holdsF_complex : IntegrationNum1.rubi1113r14Nondeg.HoldsF .complex :=
  rubi1113r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #53: one division step by `(e + f x)^2`. -/
private theorem rubi1113r53Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec115.rubi1113r53Nondeg.conditions
      IntegrationRec115.rubi1113r53Nondeg.body
      IntegrationRec115.rubi1113r53Nondeg.result IntegrationRec115.rubi1113r53Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec115.rubi1113r53Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hrel, hf, -, -⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE2 := K.ne_of_closed_neg_one hD.self_of_nhds
  have hE0 : e + f * t ≠ 0 := fun h => hE2 (by simp [h])
  have hf0 : f ≠ 0 := fun h => hf (by simp [h])
  have hAi := hA.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b * d * (f ^ 2)⁻¹)).add
    (h2.const_mul ((b * e + -(a * f)) * (d * e + -(c * f)) * (f ^ 2)⁻¹)) using 1
  rw [K.pow_eq (-1) hA0 (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (-1) hC0
    (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * t) m = U, P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzA, ← hzC, ← hzE]
  linear_combination (-U * V * (e + f * t)) * hrel

theorem rubi1113r53Nondeg_holdsF_real : IntegrationRec115.rubi1113r53Nondeg.HoldsF .real :=
  rubi1113r53Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r53Nondeg_holdsF_complex : IntegrationRec115.rubi1113r53Nondeg.HoldsF .complex :=
  rubi1113r53Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #30: integration by parts, raising the exponent of `a + b x`. -/
private theorem rubi1113r30Parts_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (irrefl : ¬I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" LinearParts.rubi1113r30Parts.conditions
      LinearParts.rubi1113r30Parts.body
      LinearParts.rubi1113r30Parts.result LinearParts.rubi1113r30Parts.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [LinearParts.rubi1113r30Parts])
  have hm := hcs (.gt (.int (-1)) (.var "m")) (by simp [LinearParts.rubi1113r30Parts])
  simp [CondF, DefinedF, evalF] at hb hm
  have hm : env "m" + 1 ≠ 0 := fun h => irrefl (by rwa [eq_neg_of_add_eq_zero_left h] at hm)
  simp [LinearParts.rubi1113r30Parts, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  have hEi := hE.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hEi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_affine hAi.self_of_nhds).mul
    ((K.hasDerivAt_affine hC.self_of_nhds).mul (K.hasDerivAt_affine hE.self_of_nhds)))).const_mul
    ((b * (m + 1))⁻¹)).add (h1.const_mul (-(b * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (1) hA0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (-1) hC0
    (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hE0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * t) m = U, P.pow (c + d * t) n = V, P.pow (e + f * t) p = W
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  ring

theorem rubi1113r30Parts_holdsF_real : LinearParts.rubi1113r30Parts.HoldsF .real :=
  rubi1113r30Parts_holdsF Interp.real PowerExt.real PowerCalc.real
    (by simp [Interp.real])

theorem rubi1113r30Parts_holdsF_complex : LinearParts.rubi1113r30Parts.HoldsF .complex :=
  rubi1113r30Parts_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by simp [Interp.complex])

omit [CharZero 𝕜] in
/-- #26: one factor `c + d x` is distributed. -/
private theorem rubi1113r26Split_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" LinearSplit.rubi1113r26Split.conditions
      LinearSplit.rubi1113r26Split.body
      LinearSplit.rubi1113r26Split.result LinearSplit.rubi1113r26Split.integrals := by
  intro env hcs t hF
  simp [LinearSplit.rubi1113r26Split, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul c).add (h2.const_mul d) using 1
  rw [K.pow_eq (-1) hC0 (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_one]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rubi1113r26Split_holdsF_real : LinearSplit.rubi1113r26Split.HoldsF .real :=
  rubi1113r26Split_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r26Split_holdsF_complex : LinearSplit.rubi1113r26Split.HoldsF .complex :=
  rubi1113r26Split_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #28: one factor `c + d x` is distributed. -/
private theorem rubi1113r28Split_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" LinearSplit.rubi1113r28Split.conditions
      LinearSplit.rubi1113r28Split.body
      LinearSplit.rubi1113r28Split.result LinearSplit.rubi1113r28Split.integrals := by
  intro env hcs t hF
  simp [LinearSplit.rubi1113r28Split, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul c).add (h2.const_mul d) using 1
  rw [K.pow_eq (-1) hC0 (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_one]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rubi1113r28Split_holdsF_real : LinearSplit.rubi1113r28Split.HoldsF .real :=
  rubi1113r28Split_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r28Split_holdsF_complex : LinearSplit.rubi1113r28Split.HoldsF .complex :=
  rubi1113r28Split_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #29: one factor `c + d x` is distributed. -/
private theorem release4173_1113r29Split_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  :
    AntiderivRecHoldsF I P "x" LinearSplit.release4173_1113r29Split.conditions
      LinearSplit.release4173_1113r29Split.body
      LinearSplit.release4173_1113r29Split.result LinearSplit.release4173_1113r29Split.integrals :=
        by
  intro env hcs t hF
  simp [LinearSplit.release4173_1113r29Split, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul c).add (h2.const_mul d) using 1
  rw [K.pow_eq (-1) hC0 (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_one]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem release4173_1113r29Split_holdsF_real : LinearSplit.release4173_1113r29Split.HoldsF .real :=
  release4173_1113r29Split_holdsF Interp.real PowerExt.real PowerCalc.real

theorem release4173_1113r29Split_holdsF_complex : LinearSplit.release4173_1113r29Split.HoldsF
  .complex :=
  release4173_1113r29Split_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #31: one factor `c + d x` is distributed. -/
private theorem release4173_1113r31Split_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  :
    AntiderivRecHoldsF I P "x" LinearSplit.release4173_1113r31Split.conditions
      LinearSplit.release4173_1113r31Split.body
      LinearSplit.release4173_1113r31Split.result LinearSplit.release4173_1113r31Split.integrals :=
        by
  intro env hcs t hF
  simp [LinearSplit.release4173_1113r31Split, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul c).add (h2.const_mul d) using 1
  rw [K.pow_eq (-1) hC0 (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_one]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem release4173_1113r31Split_holdsF_real : LinearSplit.release4173_1113r31Split.HoldsF .real :=
  release4173_1113r31Split_holdsF Interp.real PowerExt.real PowerCalc.real

theorem release4173_1113r31Split_holdsF_complex : LinearSplit.release4173_1113r31Split.HoldsF
  .complex :=
  release4173_1113r31Split_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #25: `c + d x = (c - a d / b) + (d / b) (a + b x)`. -/
private theorem rubi1113r25Transfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" LinearTransfer.rubi1113r25Transfer.conditions
      LinearTransfer.rubi1113r25Transfer.body
      LinearTransfer.rubi1113r25Transfer.result LinearTransfer.rubi1113r25Transfer.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [LinearTransfer.rubi1113r25Transfer])
  simp [CondF, DefinedF, evalF] at hb
  simp [LinearTransfer.rubi1113r25Transfer, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (c - a * (d * b⁻¹))).add (h2.const_mul (d * b⁻¹)) using 1
  rw [K.pow_eq (1) hA0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (-1) hC0
    (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * t) m = U, P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_ofNat]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rubi1113r25Transfer_holdsF_real : LinearTransfer.rubi1113r25Transfer.HoldsF .real :=
  rubi1113r25Transfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r25Transfer_holdsF_complex : LinearTransfer.rubi1113r25Transfer.HoldsF .complex :=
  rubi1113r25Transfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #24: `c + d x = (c - a d / b) + (d / b) (a + b x)`. -/
private theorem rubi1113r24Transfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" LinearTransfer.rubi1113r24Transfer.conditions
      LinearTransfer.rubi1113r24Transfer.body
      LinearTransfer.rubi1113r24Transfer.result LinearTransfer.rubi1113r24Transfer.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [LinearTransfer.rubi1113r24Transfer])
  simp [CondF, DefinedF, evalF] at hb
  simp [LinearTransfer.rubi1113r24Transfer, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (c - a * (d * b⁻¹))).add (h2.const_mul (d * b⁻¹)) using 1
  rw [K.pow_eq (1) hA0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (-1) hC0
    (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * t) m = U, P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_ofNat]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rubi1113r24Transfer_holdsF_real : LinearTransfer.rubi1113r24Transfer.HoldsF .real :=
  rubi1113r24Transfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r24Transfer_holdsF_complex : LinearTransfer.rubi1113r24Transfer.HoldsF .complex :=
  rubi1113r24Transfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #27: `c + d x = (c - a d / b) + (d / b) (a + b x)`. -/
private theorem release4173_1113r27Transfer_holdsF (I : Interp 𝕜) (P : PowerExt I)
  (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" LinearTransfer.release4173_1113r27Transfer.conditions
      LinearTransfer.release4173_1113r27Transfer.body
      LinearTransfer.release4173_1113r27Transfer.result
        LinearTransfer.release4173_1113r27Transfer.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [LinearTransfer.release4173_1113r27Transfer])
  simp [CondF, DefinedF, evalF] at hb
  simp [LinearTransfer.release4173_1113r27Transfer, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (c - a * (d * b⁻¹))).add (h2.const_mul (d * b⁻¹)) using 1
  rw [K.pow_eq (1) hA0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (-1) hC0
    (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * t) m = U, P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_ofNat]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem release4173_1113r27Transfer_holdsF_real : LinearTransfer.release4173_1113r27Transfer.HoldsF
  .real :=
  release4173_1113r27Transfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem
  release4173_1113r27Transfer_holdsF_complex : LinearTransfer.release4173_1113r27Transfer.HoldsF
  .complex :=
  release4173_1113r27Transfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #27: `a + b x = (a - c b / d) + (b / d) (c + d x)`. -/
private theorem rubi1113r27Transfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" LinearTransfer.rubi1113r27Transfer.conditions
      LinearTransfer.rubi1113r27Transfer.body
      LinearTransfer.rubi1113r27Transfer.result LinearTransfer.rubi1113r27Transfer.integrals := by
  intro env hcs t hF
  simp [LinearTransfer.rubi1113r27Transfer, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, hd⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hAi := hA.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (a - c * (b * d⁻¹))).add (h2.const_mul (b * d⁻¹)) using 1
  rw [K.pow_eq (-1) hA0 (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (1) hC0
    (show n + 1 = n + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * t) m = U, P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  ring

theorem rubi1113r27Transfer_holdsF_real : LinearTransfer.rubi1113r27Transfer.HoldsF .real :=
  rubi1113r27Transfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r27Transfer_holdsF_complex : LinearTransfer.rubi1113r27Transfer.HoldsF .complex :=
  rubi1113r27Transfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #19: one factor `a + b x = (a - c b / d) + (b / d) (c + d x)` is transferred. -/
private theorem squareTransfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" NumeratorReduction.squareTransfer.conditions
      NumeratorReduction.squareTransfer.body
      NumeratorReduction.squareTransfer.result NumeratorReduction.squareTransfer.integrals := by
  intro env hcs t hF
  simp [NumeratorReduction.squareTransfer, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hd⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (a - c * (b * d⁻¹))).add (h2.const_mul (b * d⁻¹)) using 1
  rw [K.pow_eq (1) hC0 (show n + 1 = n + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem squareTransfer_holdsF_real : NumeratorReduction.squareTransfer.HoldsF .real :=
  squareTransfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem squareTransfer_holdsF_complex : NumeratorReduction.squareTransfer.HoldsF .complex :=
  squareTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #1: `(a + b x) (c + d x) = a c + b d x^2` when `b c + a d = 0`. -/
private theorem r1113c1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp40Algebra.r1113c1.conditions Lp40Algebra.r1113c1.body
      Lp40Algebra.r1113c1.result Lp40Algebra.r1113c1.integrals := by
  intro env hcs t hF
  simp [Lp40Algebra.r1113c1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hrel, rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have factor (x : 𝕜) : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by
    linear_combination -x * hrel
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (a * c + b * d * x ^ 2) k := by
    filter_upwards [hA, hC] with x h₁ h₂
    exact K.int_defined _ k (factor x ▸ mul_ne_zero (K.ne_zero _ _ h₁) (K.ne_zero _ _ h₂))
  refine ⟨⟨hQ, hE⟩, fun Φ h => ?_⟩
  rwa [K.pow_int, factor, mul_zpow, ← K.pow_int, ← K.pow_int] at h

theorem r1113c1_holdsF_real : Lp40Algebra.r1113c1.HoldsF .real :=
  r1113c1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1113c1_holdsF_complex : Lp40Algebra.r1113c1.HoldsF .complex :=
  r1113c1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end OSR.Rubi.Section1_1_1_3
