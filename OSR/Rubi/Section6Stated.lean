module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section6_1_11
public import OSR.Rubi.Stated.Section6_1_13
public import OSR.Rubi.Stated.Section6_5_11
public import OSR.Rubi.Stated.Section6_7_7
public import OSR.Rubi.Stated.Section6_7_9

@[expose] public section

/-! # RUBI chapter 6: hyperbolic functions, mechanically stated rules

Proofs under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. -/

namespace OSR.Rubi.Section6Stated

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

private theorem complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.11 #1: rewriting as another integral. -/
private theorem rubi6111r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_1_11.rubi6111r1.conditions
      Rubi.Section6_1_11.rubi6111r1.body Rubi.Section6_1_11.rubi6111r1.result
      Rubi.Section6_1_11.rubi6111r1.integrals := by
  intro env hcs t hF
  simp [Rubi.Section6_1_11.rubi6111r1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi6111r1_holdsF_real : Rubi.Section6_1_11.rubi6111r1.HoldsF .real :=
  rubi6111r1_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi6111r1_holdsF_complex : Rubi.Section6_1_11.rubi6111r1.HoldsF .complex :=
  rubi6111r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #2: rewriting as another integral. -/
private theorem rubi6111r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_1_11.rubi6111r2.conditions
      Rubi.Section6_1_11.rubi6111r2.body Rubi.Section6_1_11.rubi6111r2.result
      Rubi.Section6_1_11.rubi6111r2.integrals := by
  intro env hcs t hF
  simp [Rubi.Section6_1_11.rubi6111r2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi6111r2_holdsF_real : Rubi.Section6_1_11.rubi6111r2.HoldsF .real :=
  rubi6111r2_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi6111r2_holdsF_complex : Rubi.Section6_1_11.rubi6111r2.HoldsF .complex :=
  rubi6111r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #5: rewriting as another integral. -/
private theorem rubi6111r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_1_11.rubi6111r5.conditions
      Rubi.Section6_1_11.rubi6111r5.body Rubi.Section6_1_11.rubi6111r5.result
      Rubi.Section6_1_11.rubi6111r5.integrals := by
  intro env hcs t hF
  simp [Rubi.Section6_1_11.rubi6111r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi6111r5_holdsF_real : Rubi.Section6_1_11.rubi6111r5.HoldsF .real :=
  rubi6111r5_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi6111r5_holdsF_complex : Rubi.Section6_1_11.rubi6111r5.HoldsF .complex :=
  rubi6111r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #6: rewriting as another integral. -/
private theorem rubi6111r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_1_11.rubi6111r6.conditions
      Rubi.Section6_1_11.rubi6111r6.body Rubi.Section6_1_11.rubi6111r6.result
      Rubi.Section6_1_11.rubi6111r6.integrals := by
  intro env hcs t hF
  simp [Rubi.Section6_1_11.rubi6111r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi6111r6_holdsF_real : Rubi.Section6_1_11.rubi6111r6.HoldsF .real :=
  rubi6111r6_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi6111r6_holdsF_complex : Rubi.Section6_1_11.rubi6111r6.HoldsF .complex :=
  rubi6111r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #9: rewriting as the same integral. -/
private theorem rubi6111r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_1_11.rubi6111r9.conditions
      Rubi.Section6_1_11.rubi6111r9.body Rubi.Section6_1_11.rubi6111r9.result
      Rubi.Section6_1_11.rubi6111r9.integrals := by
  intro env _ t hF
  simp [Rubi.Section6_1_11.rubi6111r9, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi6111r9_holdsF_real : Rubi.Section6_1_11.rubi6111r9.HoldsF .real :=
  rubi6111r9_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi6111r9_holdsF_complex : Rubi.Section6_1_11.rubi6111r9.HoldsF .complex :=
  rubi6111r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #10: rewriting as the same integral. -/
private theorem rubi6111r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_1_11.rubi6111r10.conditions
      Rubi.Section6_1_11.rubi6111r10.body Rubi.Section6_1_11.rubi6111r10.result
      Rubi.Section6_1_11.rubi6111r10.integrals := by
  intro env _ t hF
  simp [Rubi.Section6_1_11.rubi6111r10, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi6111r10_holdsF_real : Rubi.Section6_1_11.rubi6111r10.HoldsF .real :=
  rubi6111r10_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi6111r10_holdsF_complex : Rubi.Section6_1_11.rubi6111r10.HoldsF .complex :=
  rubi6111r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #11: rewriting as another integral. -/
private theorem rubi6111r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_1_11.rubi6111r11.conditions
      Rubi.Section6_1_11.rubi6111r11.body Rubi.Section6_1_11.rubi6111r11.result
      Rubi.Section6_1_11.rubi6111r11.integrals := by
  intro env hcs t hF
  simp [Rubi.Section6_1_11.rubi6111r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi6111r11_holdsF_real : Rubi.Section6_1_11.rubi6111r11.HoldsF .real :=
  rubi6111r11_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi6111r11_holdsF_complex : Rubi.Section6_1_11.rubi6111r11.HoldsF .complex :=
  rubi6111r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #12: rewriting as another integral. -/
private theorem rubi6111r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_1_11.rubi6111r12.conditions
      Rubi.Section6_1_11.rubi6111r12.body Rubi.Section6_1_11.rubi6111r12.result
      Rubi.Section6_1_11.rubi6111r12.integrals := by
  intro env hcs t hF
  simp [Rubi.Section6_1_11.rubi6111r12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi6111r12_holdsF_real : Rubi.Section6_1_11.rubi6111r12.HoldsF .real :=
  rubi6111r12_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi6111r12_holdsF_complex : Rubi.Section6_1_11.rubi6111r12.HoldsF .complex :=
  rubi6111r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #17: rewriting as another integral. -/
private theorem rubi6111r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_1_11.rubi6111r17.conditions
      Rubi.Section6_1_11.rubi6111r17.body Rubi.Section6_1_11.rubi6111r17.result
      Rubi.Section6_1_11.rubi6111r17.integrals := by
  intro env hcs t hF
  simp [Rubi.Section6_1_11.rubi6111r17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hi2, hi3, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi6111r17_holdsF_real : Rubi.Section6_1_11.rubi6111r17.HoldsF .real :=
  rubi6111r17_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi6111r17_holdsF_complex : Rubi.Section6_1_11.rubi6111r17.HoldsF .complex :=
  rubi6111r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #18: rewriting as another integral. -/
private theorem rubi6111r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_1_11.rubi6111r18.conditions
      Rubi.Section6_1_11.rubi6111r18.body Rubi.Section6_1_11.rubi6111r18.result
      Rubi.Section6_1_11.rubi6111r18.integrals := by
  intro env hcs t hF
  simp [Rubi.Section6_1_11.rubi6111r18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hi2, hi3, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi6111r18_holdsF_real : Rubi.Section6_1_11.rubi6111r18.HoldsF .real :=
  rubi6111r18_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi6111r18_holdsF_complex : Rubi.Section6_1_11.rubi6111r18.HoldsF .complex :=
  rubi6111r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #21: rewriting as the same integral. -/
private theorem rubi6111r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_1_11.rubi6111r21.conditions
      Rubi.Section6_1_11.rubi6111r21.body Rubi.Section6_1_11.rubi6111r21.result
      Rubi.Section6_1_11.rubi6111r21.integrals := by
  intro env _ t hF
  simp [Rubi.Section6_1_11.rubi6111r21, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi6111r21_holdsF_real : Rubi.Section6_1_11.rubi6111r21.HoldsF .real :=
  rubi6111r21_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi6111r21_holdsF_complex : Rubi.Section6_1_11.rubi6111r21.HoldsF .complex :=
  rubi6111r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #22: rewriting as the same integral. -/
private theorem rubi6111r22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_1_11.rubi6111r22.conditions
      Rubi.Section6_1_11.rubi6111r22.body Rubi.Section6_1_11.rubi6111r22.result
      Rubi.Section6_1_11.rubi6111r22.integrals := by
  intro env _ t hF
  simp [Rubi.Section6_1_11.rubi6111r22, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi6111r22_holdsF_real : Rubi.Section6_1_11.rubi6111r22.HoldsF .real :=
  rubi6111r22_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi6111r22_holdsF_complex : Rubi.Section6_1_11.rubi6111r22.HoldsF .complex :=
  rubi6111r22_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.13 #19: rewriting as the same integral. -/
private theorem rubi6113r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_1_13.rubi6113r19.conditions
      Rubi.Section6_1_13.rubi6113r19.body Rubi.Section6_1_13.rubi6113r19.result
      Rubi.Section6_1_13.rubi6113r19.integrals := by
  intro env _ t hF
  simp [Rubi.Section6_1_13.rubi6113r19, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two] at *
  tauto

theorem rubi6113r19_holdsF_real : Rubi.Section6_1_13.rubi6113r19.HoldsF .real :=
  rubi6113r19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi6113r19_holdsF_complex : Rubi.Section6_1_13.rubi6113r19.HoldsF .complex :=
  rubi6113r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.13 #20: rewriting as the same integral. -/
private theorem rubi6113r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_1_13.rubi6113r20.conditions
      Rubi.Section6_1_13.rubi6113r20.body Rubi.Section6_1_13.rubi6113r20.result
      Rubi.Section6_1_13.rubi6113r20.integrals := by
  intro env _ t hF
  simp [Rubi.Section6_1_13.rubi6113r20, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two] at *
  tauto

theorem rubi6113r20_holdsF_real : Rubi.Section6_1_13.rubi6113r20.HoldsF .real :=
  rubi6113r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi6113r20_holdsF_complex : Rubi.Section6_1_13.rubi6113r20.HoldsF .complex :=
  rubi6113r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.5.11 #3: rewriting as the same integral. -/
private theorem rubi6511r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_5_11.rubi6511r3.conditions
      Rubi.Section6_5_11.rubi6511r3.body Rubi.Section6_5_11.rubi6511r3.result
      Rubi.Section6_5_11.rubi6511r3.integrals := by
  intro env _ t hF
  simp [Rubi.Section6_5_11.rubi6511r3, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi6511r3_holdsF_real : Rubi.Section6_5_11.rubi6511r3.HoldsF .real :=
  rubi6511r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi6511r3_holdsF_complex : Rubi.Section6_5_11.rubi6511r3.HoldsF .complex :=
  rubi6511r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.5.11 #4: rewriting as the same integral. -/
private theorem rubi6511r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_5_11.rubi6511r4.conditions
      Rubi.Section6_5_11.rubi6511r4.body Rubi.Section6_5_11.rubi6511r4.result
      Rubi.Section6_5_11.rubi6511r4.integrals := by
  intro env _ t hF
  simp [Rubi.Section6_5_11.rubi6511r4, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi6511r4_holdsF_real : Rubi.Section6_5_11.rubi6511r4.HoldsF .real :=
  rubi6511r4_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi6511r4_holdsF_complex : Rubi.Section6_5_11.rubi6511r4.HoldsF .complex :=
  rubi6511r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.5.11 #11: rewriting as the same integral. -/
private theorem rubi6511r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_5_11.rubi6511r11.conditions
      Rubi.Section6_5_11.rubi6511r11.body Rubi.Section6_5_11.rubi6511r11.result
      Rubi.Section6_5_11.rubi6511r11.integrals := by
  intro env _ t hF
  simp [Rubi.Section6_5_11.rubi6511r11, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi6511r11_holdsF_real : Rubi.Section6_5_11.rubi6511r11.HoldsF .real :=
  rubi6511r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi6511r11_holdsF_complex : Rubi.Section6_5_11.rubi6511r11.HoldsF .complex :=
  rubi6511r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.5.11 #12: rewriting as the same integral. -/
private theorem rubi6511r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_5_11.rubi6511r12.conditions
      Rubi.Section6_5_11.rubi6511r12.body Rubi.Section6_5_11.rubi6511r12.result
      Rubi.Section6_5_11.rubi6511r12.integrals := by
  intro env _ t hF
  simp [Rubi.Section6_5_11.rubi6511r12, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi6511r12_holdsF_real : Rubi.Section6_5_11.rubi6511r12.HoldsF .real :=
  rubi6511r12_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi6511r12_holdsF_complex : Rubi.Section6_5_11.rubi6511r12.HoldsF .complex :=
  rubi6511r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.7 #32: splitting into two integrals. -/
private theorem rubi677r32_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_7_7.rubi677r32.conditions
      Rubi.Section6_7_7.rubi677r32.body Rubi.Section6_7_7.rubi677r32.result
      Rubi.Section6_7_7.rubi677r32.integrals := by
  intro env hcs t hF
  simp [Rubi.Section6_7_7.rubi677r32, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "i" = i at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, he3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add h2).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize hz4 : f + g * sh1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi677r32_holdsF_real : Rubi.Section6_7_7.rubi677r32.HoldsF .real :=
  rubi677r32_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi677r32_holdsF_complex : Rubi.Section6_7_7.rubi677r32.HoldsF .complex :=
  rubi677r32_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.7.9 #7: splitting into two integrals. -/
private theorem rubi679r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_7_9.rubi679r7.conditions
      Rubi.Section6_7_9.rubi679r7.body Rubi.Section6_7_9.rubi679r7.result
      Rubi.Section6_7_9.rubi679r7.integrals := by
  intro env hcs t hF
  simp [Rubi.Section6_7_9.rubi679r7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨hi1, hl1, he1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (c + d * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (c + d * t)) (n + (-2)) = P.pow (I.fn Op1.cosh (c + d * t)) n /
    (I.fn Op1.cosh (c + d * t)) ^ 2 := by
    rw [K.pow_shift hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 h2 hp1
  generalize P.pow (I.fn Op1.cosh (c + d * t)) (n + (-2)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (c + d * t)) n = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W3 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * sh1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rubi679r7_holdsF_real : Rubi.Section6_7_9.rubi679r7.HoldsF .real :=
  rubi679r7_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi679r7_holdsF_complex : Rubi.Section6_7_9.rubi679r7.HoldsF .complex :=
  rubi679r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex complex_ord

/-- 6.7.9 #15: splitting into two integrals. -/
private theorem rubi679r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section6_7_9.rubi679r15.conditions
      Rubi.Section6_7_9.rubi679r15.body Rubi.Section6_7_9.rubi679r15.result
      Rubi.Section6_7_9.rubi679r15.integrals := by
  intro env hcs t hF
  simp [Rubi.Section6_7_9.rubi679r15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sech_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sech (c + d * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sech (c + d * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdftanh := hbb.mono fun x h => fc.tanh_of _ (fc.sech_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sech (c + d * t)) (n + 2) = P.pow (I.fn Op1.sech (c + d * t)) n *
    (I.fn Op1.sech (c + d * t)) ^ 2 :=
    K.pow_shift hbc0 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.sech (c + d * t)) (n + 1) = P.pow (I.fn Op1.sech (c + d * t)) n *
    (I.fn Op1.sech (c + d * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow ((I.fn Op1.cosh (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.fn Op1.cosh (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.fn Op1.cosh (c + d * t))⁻¹) n = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  have hbc_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hz5 : a + b * sh1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rubi679r15_holdsF_real : Rubi.Section6_7_9.rubi679r15.HoldsF .real :=
  rubi679r15_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi679r15_holdsF_complex : Rubi.Section6_7_9.rubi679r15.HoldsF .complex :=
  rubi679r15_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end OSR.Rubi.Section6Stated
