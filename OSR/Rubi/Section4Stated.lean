module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section4_1_10
public import OSR.Rubi.Stated.Section4_1_11
public import OSR.Rubi.Stated.Section4_1_12
public import OSR.Rubi.Stated.Section4_1_13
public import OSR.Rubi.Stated.Section4_1_1_3
public import OSR.Rubi.Stated.Section4_1_2_1
public import OSR.Rubi.Stated.Section4_1_2_2
public import OSR.Rubi.Stated.Section4_1_2_3
public import OSR.Rubi.Stated.Section4_1_3_1
public import OSR.Rubi.Stated.Section4_1_4_1
public import OSR.Rubi.Stated.Section4_1_4_2
public import OSR.Rubi.Stated.Section4_1_5
public import OSR.Rubi.Stated.Section4_1_7
public import OSR.Rubi.Stated.Section4_3_10
public import OSR.Rubi.Stated.Section4_3_11
public import OSR.Rubi.Stated.Section4_3_12
public import OSR.Rubi.Stated.Section4_3_1_3
public import OSR.Rubi.Stated.Section4_3_2_1
public import OSR.Rubi.Stated.Section4_3_2_3
public import OSR.Rubi.Stated.Section4_3_7
public import OSR.Rubi.Stated.Section4_5_10
public import OSR.Rubi.Stated.Section4_5_11
public import OSR.Rubi.Stated.Section4_5_1_1
public import OSR.Rubi.Stated.Section4_5_1_2
public import OSR.Rubi.Stated.Section4_5_1_3
public import OSR.Rubi.Stated.Section4_5_1_4
public import OSR.Rubi.Stated.Section4_5_2_1
public import OSR.Rubi.Stated.Section4_5_2_2
public import OSR.Rubi.Stated.Section4_5_3_1
public import OSR.Rubi.Stated.Section4_5_4_1
public import OSR.Rubi.Stated.Section4_5_4_2
public import OSR.Rubi.Stated.Section4_5_7
public import OSR.Rubi.Stated.Section4_7_7

@[expose] public section

/-! # RUBI chapter 4: trigonometric functions, mechanically stated rules

Proofs under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. -/

namespace OSR.Rubi.Section4Stated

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
/-- 4.1.1.3 #5: rewriting as the same integral. -/
private theorem rubi4113r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_1_3.rubi4113r5.conditions
      Rubi.Section4_1_1_3.rubi4113r5.body Rubi.Section4_1_1_3.rubi4113r5.result
      Rubi.Section4_1_1_3.rubi4113r5.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_1_3.rubi4113r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4113r5_holdsF_real : Rubi.Section4_1_1_3.rubi4113r5.HoldsF .real :=
  rubi4113r5_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4113r5_holdsF_complex : Rubi.Section4_1_1_3.rubi4113r5.HoldsF .complex :=
  rubi4113r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.1.3 #17: rewriting as the same integral. -/
private theorem rubi4113r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_1_3.rubi4113r17.conditions
      Rubi.Section4_1_1_3.rubi4113r17.body Rubi.Section4_1_1_3.rubi4113r17.result
      Rubi.Section4_1_1_3.rubi4113r17.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_1_3.rubi4113r17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4113r17_holdsF_real : Rubi.Section4_1_1_3.rubi4113r17.HoldsF .real :=
  rubi4113r17_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4113r17_holdsF_complex : Rubi.Section4_1_1_3.rubi4113r17.HoldsF .complex :=
  rubi4113r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.1.3 #27: rewriting as the same integral. -/
private theorem rubi4113r27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_1_3.rubi4113r27.conditions
      Rubi.Section4_1_1_3.rubi4113r27.body Rubi.Section4_1_1_3.rubi4113r27.result
      Rubi.Section4_1_1_3.rubi4113r27.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_1_3.rubi4113r27, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4113r27_holdsF_real : Rubi.Section4_1_1_3.rubi4113r27.HoldsF .real :=
  rubi4113r27_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4113r27_holdsF_complex : Rubi.Section4_1_1_3.rubi4113r27.HoldsF .complex :=
  rubi4113r27_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.2.1 #92: rewriting as the same integral. -/
private theorem rubi4121r92_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_2_1.rubi4121r92.conditions
      Rubi.Section4_1_2_1.rubi4121r92.body Rubi.Section4_1_2_1.rubi4121r92.result
      Rubi.Section4_1_2_1.rubi4121r92.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_2_1.rubi4121r92, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4121r92_holdsF_real : Rubi.Section4_1_2_1.rubi4121r92.HoldsF .real :=
  rubi4121r92_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4121r92_holdsF_complex : Rubi.Section4_1_2_1.rubi4121r92.HoldsF .complex :=
  rubi4121r92_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 4.1.2.2 #42: raising `m` by 1. -/
private theorem rubi4122r42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_2_2.rubi4122r42.conditions
      Rubi.Section4_1_2_2.rubi4122r42.body Rubi.Section4_1_2_2.rubi4122r42.result
      Rubi.Section4_1_2_2.rubi4122r42.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_2_2.rubi4122r42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, -, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W2 at *
  generalize P.pow (d * I.sin (e + f * t)) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi4122r42_holdsF_real : Rubi.Section4_1_2_2.rubi4122r42.HoldsF .real :=
  rubi4122r42_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4122r42_holdsF_complex : Rubi.Section4_1_2_2.rubi4122r42.HoldsF .complex :=
  rubi4122r42_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.2.2 #92: rewriting as the same integral. -/
private theorem rubi4122r92_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_2_2.rubi4122r92.conditions
      Rubi.Section4_1_2_2.rubi4122r92.body Rubi.Section4_1_2_2.rubi4122r92.result
      Rubi.Section4_1_2_2.rubi4122r92.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_2_2.rubi4122r92, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4122r92_holdsF_real : Rubi.Section4_1_2_2.rubi4122r92.HoldsF .real :=
  rubi4122r92_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4122r92_holdsF_complex : Rubi.Section4_1_2_2.rubi4122r92.HoldsF .complex :=
  rubi4122r92_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.2.3 #26: rewriting as the same integral. -/
private theorem rubi4123r26_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_2_3.rubi4123r26.conditions
      Rubi.Section4_1_2_3.rubi4123r26.body Rubi.Section4_1_2_3.rubi4123r26.result
      Rubi.Section4_1_2_3.rubi4123r26.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_2_3.rubi4123r26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4123r26_holdsF_real : Rubi.Section4_1_2_3.rubi4123r26.HoldsF .real :=
  rubi4123r26_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4123r26_holdsF_complex : Rubi.Section4_1_2_3.rubi4123r26.HoldsF .complex :=
  rubi4123r26_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.3.1 #42: rewriting as the same integral. -/
private theorem rubi4131r42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_3_1.rubi4131r42.conditions
      Rubi.Section4_1_3_1.rubi4131r42.body Rubi.Section4_1_3_1.rubi4131r42.result
      Rubi.Section4_1_3_1.rubi4131r42.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_3_1.rubi4131r42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4131r42_holdsF_real : Rubi.Section4_1_3_1.rubi4131r42.HoldsF .real :=
  rubi4131r42_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4131r42_holdsF_complex : Rubi.Section4_1_3_1.rubi4131r42.HoldsF .complex :=
  rubi4131r42_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.4.1 #8: splitting into two integrals. -/
private theorem rubi4141r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_4_1.rubi4141r8.conditions
      Rubi.Section4_1_4_1.rubi4141r8.body Rubi.Section4_1_4_1.rubi4141r8.result
      Rubi.Section4_1_4_1.rubi4141r8.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_4_1.rubi4141r8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two] at *
  have hba := hF
  obtain ⟨he1, -⟩ := hcs
  have hv1 : C = -(A + (-B)) := by linear_combination he1
  subst hv1
  clear he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba h1 h2
  generalize P.pow (a + b * I.sin (e + f * t)) m = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi4141r8_holdsF_real : Rubi.Section4_1_4_1.rubi4141r8.HoldsF .real :=
  rubi4141r8_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4141r8_holdsF_complex : Rubi.Section4_1_4_1.rubi4141r8.HoldsF .complex :=
  rubi4141r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.4.1 #9: splitting into two integrals. -/
private theorem rubi4141r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_4_1.rubi4141r9.conditions
      Rubi.Section4_1_4_1.rubi4141r9.body Rubi.Section4_1_4_1.rubi4141r9.result
      Rubi.Section4_1_4_1.rubi4141r9.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_4_1.rubi4141r9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two] at *
  have hba := hF
  obtain ⟨he1, -⟩ := hcs
  have hv1 : C = -A := by linear_combination he1
  subst hv1
  clear he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba h1 h2
  generalize P.pow (a + b * I.sin (e + f * t)) m = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi4141r9_holdsF_real : Rubi.Section4_1_4_1.rubi4141r9.HoldsF .real :=
  rubi4141r9_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4141r9_holdsF_complex : Rubi.Section4_1_4_1.rubi4141r9.HoldsF .complex :=
  rubi4141r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.4.2 #37: rewriting as the same integral. -/
private theorem rubi4142r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_4_2.rubi4142r37.conditions
      Rubi.Section4_1_4_2.rubi4142r37.body Rubi.Section4_1_4_2.rubi4142r37.result
      Rubi.Section4_1_4_2.rubi4142r37.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_4_2.rubi4142r37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4142r37_holdsF_real : Rubi.Section4_1_4_2.rubi4142r37.HoldsF .real :=
  rubi4142r37_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4142r37_holdsF_complex : Rubi.Section4_1_4_2.rubi4142r37.HoldsF .complex :=
  rubi4142r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.4.2 #38: rewriting as the same integral. -/
private theorem rubi4142r38_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_4_2.rubi4142r38.conditions
      Rubi.Section4_1_4_2.rubi4142r38.body Rubi.Section4_1_4_2.rubi4142r38.result
      Rubi.Section4_1_4_2.rubi4142r38.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_4_2.rubi4142r38, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4142r38_holdsF_real : Rubi.Section4_1_4_2.rubi4142r38.HoldsF .real :=
  rubi4142r38_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4142r38_holdsF_complex : Rubi.Section4_1_4_2.rubi4142r38.HoldsF .complex :=
  rubi4142r38_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 4.1.5 #25: splitting into three integrals. -/
private theorem rubi415r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_5.rubi415r25.conditions
      Rubi.Section4_1_5.rubi415r25.body Rubi.Section4_1_5.rubi415r25.result
      Rubi.Section4_1_5.rubi415r25.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_5.rubi415r25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hl2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 h3 => ?_⟩
  refine (((h1.const_mul _).fun_add (h2.const_mul _)).fun_add (h3.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 := by
    rw [K.pow_shift hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp3 : P.pow (I.sin (c + d * t)) (m + 2) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  have hp4 : P.pow (I.sin (c + d * t)) (m + 1) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hd1 hd2 hd3 hd4 h1 h2 h3 hp1 hp2 hp3 hp4
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  generalize P.pow (I.sin (c + d * t)) (m + 2) = W4 at *
  generalize P.pow (I.sin (c + d * t)) (m + 1) = W5 at *
  generalize P.pow (I.sin (c + d * t)) m = W6 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi415r25_holdsF_real : Rubi.Section4_1_5.rubi415r25.HoldsF .real :=
  rubi415r25_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi415r25_holdsF_complex : Rubi.Section4_1_5.rubi415r25.HoldsF .complex :=
  rubi415r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex complex_ord

/-- 4.1.5 #26: splitting into three integrals. -/
private theorem rubi415r26_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_5.rubi415r26.conditions
      Rubi.Section4_1_5.rubi415r26.body Rubi.Section4_1_5.rubi415r26.result
      Rubi.Section4_1_5.rubi415r26.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_5.rubi415r26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hl2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 h3 => ?_⟩
  refine (((h1.const_mul _).fun_add (h2.const_mul _)).fun_add (h3.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 := by
    rw [K.pow_shift hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp3 : P.pow (I.cos (c + d * t)) (m + 2) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  have hp4 : P.pow (I.cos (c + d * t)) (m + 1) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hd1 hd2 hd3 hd4 h1 h2 h3 hp1 hp2 hp3 hp4
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  generalize P.pow (I.cos (c + d * t)) (m + 2) = W4 at *
  generalize P.pow (I.cos (c + d * t)) (m + 1) = W5 at *
  generalize P.pow (I.cos (c + d * t)) m = W6 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi415r26_holdsF_real : Rubi.Section4_1_5.rubi415r26.HoldsF .real :=
  rubi415r26_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi415r26_holdsF_complex : Rubi.Section4_1_5.rubi415r26.HoldsF .complex :=
  rubi415r26_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 4.1.7 #20: rewriting as the same integral. -/
private theorem rubi417r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_7.rubi417r20.conditions
      Rubi.Section4_1_7.rubi417r20.body Rubi.Section4_1_7.rubi417r20.result
      Rubi.Section4_1_7.rubi417r20.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_7.rubi417r20, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi417r20_holdsF_real : Rubi.Section4_1_7.rubi417r20.HoldsF .real :=
  rubi417r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi417r20_holdsF_complex : Rubi.Section4_1_7.rubi417r20.HoldsF .complex :=
  rubi417r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.7 #23: rewriting as the same integral. -/
private theorem rubi417r23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_7.rubi417r23.conditions
      Rubi.Section4_1_7.rubi417r23.body Rubi.Section4_1_7.rubi417r23.result
      Rubi.Section4_1_7.rubi417r23.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_7.rubi417r23, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi417r23_holdsF_real : Rubi.Section4_1_7.rubi417r23.HoldsF .real :=
  rubi417r23_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi417r23_holdsF_complex : Rubi.Section4_1_7.rubi417r23.HoldsF .complex :=
  rubi417r23_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.7 #26: rewriting as the same integral. -/
private theorem rubi417r26_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_7.rubi417r26.conditions
      Rubi.Section4_1_7.rubi417r26.body Rubi.Section4_1_7.rubi417r26.result
      Rubi.Section4_1_7.rubi417r26.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_7.rubi417r26, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi417r26_holdsF_real : Rubi.Section4_1_7.rubi417r26.HoldsF .real :=
  rubi417r26_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi417r26_holdsF_complex : Rubi.Section4_1_7.rubi417r26.HoldsF .complex :=
  rubi417r26_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.7 #28: rewriting as the same integral. -/
private theorem rubi417r28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_7.rubi417r28.conditions
      Rubi.Section4_1_7.rubi417r28.body Rubi.Section4_1_7.rubi417r28.result
      Rubi.Section4_1_7.rubi417r28.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_7.rubi417r28, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi417r28_holdsF_real : Rubi.Section4_1_7.rubi417r28.HoldsF .real :=
  rubi417r28_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi417r28_holdsF_complex : Rubi.Section4_1_7.rubi417r28.HoldsF .complex :=
  rubi417r28_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.10 #22: rewriting as the same integral. -/
private theorem rubi4110r22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_10.rubi4110r22.conditions
      Rubi.Section4_1_10.rubi4110r22.body Rubi.Section4_1_10.rubi4110r22.result
      Rubi.Section4_1_10.rubi4110r22.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_10.rubi4110r22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4110r22_holdsF_real : Rubi.Section4_1_10.rubi4110r22.HoldsF .real :=
  rubi4110r22_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4110r22_holdsF_complex : Rubi.Section4_1_10.rubi4110r22.HoldsF .complex :=
  rubi4110r22_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.10 #31: rewriting as the same integral. -/
private theorem rubi4110r31_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_10.rubi4110r31.conditions
      Rubi.Section4_1_10.rubi4110r31.body Rubi.Section4_1_10.rubi4110r31.result
      Rubi.Section4_1_10.rubi4110r31.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_10.rubi4110r31, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4110r31_holdsF_real : Rubi.Section4_1_10.rubi4110r31.HoldsF .real :=
  rubi4110r31_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4110r31_holdsF_complex : Rubi.Section4_1_10.rubi4110r31.HoldsF .complex :=
  rubi4110r31_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #2: rewriting as another integral. -/
private theorem rubi4111r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_11.rubi4111r2.conditions
      Rubi.Section4_1_11.rubi4111r2.body Rubi.Section4_1_11.rubi4111r2.result
      Rubi.Section4_1_11.rubi4111r2.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_11.rubi4111r2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi4111r2_holdsF_real : Rubi.Section4_1_11.rubi4111r2.HoldsF .real :=
  rubi4111r2_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi4111r2_holdsF_complex : Rubi.Section4_1_11.rubi4111r2.HoldsF .complex :=
  rubi4111r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #5: rewriting as another integral. -/
private theorem rubi4111r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_11.rubi4111r5.conditions
      Rubi.Section4_1_11.rubi4111r5.body Rubi.Section4_1_11.rubi4111r5.result
      Rubi.Section4_1_11.rubi4111r5.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_11.rubi4111r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi4111r5_holdsF_real : Rubi.Section4_1_11.rubi4111r5.HoldsF .real :=
  rubi4111r5_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi4111r5_holdsF_complex : Rubi.Section4_1_11.rubi4111r5.HoldsF .complex :=
  rubi4111r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #6: rewriting as another integral. -/
private theorem rubi4111r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_11.rubi4111r6.conditions
      Rubi.Section4_1_11.rubi4111r6.body Rubi.Section4_1_11.rubi4111r6.result
      Rubi.Section4_1_11.rubi4111r6.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_11.rubi4111r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi4111r6_holdsF_real : Rubi.Section4_1_11.rubi4111r6.HoldsF .real :=
  rubi4111r6_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi4111r6_holdsF_complex : Rubi.Section4_1_11.rubi4111r6.HoldsF .complex :=
  rubi4111r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #9: rewriting as the same integral. -/
private theorem rubi4111r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_11.rubi4111r9.conditions
      Rubi.Section4_1_11.rubi4111r9.body Rubi.Section4_1_11.rubi4111r9.result
      Rubi.Section4_1_11.rubi4111r9.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_11.rubi4111r9, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4111r9_holdsF_real : Rubi.Section4_1_11.rubi4111r9.HoldsF .real :=
  rubi4111r9_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4111r9_holdsF_complex : Rubi.Section4_1_11.rubi4111r9.HoldsF .complex :=
  rubi4111r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #10: rewriting as the same integral. -/
private theorem rubi4111r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_11.rubi4111r10.conditions
      Rubi.Section4_1_11.rubi4111r10.body Rubi.Section4_1_11.rubi4111r10.result
      Rubi.Section4_1_11.rubi4111r10.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_11.rubi4111r10, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4111r10_holdsF_real : Rubi.Section4_1_11.rubi4111r10.HoldsF .real :=
  rubi4111r10_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4111r10_holdsF_complex : Rubi.Section4_1_11.rubi4111r10.HoldsF .complex :=
  rubi4111r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #11: rewriting as another integral. -/
private theorem rubi4111r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_11.rubi4111r11.conditions
      Rubi.Section4_1_11.rubi4111r11.body Rubi.Section4_1_11.rubi4111r11.result
      Rubi.Section4_1_11.rubi4111r11.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_11.rubi4111r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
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

theorem rubi4111r11_holdsF_real : Rubi.Section4_1_11.rubi4111r11.HoldsF .real :=
  rubi4111r11_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi4111r11_holdsF_complex : Rubi.Section4_1_11.rubi4111r11.HoldsF .complex :=
  rubi4111r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #12: rewriting as another integral. -/
private theorem rubi4111r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_11.rubi4111r12.conditions
      Rubi.Section4_1_11.rubi4111r12.body Rubi.Section4_1_11.rubi4111r12.result
      Rubi.Section4_1_11.rubi4111r12.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_11.rubi4111r12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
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

theorem rubi4111r12_holdsF_real : Rubi.Section4_1_11.rubi4111r12.HoldsF .real :=
  rubi4111r12_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi4111r12_holdsF_complex : Rubi.Section4_1_11.rubi4111r12.HoldsF .complex :=
  rubi4111r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #17: rewriting as another integral. -/
private theorem rubi4111r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_11.rubi4111r17.conditions
      Rubi.Section4_1_11.rubi4111r17.body Rubi.Section4_1_11.rubi4111r17.result
      Rubi.Section4_1_11.rubi4111r17.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_11.rubi4111r17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi4111r17_holdsF_real : Rubi.Section4_1_11.rubi4111r17.HoldsF .real :=
  rubi4111r17_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi4111r17_holdsF_complex : Rubi.Section4_1_11.rubi4111r17.HoldsF .complex :=
  rubi4111r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #18: rewriting as another integral. -/
private theorem rubi4111r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_11.rubi4111r18.conditions
      Rubi.Section4_1_11.rubi4111r18.body Rubi.Section4_1_11.rubi4111r18.result
      Rubi.Section4_1_11.rubi4111r18.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_11.rubi4111r18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi4111r18_holdsF_real : Rubi.Section4_1_11.rubi4111r18.HoldsF .real :=
  rubi4111r18_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi4111r18_holdsF_complex : Rubi.Section4_1_11.rubi4111r18.HoldsF .complex :=
  rubi4111r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #21: rewriting as the same integral. -/
private theorem rubi4111r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_11.rubi4111r21.conditions
      Rubi.Section4_1_11.rubi4111r21.body Rubi.Section4_1_11.rubi4111r21.result
      Rubi.Section4_1_11.rubi4111r21.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_11.rubi4111r21, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4111r21_holdsF_real : Rubi.Section4_1_11.rubi4111r21.HoldsF .real :=
  rubi4111r21_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4111r21_holdsF_complex : Rubi.Section4_1_11.rubi4111r21.HoldsF .complex :=
  rubi4111r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #22: rewriting as the same integral. -/
private theorem rubi4111r22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_11.rubi4111r22.conditions
      Rubi.Section4_1_11.rubi4111r22.body Rubi.Section4_1_11.rubi4111r22.result
      Rubi.Section4_1_11.rubi4111r22.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_11.rubi4111r22, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4111r22_holdsF_real : Rubi.Section4_1_11.rubi4111r22.HoldsF .real :=
  rubi4111r22_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4111r22_holdsF_complex : Rubi.Section4_1_11.rubi4111r22.HoldsF .complex :=
  rubi4111r22_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #17: rewriting as the same integral. -/
private theorem rubi4112r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_12.rubi4112r17.conditions
      Rubi.Section4_1_12.rubi4112r17.body Rubi.Section4_1_12.rubi4112r17.result
      Rubi.Section4_1_12.rubi4112r17.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_12.rubi4112r17, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4112r17_holdsF_real : Rubi.Section4_1_12.rubi4112r17.HoldsF .real :=
  rubi4112r17_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4112r17_holdsF_complex : Rubi.Section4_1_12.rubi4112r17.HoldsF .complex :=
  rubi4112r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #18: rewriting as the same integral. -/
private theorem rubi4112r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_12.rubi4112r18.conditions
      Rubi.Section4_1_12.rubi4112r18.body Rubi.Section4_1_12.rubi4112r18.result
      Rubi.Section4_1_12.rubi4112r18.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_12.rubi4112r18, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4112r18_holdsF_real : Rubi.Section4_1_12.rubi4112r18.HoldsF .real :=
  rubi4112r18_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4112r18_holdsF_complex : Rubi.Section4_1_12.rubi4112r18.HoldsF .complex :=
  rubi4112r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #69: rewriting as the same integral. -/
private theorem rubi4112r69_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_12.rubi4112r69.conditions
      Rubi.Section4_1_12.rubi4112r69.body Rubi.Section4_1_12.rubi4112r69.result
      Rubi.Section4_1_12.rubi4112r69.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_12.rubi4112r69, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4112r69_holdsF_real : Rubi.Section4_1_12.rubi4112r69.HoldsF .real :=
  rubi4112r69_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4112r69_holdsF_complex : Rubi.Section4_1_12.rubi4112r69.HoldsF .complex :=
  rubi4112r69_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #70: rewriting as the same integral. -/
private theorem rubi4112r70_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_12.rubi4112r70.conditions
      Rubi.Section4_1_12.rubi4112r70.body Rubi.Section4_1_12.rubi4112r70.result
      Rubi.Section4_1_12.rubi4112r70.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_12.rubi4112r70, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4112r70_holdsF_real : Rubi.Section4_1_12.rubi4112r70.HoldsF .real :=
  rubi4112r70_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4112r70_holdsF_complex : Rubi.Section4_1_12.rubi4112r70.HoldsF .complex :=
  rubi4112r70_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #77: rewriting as the same integral. -/
private theorem rubi4112r77_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_12.rubi4112r77.conditions
      Rubi.Section4_1_12.rubi4112r77.body Rubi.Section4_1_12.rubi4112r77.result
      Rubi.Section4_1_12.rubi4112r77.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_12.rubi4112r77, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4112r77_holdsF_real : Rubi.Section4_1_12.rubi4112r77.HoldsF .real :=
  rubi4112r77_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4112r77_holdsF_complex : Rubi.Section4_1_12.rubi4112r77.HoldsF .complex :=
  rubi4112r77_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #78: rewriting as the same integral. -/
private theorem rubi4112r78_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_12.rubi4112r78.conditions
      Rubi.Section4_1_12.rubi4112r78.body Rubi.Section4_1_12.rubi4112r78.result
      Rubi.Section4_1_12.rubi4112r78.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_12.rubi4112r78, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4112r78_holdsF_real : Rubi.Section4_1_12.rubi4112r78.HoldsF .real :=
  rubi4112r78_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4112r78_holdsF_complex : Rubi.Section4_1_12.rubi4112r78.HoldsF .complex :=
  rubi4112r78_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.13 #25: rewriting as the same integral. -/
private theorem rubi4113r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_13.rubi4113r25.conditions
      Rubi.Section4_1_13.rubi4113r25.body Rubi.Section4_1_13.rubi4113r25.result
      Rubi.Section4_1_13.rubi4113r25.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_1_13.rubi4113r25, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4113r25_holdsF_real : Rubi.Section4_1_13.rubi4113r25.HoldsF .real :=
  rubi4113r25_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4113r25_holdsF_complex : Rubi.Section4_1_13.rubi4113r25.HoldsF .complex :=
  rubi4113r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.1.3 #2: rewriting as the same integral. -/
private theorem rubi4313r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_1_3.rubi4313r2.conditions
      Rubi.Section4_3_1_3.rubi4313r2.body Rubi.Section4_3_1_3.rubi4313r2.result
      Rubi.Section4_3_1_3.rubi4313r2.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_3_1_3.rubi4313r2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi4313r2_holdsF_real : Rubi.Section4_3_1_3.rubi4313r2.HoldsF .real :=
  rubi4313r2_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4313r2_holdsF_complex : Rubi.Section4_3_1_3.rubi4313r2.HoldsF .complex :=
  rubi4313r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 4.3.2.1 #16: splitting into two integrals. -/
private theorem rubi4321r16_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_2_1.rubi4321r16.conditions
      Rubi.Section4_3_2_1.rubi4321r16.body Rubi.Section4_3_2_1.rubi4321r16.result
      Rubi.Section4_3_2_1.rubi4321r16.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_3_2_1.rubi4321r16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -⟩ := hcs
  have hba0 := fc.tan_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.tan_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (m + 1) = P.pow (b * I.tan (e + f * t)) m *
    (b * I.tan (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (m + 1) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_b : b ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : c ^ 2 + d ^ 2 = w1 at *
  field_simp

theorem rubi4321r16_holdsF_real : Rubi.Section4_3_2_1.rubi4321r16.HoldsF .real :=
  rubi4321r16_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4321r16_holdsF_complex : Rubi.Section4_3_2_1.rubi4321r16.HoldsF .complex :=
  rubi4321r16_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.3.2.1 #52: splitting into two integrals. -/
private theorem rubi4321r52_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_2_1.rubi4321r52.conditions
      Rubi.Section4_3_2_1.rubi4321r52.body Rubi.Section4_3_2_1.rubi4321r52.result
      Rubi.Section4_3_2_1.rubi4321r52.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_3_2_1.rubi4321r52, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hn2, hn3, -⟩ := hcs
  have hba0 := fc.tan_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.tan_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  simp only [fc.tan_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) m = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * (sn1 * cs1⁻¹) = z2 at *
  generalize hz4 : c + d * (sn1 * cs1⁻¹) = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz4
  grind

theorem rubi4321r52_holdsF_real : Rubi.Section4_3_2_1.rubi4321r52.HoldsF .real :=
  rubi4321r52_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4321r52_holdsF_complex : Rubi.Section4_3_2_1.rubi4321r52.HoldsF .complex :=
  rubi4321r52_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.2.3 #1: rewriting as the same integral. -/
private theorem rubi4323r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_2_3.rubi4323r1.conditions
      Rubi.Section4_3_2_3.rubi4323r1.body Rubi.Section4_3_2_3.rubi4323r1.result
      Rubi.Section4_3_2_3.rubi4323r1.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_3_2_3.rubi4323r1, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4323r1_holdsF_real : Rubi.Section4_3_2_3.rubi4323r1.HoldsF .real :=
  rubi4323r1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4323r1_holdsF_complex : Rubi.Section4_3_2_3.rubi4323r1.HoldsF .complex :=
  rubi4323r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.7 #4: rewriting as the same integral. -/
private theorem rubi437r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_7.rubi437r4.conditions
      Rubi.Section4_3_7.rubi437r4.body Rubi.Section4_3_7.rubi437r4.result
      Rubi.Section4_3_7.rubi437r4.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_3_7.rubi437r4, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi437r4_holdsF_real : Rubi.Section4_3_7.rubi437r4.HoldsF .real :=
  rubi437r4_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi437r4_holdsF_complex : Rubi.Section4_3_7.rubi437r4.HoldsF .complex :=
  rubi437r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.7 #6: rewriting as the same integral. -/
private theorem rubi437r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_7.rubi437r6.conditions
      Rubi.Section4_3_7.rubi437r6.body Rubi.Section4_3_7.rubi437r6.result
      Rubi.Section4_3_7.rubi437r6.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_3_7.rubi437r6, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi437r6_holdsF_real : Rubi.Section4_3_7.rubi437r6.HoldsF .real :=
  rubi437r6_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi437r6_holdsF_complex : Rubi.Section4_3_7.rubi437r6.HoldsF .complex :=
  rubi437r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.7 #9: rewriting as the same integral. -/
private theorem rubi437r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_7.rubi437r9.conditions
      Rubi.Section4_3_7.rubi437r9.body Rubi.Section4_3_7.rubi437r9.result
      Rubi.Section4_3_7.rubi437r9.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_3_7.rubi437r9, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi437r9_holdsF_real : Rubi.Section4_3_7.rubi437r9.HoldsF .real :=
  rubi437r9_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi437r9_holdsF_complex : Rubi.Section4_3_7.rubi437r9.HoldsF .complex :=
  rubi437r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.7 #13: rewriting as the same integral. -/
private theorem rubi437r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_7.rubi437r13.conditions
      Rubi.Section4_3_7.rubi437r13.body Rubi.Section4_3_7.rubi437r13.result
      Rubi.Section4_3_7.rubi437r13.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_3_7.rubi437r13, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi437r13_holdsF_real : Rubi.Section4_3_7.rubi437r13.HoldsF .real :=
  rubi437r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi437r13_holdsF_complex : Rubi.Section4_3_7.rubi437r13.HoldsF .complex :=
  rubi437r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.10 #7: rewriting as the same integral. -/
private theorem rubi4310r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_10.rubi4310r7.conditions
      Rubi.Section4_3_10.rubi4310r7.body Rubi.Section4_3_10.rubi4310r7.result
      Rubi.Section4_3_10.rubi4310r7.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_3_10.rubi4310r7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4310r7_holdsF_real : Rubi.Section4_3_10.rubi4310r7.HoldsF .real :=
  rubi4310r7_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4310r7_holdsF_complex : Rubi.Section4_3_10.rubi4310r7.HoldsF .complex :=
  rubi4310r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.10 #24: rewriting as the same integral. -/
private theorem rubi4310r24_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_10.rubi4310r24.conditions
      Rubi.Section4_3_10.rubi4310r24.body Rubi.Section4_3_10.rubi4310r24.result
      Rubi.Section4_3_10.rubi4310r24.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_3_10.rubi4310r24, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4310r24_holdsF_real : Rubi.Section4_3_10.rubi4310r24.HoldsF .real :=
  rubi4310r24_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4310r24_holdsF_complex : Rubi.Section4_3_10.rubi4310r24.HoldsF .complex :=
  rubi4310r24_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.11 #3: rewriting as the same integral. -/
private theorem rubi4311r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_11.rubi4311r3.conditions
      Rubi.Section4_3_11.rubi4311r3.body Rubi.Section4_3_11.rubi4311r3.result
      Rubi.Section4_3_11.rubi4311r3.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_3_11.rubi4311r3, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4311r3_holdsF_real : Rubi.Section4_3_11.rubi4311r3.HoldsF .real :=
  rubi4311r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4311r3_holdsF_complex : Rubi.Section4_3_11.rubi4311r3.HoldsF .complex :=
  rubi4311r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.11 #13: rewriting as the same integral. -/
private theorem rubi4311r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_11.rubi4311r13.conditions
      Rubi.Section4_3_11.rubi4311r13.body Rubi.Section4_3_11.rubi4311r13.result
      Rubi.Section4_3_11.rubi4311r13.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_3_11.rubi4311r13, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4311r13_holdsF_real : Rubi.Section4_3_11.rubi4311r13.HoldsF .real :=
  rubi4311r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4311r13_holdsF_complex : Rubi.Section4_3_11.rubi4311r13.HoldsF .complex :=
  rubi4311r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.11 #14: rewriting as the same integral. -/
private theorem rubi4311r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_11.rubi4311r14.conditions
      Rubi.Section4_3_11.rubi4311r14.body Rubi.Section4_3_11.rubi4311r14.result
      Rubi.Section4_3_11.rubi4311r14.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_3_11.rubi4311r14, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4311r14_holdsF_real : Rubi.Section4_3_11.rubi4311r14.HoldsF .real :=
  rubi4311r14_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4311r14_holdsF_complex : Rubi.Section4_3_11.rubi4311r14.HoldsF .complex :=
  rubi4311r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.12 #1: rewriting as the same integral. -/
private theorem rubi4312r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_12.rubi4312r1.conditions
      Rubi.Section4_3_12.rubi4312r1.body Rubi.Section4_3_12.rubi4312r1.result
      Rubi.Section4_3_12.rubi4312r1.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_3_12.rubi4312r1, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4312r1_holdsF_real : Rubi.Section4_3_12.rubi4312r1.HoldsF .real :=
  rubi4312r1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4312r1_holdsF_complex : Rubi.Section4_3_12.rubi4312r1.HoldsF .complex :=
  rubi4312r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.12 #2: rewriting as the same integral. -/
private theorem rubi4312r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_12.rubi4312r2.conditions
      Rubi.Section4_3_12.rubi4312r2.body Rubi.Section4_3_12.rubi4312r2.result
      Rubi.Section4_3_12.rubi4312r2.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_3_12.rubi4312r2, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4312r2_holdsF_real : Rubi.Section4_3_12.rubi4312r2.HoldsF .real :=
  rubi4312r2_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4312r2_holdsF_complex : Rubi.Section4_3_12.rubi4312r2.HoldsF .complex :=
  rubi4312r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.12 #7: rewriting as the same integral. -/
private theorem rubi4312r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_12.rubi4312r7.conditions
      Rubi.Section4_3_12.rubi4312r7.body Rubi.Section4_3_12.rubi4312r7.result
      Rubi.Section4_3_12.rubi4312r7.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_3_12.rubi4312r7, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4312r7_holdsF_real : Rubi.Section4_3_12.rubi4312r7.HoldsF .real :=
  rubi4312r7_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4312r7_holdsF_complex : Rubi.Section4_3_12.rubi4312r7.HoldsF .complex :=
  rubi4312r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.1.1 #20: rewriting as the same integral. -/
private theorem rubi4511r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_1_1.rubi4511r20.conditions
      Rubi.Section4_5_1_1.rubi4511r20.body Rubi.Section4_5_1_1.rubi4511r20.result
      Rubi.Section4_5_1_1.rubi4511r20.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_1_1.rubi4511r20, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4511r20_holdsF_real : Rubi.Section4_5_1_1.rubi4511r20.HoldsF .real :=
  rubi4511r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4511r20_holdsF_complex : Rubi.Section4_5_1_1.rubi4511r20.HoldsF .complex :=
  rubi4511r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.1.2 #84: rewriting as the same integral. -/
private theorem rubi4512r84_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_1_2.rubi4512r84.conditions
      Rubi.Section4_5_1_2.rubi4512r84.body Rubi.Section4_5_1_2.rubi4512r84.result
      Rubi.Section4_5_1_2.rubi4512r84.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_5_1_2.rubi4512r84, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4512r84_holdsF_real : Rubi.Section4_5_1_2.rubi4512r84.HoldsF .real :=
  rubi4512r84_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4512r84_holdsF_complex : Rubi.Section4_5_1_2.rubi4512r84.HoldsF .complex :=
  rubi4512r84_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.1.3 #6: rewriting as the same integral. -/
private theorem rubi4513r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_1_3.rubi4513r6.conditions
      Rubi.Section4_5_1_3.rubi4513r6.body Rubi.Section4_5_1_3.rubi4513r6.result
      Rubi.Section4_5_1_3.rubi4513r6.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_5_1_3.rubi4513r6, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4513r6_holdsF_real : Rubi.Section4_5_1_3.rubi4513r6.HoldsF .real :=
  rubi4513r6_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4513r6_holdsF_complex : Rubi.Section4_5_1_3.rubi4513r6.HoldsF .complex :=
  rubi4513r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.1.4 #8: rewriting as the same integral. -/
private theorem rubi4514r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_1_4.rubi4514r8.conditions
      Rubi.Section4_5_1_4.rubi4514r8.body Rubi.Section4_5_1_4.rubi4514r8.result
      Rubi.Section4_5_1_4.rubi4514r8.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_1_4.rubi4514r8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4514r8_holdsF_real : Rubi.Section4_5_1_4.rubi4514r8.HoldsF .real :=
  rubi4514r8_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4514r8_holdsF_complex : Rubi.Section4_5_1_4.rubi4514r8.HoldsF .complex :=
  rubi4514r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 4.5.1.4 #15: splitting into two integrals. -/
private theorem rubi4514r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_1_4.rubi4514r15.conditions
      Rubi.Section4_5_1_4.rubi4514r15.body Rubi.Section4_5_1_4.rubi4514r15.result
      Rubi.Section4_5_1_4.rubi4514r15.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_1_4.rubi4514r15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.cot_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn Op1.cot (c + d * x)) (m + 2) :=
    hbb.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.fn Op1.cot (c + d * t)) (m + 2) = P.pow (e * I.fn Op1.cot (c + d * t)) m
    * (e * I.fn Op1.cot (c + d * t)) ^ 2 :=
    K.pow_shift hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 h2 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 2) = W1 at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) m = W2 at *
  have hsc2 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_e : e ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi4514r15_holdsF_real : Rubi.Section4_5_1_4.rubi4514r15.HoldsF .real :=
  rubi4514r15_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi4514r15_holdsF_complex : Rubi.Section4_5_1_4.rubi4514r15.HoldsF .complex :=
  rubi4514r15_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.1.4 #19: rewriting as the same integral. -/
private theorem rubi4514r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_1_4.rubi4514r19.conditions
      Rubi.Section4_5_1_4.rubi4514r19.body Rubi.Section4_5_1_4.rubi4514r19.result
      Rubi.Section4_5_1_4.rubi4514r19.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_1_4.rubi4514r19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4514r19_holdsF_real : Rubi.Section4_5_1_4.rubi4514r19.HoldsF .real :=
  rubi4514r19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4514r19_holdsF_complex : Rubi.Section4_5_1_4.rubi4514r19.HoldsF .complex :=
  rubi4514r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.1.4 #21: rewriting as the same integral. -/
private theorem rubi4514r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_1_4.rubi4514r21.conditions
      Rubi.Section4_5_1_4.rubi4514r21.body Rubi.Section4_5_1_4.rubi4514r21.result
      Rubi.Section4_5_1_4.rubi4514r21.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_5_1_4.rubi4514r21, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4514r21_holdsF_real : Rubi.Section4_5_1_4.rubi4514r21.HoldsF .real :=
  rubi4514r21_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4514r21_holdsF_complex : Rubi.Section4_5_1_4.rubi4514r21.HoldsF .complex :=
  rubi4514r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.2.1 #22: splitting into two integrals. -/
private theorem rubi4521r22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_2_1.rubi4521r22.conditions
      Rubi.Section4_5_2_1.rubi4521r22.body Rubi.Section4_5_2_1.rubi4521r22.result
      Rubi.Section4_5_2_1.rubi4521r22.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_2_1.rubi4521r22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  simp only [fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp

theorem rubi4521r22_holdsF_real : Rubi.Section4_5_2_1.rubi4521r22.HoldsF .real :=
  rubi4521r22_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4521r22_holdsF_complex : Rubi.Section4_5_2_1.rubi4521r22.HoldsF .complex :=
  rubi4521r22_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.2.1 #43: rewriting as the same integral. -/
private theorem rubi4521r43_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_2_1.rubi4521r43.conditions
      Rubi.Section4_5_2_1.rubi4521r43.body Rubi.Section4_5_2_1.rubi4521r43.result
      Rubi.Section4_5_2_1.rubi4521r43.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_5_2_1.rubi4521r43, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4521r43_holdsF_real : Rubi.Section4_5_2_1.rubi4521r43.HoldsF .real :=
  rubi4521r43_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4521r43_holdsF_complex : Rubi.Section4_5_2_1.rubi4521r43.HoldsF .complex :=
  rubi4521r43_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.2.2 #44: rewriting as the same integral. -/
private theorem rubi4522r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_2_2.rubi4522r44.conditions
      Rubi.Section4_5_2_2.rubi4522r44.body Rubi.Section4_5_2_2.rubi4522r44.result
      Rubi.Section4_5_2_2.rubi4522r44.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_5_2_2.rubi4522r44, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4522r44_holdsF_real : Rubi.Section4_5_2_2.rubi4522r44.HoldsF .real :=
  rubi4522r44_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4522r44_holdsF_complex : Rubi.Section4_5_2_2.rubi4522r44.HoldsF .complex :=
  rubi4522r44_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 4.5.3.1 #28: splitting into two integrals. -/
private theorem rubi4531r28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_3_1.rubi4531r28.conditions
      Rubi.Section4_5_3_1.rubi4531r28.body Rubi.Section4_5_3_1.rubi4531r28.result
      Rubi.Section4_5_3_1.rubi4531r28.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_3_1.rubi4531r28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨hn1, he1⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := fc.csc_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn Op1.csc (e + f * t)) m * (a + b * I.fn Op1.csc (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 h2 hp1
  simp only [fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : A * b + -(a * B) = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi4531r28_holdsF_real : Rubi.Section4_5_3_1.rubi4531r28.HoldsF .real :=
  rubi4531r28_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4531r28_holdsF_complex : Rubi.Section4_5_3_1.rubi4531r28.HoldsF .complex :=
  rubi4531r28_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.3.1 #44: rewriting as the same integral. -/
private theorem rubi4531r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_3_1.rubi4531r44.conditions
      Rubi.Section4_5_3_1.rubi4531r44.body Rubi.Section4_5_3_1.rubi4531r44.result
      Rubi.Section4_5_3_1.rubi4531r44.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_3_1.rubi4531r44, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi4531r44_holdsF_real : Rubi.Section4_5_3_1.rubi4531r44.HoldsF .real :=
  rubi4531r44_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4531r44_holdsF_complex : Rubi.Section4_5_3_1.rubi4531r44.HoldsF .complex :=
  rubi4531r44_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.4.1 #24: lowering `m` by 2. -/
private theorem rubi4541r24_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_4_1.rubi4541r24.conditions
      Rubi.Section4_5_4_1.rubi4541r24.body Rubi.Section4_5_4_1.rubi4541r24.result
      Rubi.Section4_5_4_1.rubi4541r24.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_4_1.rubi4541r24, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.cos (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (b * I.cos (e + f * t)) (m + (-2)) = P.pow (b * I.cos (e + f * t)) m /
    (b * I.cos (e + f * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.sec_eq] at *
  generalize P.pow (b * I.cos (e + f * t)) (m + (-2)) = W1 at *
  generalize P.pow (b * I.cos (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_b : b ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi4541r24_holdsF_real : Rubi.Section4_5_4_1.rubi4541r24.HoldsF .real :=
  rubi4541r24_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4541r24_holdsF_complex : Rubi.Section4_5_4_1.rubi4541r24.HoldsF .complex :=
  rubi4541r24_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.4.1 #25: lowering `m` by 2. -/
private theorem rubi4541r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_4_1.rubi4541r25.conditions
      Rubi.Section4_5_4_1.rubi4541r25.body Rubi.Section4_5_4_1.rubi4541r25.result
      Rubi.Section4_5_4_1.rubi4541r25.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_4_1.rubi4541r25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csc_ne _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (m + (-2)) = P.pow (b * I.sin (e + f * t)) m /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.csc_eq] at *
  generalize P.pow (b * I.sin (e + f * t)) (m + (-2)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_b : b ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi4541r25_holdsF_real : Rubi.Section4_5_4_1.rubi4541r25.HoldsF .real :=
  rubi4541r25_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4541r25_holdsF_complex : Rubi.Section4_5_4_1.rubi4541r25.HoldsF .complex :=
  rubi4541r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.4.1 #26: lowering `m` by 2. -/
private theorem rubi4541r26_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_4_1.rubi4541r26.conditions
      Rubi.Section4_5_4_1.rubi4541r26.body Rubi.Section4_5_4_1.rubi4541r26.result
      Rubi.Section4_5_4_1.rubi4541r26.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_4_1.rubi4541r26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.cos (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (b * I.cos (e + f * t)) (m + (-2)) = P.pow (b * I.cos (e + f * t)) m /
    (b * I.cos (e + f * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.sec_eq] at *
  generalize P.pow (b * I.cos (e + f * t)) (m + (-2)) = W1 at *
  generalize P.pow (b * I.cos (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_b : b ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi4541r26_holdsF_real : Rubi.Section4_5_4_1.rubi4541r26.HoldsF .real :=
  rubi4541r26_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4541r26_holdsF_complex : Rubi.Section4_5_4_1.rubi4541r26.HoldsF .complex :=
  rubi4541r26_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.4.1 #27: lowering `m` by 2. -/
private theorem rubi4541r27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_4_1.rubi4541r27.conditions
      Rubi.Section4_5_4_1.rubi4541r27.body Rubi.Section4_5_4_1.rubi4541r27.result
      Rubi.Section4_5_4_1.rubi4541r27.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_4_1.rubi4541r27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csc_ne _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (m + (-2)) = P.pow (b * I.sin (e + f * t)) m /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.csc_eq] at *
  generalize P.pow (b * I.sin (e + f * t)) (m + (-2)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_b : b ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi4541r27_holdsF_real : Rubi.Section4_5_4_1.rubi4541r27.HoldsF .real :=
  rubi4541r27_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4541r27_holdsF_complex : Rubi.Section4_5_4_1.rubi4541r27.HoldsF .complex :=
  rubi4541r27_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.4.2 #39: rewriting as the same integral. -/
private theorem rubi4542r39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_4_2.rubi4542r39.conditions
      Rubi.Section4_5_4_2.rubi4542r39.body Rubi.Section4_5_4_2.rubi4542r39.result
      Rubi.Section4_5_4_2.rubi4542r39.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_5_4_2.rubi4542r39, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4542r39_holdsF_real : Rubi.Section4_5_4_2.rubi4542r39.HoldsF .real :=
  rubi4542r39_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4542r39_holdsF_complex : Rubi.Section4_5_4_2.rubi4542r39.HoldsF .complex :=
  rubi4542r39_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.4.2 #40: rewriting as the same integral. -/
private theorem rubi4542r40_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_4_2.rubi4542r40.conditions
      Rubi.Section4_5_4_2.rubi4542r40.body Rubi.Section4_5_4_2.rubi4542r40.result
      Rubi.Section4_5_4_2.rubi4542r40.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_5_4_2.rubi4542r40, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4542r40_holdsF_real : Rubi.Section4_5_4_2.rubi4542r40.HoldsF .real :=
  rubi4542r40_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4542r40_holdsF_complex : Rubi.Section4_5_4_2.rubi4542r40.HoldsF .complex :=
  rubi4542r40_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.7 #7: rewriting as the same integral. -/
private theorem rubi457r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_7.rubi457r7.conditions
      Rubi.Section4_5_7.rubi457r7.body Rubi.Section4_5_7.rubi457r7.result
      Rubi.Section4_5_7.rubi457r7.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_5_7.rubi457r7, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi457r7_holdsF_real : Rubi.Section4_5_7.rubi457r7.HoldsF .real :=
  rubi457r7_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi457r7_holdsF_complex : Rubi.Section4_5_7.rubi457r7.HoldsF .complex :=
  rubi457r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.7 #8: rewriting as the same integral. -/
private theorem rubi457r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_7.rubi457r8.conditions
      Rubi.Section4_5_7.rubi457r8.body Rubi.Section4_5_7.rubi457r8.result
      Rubi.Section4_5_7.rubi457r8.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_5_7.rubi457r8, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi457r8_holdsF_real : Rubi.Section4_5_7.rubi457r8.HoldsF .real :=
  rubi457r8_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi457r8_holdsF_complex : Rubi.Section4_5_7.rubi457r8.HoldsF .complex :=
  rubi457r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.7 #13: rewriting as the same integral. -/
private theorem rubi457r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_7.rubi457r13.conditions
      Rubi.Section4_5_7.rubi457r13.body Rubi.Section4_5_7.rubi457r13.result
      Rubi.Section4_5_7.rubi457r13.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_5_7.rubi457r13, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi457r13_holdsF_real : Rubi.Section4_5_7.rubi457r13.HoldsF .real :=
  rubi457r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi457r13_holdsF_complex : Rubi.Section4_5_7.rubi457r13.HoldsF .complex :=
  rubi457r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.7 #16: rewriting as the same integral. -/
private theorem rubi457r16_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_7.rubi457r16.conditions
      Rubi.Section4_5_7.rubi457r16.body Rubi.Section4_5_7.rubi457r16.result
      Rubi.Section4_5_7.rubi457r16.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_5_7.rubi457r16, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi457r16_holdsF_real : Rubi.Section4_5_7.rubi457r16.HoldsF .real :=
  rubi457r16_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi457r16_holdsF_complex : Rubi.Section4_5_7.rubi457r16.HoldsF .complex :=
  rubi457r16_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.10 #11: rewriting as the same integral. -/
private theorem rubi4510r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_10.rubi4510r11.conditions
      Rubi.Section4_5_10.rubi4510r11.body Rubi.Section4_5_10.rubi4510r11.result
      Rubi.Section4_5_10.rubi4510r11.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_10.rubi4510r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4510r11_holdsF_real : Rubi.Section4_5_10.rubi4510r11.HoldsF .real :=
  rubi4510r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4510r11_holdsF_complex : Rubi.Section4_5_10.rubi4510r11.HoldsF .complex :=
  rubi4510r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.10 #14: rewriting as the same integral. -/
private theorem rubi4510r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_10.rubi4510r14.conditions
      Rubi.Section4_5_10.rubi4510r14.body Rubi.Section4_5_10.rubi4510r14.result
      Rubi.Section4_5_10.rubi4510r14.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_5_10.rubi4510r14, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4510r14_holdsF_real : Rubi.Section4_5_10.rubi4510r14.HoldsF .real :=
  rubi4510r14_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4510r14_holdsF_complex : Rubi.Section4_5_10.rubi4510r14.HoldsF .complex :=
  rubi4510r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.11 #4: rewriting as the same integral. -/
private theorem rubi4511r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_11.rubi4511r4.conditions
      Rubi.Section4_5_11.rubi4511r4.body Rubi.Section4_5_11.rubi4511r4.result
      Rubi.Section4_5_11.rubi4511r4.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_5_11.rubi4511r4, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4511r4_holdsF_real : Rubi.Section4_5_11.rubi4511r4.HoldsF .real :=
  rubi4511r4_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4511r4_holdsF_complex : Rubi.Section4_5_11.rubi4511r4.HoldsF .complex :=
  rubi4511r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.11 #11: rewriting as the same integral. -/
private theorem rubi4511r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_11.rubi4511r11.conditions
      Rubi.Section4_5_11.rubi4511r11.body Rubi.Section4_5_11.rubi4511r11.result
      Rubi.Section4_5_11.rubi4511r11.integrals := by
  intro env _ t hF
  simp [Rubi.Section4_5_11.rubi4511r11, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi4511r11_holdsF_real : Rubi.Section4_5_11.rubi4511r11.HoldsF .real :=
  rubi4511r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi4511r11_holdsF_complex : Rubi.Section4_5_11.rubi4511r11.HoldsF .complex :=
  rubi4511r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.7.7 #1: closed form. -/
private theorem rubi477r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" Rubi.Section4_7_7.rubi477r1.conditions
      Rubi.Section4_7_7.rubi477r1.body Rubi.Section4_7_7.rubi477r1.result := by
  intro env hcs t hF
  simp [Rubi.Section4_7_7.rubi477r1, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_add (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg)).congr_deriv ?_
  clear hba
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi477r1_holdsF_real : Rubi.Section4_7_7.rubi477r1.HoldsF .real :=
  rubi477r1_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rubi477r1_holdsF_complex : Rubi.Section4_7_7.rubi477r1.HoldsF .complex :=
  rubi477r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

omit [CharZero 𝕜] in
/-- 4.7.7 #2: closed form. -/
private theorem rubi477r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" Rubi.Section4_7_7.rubi477r2.conditions
      Rubi.Section4_7_7.rubi477r2.body Rubi.Section4_7_7.rubi477r2.result := by
  intro env hcs t hF
  simp [Rubi.Section4_7_7.rubi477r2, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_add ((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _)).congr_deriv ?_
  clear hba
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi477r2_holdsF_real : Rubi.Section4_7_7.rubi477r2.HoldsF .real :=
  rubi477r2_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rubi477r2_holdsF_complex : Rubi.Section4_7_7.rubi477r2.HoldsF .complex :=
  rubi477r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

/-- 4.7.7 #3: lowering `n` by 2. -/
private theorem rubi477r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_7_7.rubi477r3.conditions
      Rubi.Section4_7_7.rubi477r3.body Rubi.Section4_7_7.rubi477r3.result
      Rubi.Section4_7_7.rubi477r3.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_7_7.rubi477r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d + e * x)) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d + e * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (d + e * v)) hbb.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.sin (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (d + e * t)) (n + (-1)) = P.pow (I.sin (d + e * t)) n /
    (I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (I.sin (d + e * t)) (n + (-2)) = P.pow (I.sin (d + e * t)) n /
    (I.sin (d + e * t)) ^ 2 := by
    rw [K.pow_shift hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (I.sin (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (I.sin (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * n ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi477r3_holdsF_real : Rubi.Section4_7_7.rubi477r3.HoldsF .real :=
  rubi477r3_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real real_ord

theorem rubi477r3_holdsF_complex : Rubi.Section4_7_7.rubi477r3.HoldsF .complex :=
  rubi477r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 4.7.7 #4: lowering `m` by 2. -/
private theorem rubi477r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_7_7.rubi477r4.conditions
      Rubi.Section4_7_7.rubi477r4.body Rubi.Section4_7_7.rubi477r4.result
      Rubi.Section4_7_7.rubi477r4.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_7_7.rubi477r4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d + e * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d + e * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (d + e * v)) hbb.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.cos (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (d + e * t)) (m + (-1)) = P.pow (I.cos (d + e * t)) m /
    (I.cos (d + e * t)) ^ 1 := by
    rw [K.pow_shift hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (I.cos (d + e * t)) (m + (-2)) = P.pow (I.cos (d + e * t)) m /
    (I.cos (d + e * t)) ^ 2 := by
    rw [K.pow_shift hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.cos (d + e * t)) (m + (-1)) = W1 at *
  generalize P.pow (I.cos (d + e * t)) (m + (-2)) = W2 at *
  generalize P.pow (I.cos (d + e * t)) m = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * m ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi477r4_holdsF_real : Rubi.Section4_7_7.rubi477r4.HoldsF .real :=
  rubi477r4_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real real_ord

theorem rubi477r4_holdsF_complex : Rubi.Section4_7_7.rubi477r4.HoldsF .complex :=
  rubi477r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

end OSR.Rubi.Section4Stated
