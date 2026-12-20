module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Stated.Section1_2_1_3List
public import OSR.Rubi.Stated.Section1_2_1_4
public import OSR.Rubi.Stated.Section1_2_1_4List
public import OSR.Rubi.Stated.Section1_2_1_5
public import OSR.Rubi.Stated.Section1_2_1_7List
public import OSR.Rubi.Stated.Section1_2_2_1
public import OSR.Rubi.Stated.Section1_2_2_2
public import OSR.Rubi.Stated.Section1_2_2_3
public import OSR.Rubi.Stated.Section1_2_2_4
public import OSR.Rubi.Stated.Section1_2_2_7
public import OSR.Rubi.Stated.Section1_2_3_3
public import OSR.Rubi.Stated.Section1_2_3_4
public import OSR.Rubi.Stated.Section1_3_1

@[expose] public section

/-! # RUBI chapter 1: algebraic functions, sections 1.2 to 1.4, mechanically stated rules

Proofs under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. -/

namespace OSR.Rubi.Section1StatedQuadratic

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
/-- 1.2.1.3 #2: splitting into two integrals. -/
private theorem rubi1213r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r2.conditions
      Rubi.Section1_2_1_3List.rubi1213r2.body Rubi.Section1_2_1_3List.rubi1213r2.result
      Rubi.Section1_2_1_3List.rubi1213r2.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 2) p = W1 at *
  generalize P.pow t (m + 1) = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  field_simp

theorem rubi1213r2_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r2.HoldsF .real :=
  rubi1213r2_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r2_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r2.HoldsF .complex :=
  rubi1213r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #3: rewriting as the same integral. -/
private theorem rubi1213r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r3.conditions
      Rubi.Section1_2_1_3List.rubi1213r3.body Rubi.Section1_2_1_3List.rubi1213r3.result
      Rubi.Section1_2_1_3List.rubi1213r3.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1213r3_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r3.HoldsF .real :=
  rubi1213r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r3_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r3.HoldsF .complex :=
  rubi1213r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #4: rewriting as the same integral. -/
private theorem rubi1213r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r4.conditions
      Rubi.Section1_2_1_3List.rubi1213r4.body Rubi.Section1_2_1_3List.rubi1213r4.result
      Rubi.Section1_2_1_3List.rubi1213r4.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1213r4_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r4.HoldsF .real :=
  rubi1213r4_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r4_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r4.HoldsF .complex :=
  rubi1213r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #9: rewriting as the same integral. -/
private theorem rubi1213r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r9.conditions
      Rubi.Section1_2_1_3List.rubi1213r9.body Rubi.Section1_2_1_3List.rubi1213r9.result
      Rubi.Section1_2_1_3List.rubi1213r9.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1213r9_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r9.HoldsF .real :=
  rubi1213r9_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r9_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r9.HoldsF .complex :=
  rubi1213r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #10: rewriting as the same integral. -/
private theorem rubi1213r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r10.conditions
      Rubi.Section1_2_1_3List.rubi1213r10.body Rubi.Section1_2_1_3List.rubi1213r10.result
      Rubi.Section1_2_1_3List.rubi1213r10.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1213r10_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r10.HoldsF .real :=
  rubi1213r10_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r10_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r10.HoldsF .complex :=
  rubi1213r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #38: rewriting as the same integral. -/
private theorem rubi1213r38_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r38.conditions
      Rubi.Section1_2_1_3List.rubi1213r38.body Rubi.Section1_2_1_3List.rubi1213r38.result
      Rubi.Section1_2_1_3List.rubi1213r38.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r38, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1213r38_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r38.HoldsF .real :=
  rubi1213r38_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r38_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r38.HoldsF .complex :=
  rubi1213r38_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #39: rewriting as the same integral. -/
private theorem rubi1213r39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r39.conditions
      Rubi.Section1_2_1_3List.rubi1213r39.body Rubi.Section1_2_1_3List.rubi1213r39.result
      Rubi.Section1_2_1_3List.rubi1213r39.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r39, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1213r39_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r39.HoldsF .real :=
  rubi1213r39_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r39_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r39.HoldsF .complex :=
  rubi1213r39_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.1.3 #42: lowering `m` by 1 and raising `p` by 1. -/
private theorem rubi1213r42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r42.conditions
      Rubi.Section1_2_1_3List.rubi1213r42.body Rubi.Section1_2_1_3List.rubi1213r42.result
      Rubi.Section1_2_1_3List.rubi1213r42.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, he1, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + (-1)) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi1213r42_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r42.HoldsF .real :=
  rubi1213r42_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1213r42_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r42.HoldsF .complex :=
  rubi1213r42_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.3 #54: rewriting as another integral. -/
private theorem rubi1213r54_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r54.conditions
      Rubi.Section1_2_1_3List.rubi1213r54.body Rubi.Section1_2_1_3List.rubi1213r54.result
      Rubi.Section1_2_1_3List.rubi1213r54.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r54, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, hl1, hi2, ho1, -, -, -, -, -, -, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb h1
  generalize P.pow (a + b * t + c * t ^ 2) p = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp

theorem rubi1213r54_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r54.HoldsF .real :=
  rubi1213r54_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1213r54_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r54.HoldsF .complex :=
  rubi1213r54_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.3 #55: rewriting as another integral. -/
private theorem rubi1213r55_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r55.conditions
      Rubi.Section1_2_1_3List.rubi1213r55.body Rubi.Section1_2_1_3List.rubi1213r55.result
      Rubi.Section1_2_1_3List.rubi1213r55.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r55, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, hl1, hi2, ho1, -, -, -, -, -, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb h1
  generalize P.pow (a + c * t ^ 2) p = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp

theorem rubi1213r55_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r55.HoldsF .real :=
  rubi1213r55_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1213r55_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r55.HoldsF .complex :=
  rubi1213r55_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.3 #58: lowering `m` by 1 and raising `p` by 1. -/
private theorem rubi1213r58_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r58.conditions
      Rubi.Section1_2_1_3List.rubi1213r58.body Rubi.Section1_2_1_3List.rubi1213r58.result
      Rubi.Section1_2_1_3List.rubi1213r58.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r58, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, ho1, -, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + (-1)) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi1213r58_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r58.HoldsF .real :=
  rubi1213r58_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1213r58_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r58.HoldsF .complex :=
  rubi1213r58_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.3 #60: raising `p` by 1. -/
private theorem rubi1213r60_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r60.conditions
      Rubi.Section1_2_1_3List.rubi1213r60.body Rubi.Section1_2_1_3List.rubi1213r60.result
      Rubi.Section1_2_1_3List.rubi1213r60.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r60, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, -, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi1213r60_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r60.HoldsF .real :=
  rubi1213r60_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1213r60_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r60.HoldsF .complex :=
  rubi1213r60_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.3 #66: raising `m` by 1. -/
private theorem rubi1213r66_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r66.conditions
      Rubi.Section1_2_1_3List.rubi1213r66.body Rubi.Section1_2_1_3List.rubi1213r66.result
      Rubi.Section1_2_1_3List.rubi1213r66.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r66, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, -, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi1213r66_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r66.HoldsF .real :=
  rubi1213r66_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1213r66_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r66.HoldsF .complex :=
  rubi1213r66_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.3 #67: raising `m` by 1. -/
private theorem rubi1213r67_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r67.conditions
      Rubi.Section1_2_1_3List.rubi1213r67.body Rubi.Section1_2_1_3List.rubi1213r67.result
      Rubi.Section1_2_1_3List.rubi1213r67.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r67, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, -, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1213r67_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r67.HoldsF .real :=
  rubi1213r67_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1213r67_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r67.HoldsF .complex :=
  rubi1213r67_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.3 #72: raising `m` by 1. -/
private theorem rubi1213r72_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r72.conditions
      Rubi.Section1_2_1_3List.rubi1213r72.body Rubi.Section1_2_1_3List.rubi1213r72.result
      Rubi.Section1_2_1_3List.rubi1213r72.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r72, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, -, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi1213r72_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r72.HoldsF .real :=
  rubi1213r72_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1213r72_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r72.HoldsF .complex :=
  rubi1213r72_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.3 #73: raising `m` by 1. -/
private theorem rubi1213r73_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r73.conditions
      Rubi.Section1_2_1_3List.rubi1213r73.body Rubi.Section1_2_1_3List.rubi1213r73.result
      Rubi.Section1_2_1_3List.rubi1213r73.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r73, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, -, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1213r73_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r73.HoldsF .real :=
  rubi1213r73_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1213r73_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r73.HoldsF .complex :=
  rubi1213r73_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

/-- 1.2.1.3 #74: raising `m` by 1. -/
private theorem rubi1213r74_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r74.conditions
      Rubi.Section1_2_1_3List.rubi1213r74.body Rubi.Section1_2_1_3List.rubi1213r74.result
      Rubi.Section1_2_1_3List.rubi1213r74.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r74, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi1213r74_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r74.HoldsF .real :=
  rubi1213r74_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1213r74_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r74.HoldsF .complex :=
  rubi1213r74_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.2.1.3 #75: raising `m` by 1. -/
private theorem rubi1213r75_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3List.rubi1213r75.conditions
      Rubi.Section1_2_1_3List.rubi1213r75.body Rubi.Section1_2_1_3List.rubi1213r75.result
      Rubi.Section1_2_1_3List.rubi1213r75.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3List.rubi1213r75, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1213r75_holdsF_real : Rubi.Section1_2_1_3List.rubi1213r75.HoldsF .real :=
  rubi1213r75_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1213r75_holdsF_complex : Rubi.Section1_2_1_3List.rubi1213r75.HoldsF .complex :=
  rubi1213r75_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.5 #5: raising `p` by 1 and lowering `q` by 1. -/
private theorem rubi1215r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4.rubi1215r5.conditions
      Rubi.Section1_2_1_4.rubi1215r5.body Rubi.Section1_2_1_4.rubi1215r5.result
      Rubi.Section1_2_1_4.rubi1215r5.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4.rubi1215r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, ho1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + e * v + f * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t + f * t ^ 2) (q + (-1)) = P.pow (d + e * t + f * t ^ 2) q /
    (d + e * t + f * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t + f * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W3 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi1215r5_holdsF_real : Rubi.Section1_2_1_4.rubi1215r5.HoldsF .real :=
  rubi1215r5_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1215r5_holdsF_complex : Rubi.Section1_2_1_4.rubi1215r5.HoldsF .complex :=
  rubi1215r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.5 #6: raising `p` by 1 and lowering `q` by 1. -/
private theorem rubi1215r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4.rubi1215r6.conditions
      Rubi.Section1_2_1_4.rubi1215r6.body Rubi.Section1_2_1_4.rubi1215r6.result
      Rubi.Section1_2_1_4.rubi1215r6.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4.rubi1215r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, ho1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + f * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + f * t ^ 2) (q + (-1)) = P.pow (d + f * t ^ 2) q / (d + f * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + f * t ^ 2) (q + (-1)) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1215r6_holdsF_real : Rubi.Section1_2_1_4.rubi1215r6.HoldsF .real :=
  rubi1215r6_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1215r6_holdsF_complex : Rubi.Section1_2_1_4.rubi1215r6.HoldsF .complex :=
  rubi1215r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.5 #8: raising `p` by 1. -/
private theorem rubi1215r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4.rubi1215r8.conditions
      Rubi.Section1_2_1_4.rubi1215r8.body Rubi.Section1_2_1_4.rubi1215r8.result
      Rubi.Section1_2_1_4.rubi1215r8.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4.rubi1215r8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, hn3, -, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + e * v + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t + f * t ^ 2) (q + 1) = P.pow (d + e * t + f * t ^ 2) q *
    (d + e * t + f * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : (c * d + -(a * f)) ^ 2 + (a * e + -(b * d)) * (c * e + -(b * f)) = w3 at *
  generalize hw4 : p + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  grind

theorem rubi1215r8_holdsF_real : Rubi.Section1_2_1_4.rubi1215r8.HoldsF .real :=
  rubi1215r8_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1215r8_holdsF_complex : Rubi.Section1_2_1_4.rubi1215r8.HoldsF .complex :=
  rubi1215r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.5 #9: raising `p` by 1. -/
private theorem rubi1215r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4.rubi1215r9.conditions
      Rubi.Section1_2_1_4.rubi1215r9.body Rubi.Section1_2_1_4.rubi1215r9.result
      Rubi.Section1_2_1_4.rubi1215r9.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4.rubi1215r9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hn2, -, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + f * t ^ 2) (q + 1) = P.pow (d + f * t ^ 2) q * (d + f * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + f * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : b ^ 2 * d * f + (c * d + -(a * f)) ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi1215r9_holdsF_real : Rubi.Section1_2_1_4.rubi1215r9.HoldsF .real :=
  rubi1215r9_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1215r9_holdsF_complex : Rubi.Section1_2_1_4.rubi1215r9.HoldsF .complex :=
  rubi1215r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.4 #18: splitting into two integrals. -/
private theorem rubi1214r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4.rubi1214r18.conditions
      Rubi.Section1_2_1_4.rubi1214r18.body Rubi.Section1_2_1_4.rubi1214r18.result
      Rubi.Section1_2_1_4.rubi1214r18.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4.rubi1214r18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x + c * x ^ 2 = 0 ∨ P.powDefined (a + b * x + c * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + e * x + f * x ^ 2 = 0 ∨ P.powDefined (d + e * x + f * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba h1 h2
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hz3 : d + e * t + f * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : c ^ 2 * d ^ 2 + -(b * c * d * e) + a * c * e ^ 2 + b ^ 2 * d * f +
    -(2 * a * c * d * f) + -(a * b * e * f) + a ^ 2 * f ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz3
  grind

theorem rubi1214r18_holdsF_real : Rubi.Section1_2_1_4.rubi1214r18.HoldsF .real :=
  rubi1214r18_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r18_holdsF_complex : Rubi.Section1_2_1_4.rubi1214r18.HoldsF .complex :=
  rubi1214r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #19: splitting into two integrals. -/
private theorem rubi1214r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4.rubi1214r19.conditions
      Rubi.Section1_2_1_4.rubi1214r19.body Rubi.Section1_2_1_4.rubi1214r19.result
      Rubi.Section1_2_1_4.rubi1214r19.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4.rubi1214r19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, hn2⟩ := hcs
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x + c * x ^ 2 = 0 ∨ P.powDefined (a + b * x + c * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + f * x ^ 2 = 0 ∨ P.powDefined (d + f * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba h1 h2
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hz3 : d + f * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c ^ 2 * d ^ 2 + b ^ 2 * d * f + -(2 * a * c * d * f) + a ^ 2 * f ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem rubi1214r19_holdsF_real : Rubi.Section1_2_1_4.rubi1214r19.HoldsF .real :=
  rubi1214r19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r19_holdsF_complex : Rubi.Section1_2_1_4.rubi1214r19.HoldsF .complex :=
  rubi1214r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.5 #19: rewriting as the same integral. -/
private theorem rubi1215r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4.rubi1215r19.conditions
      Rubi.Section1_2_1_4.rubi1215r19.body Rubi.Section1_2_1_4.rubi1215r19.result
      Rubi.Section1_2_1_4.rubi1215r19.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4.rubi1215r19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1215r19_holdsF_real : Rubi.Section1_2_1_4.rubi1215r19.HoldsF .real :=
  rubi1215r19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1215r19_holdsF_complex : Rubi.Section1_2_1_4.rubi1215r19.HoldsF .complex :=
  rubi1215r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.5 #20: rewriting as the same integral. -/
private theorem rubi1215r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4.rubi1215r20.conditions
      Rubi.Section1_2_1_4.rubi1215r20.body Rubi.Section1_2_1_4.rubi1215r20.result
      Rubi.Section1_2_1_4.rubi1215r20.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4.rubi1215r20, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1215r20_holdsF_real : Rubi.Section1_2_1_4.rubi1215r20.HoldsF .real :=
  rubi1215r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1215r20_holdsF_complex : Rubi.Section1_2_1_4.rubi1215r20.HoldsF .complex :=
  rubi1215r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.1.4 #15: closed form. -/
private theorem rubi1214r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" Rubi.Section1_2_1_4List.rubi1214r15.conditions
      Rubi.Section1_2_1_4List.rubi1214r15.body Rubi.Section1_2_1_4List.rubi1214r15.result := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r15, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, he1, -, he2, he3, hn2⟩ := hcs
  have hv2 : p = -m := by linear_combination he2
  subst hv2
  clear he2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (-m + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => f + g * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).congr_deriv
    ?_
  have hp1 : P.pow (a + c * t ^ 2) (-m + 1) = P.pow (a + c * t ^ 2) (-m) * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (-m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + c * t ^ 2) (-m) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize P.pow (f + g * t) n = W5 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz3 : a + c * t ^ 2 = z3 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : m + -n + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

theorem rubi1214r15_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r15.HoldsF .real :=
  rubi1214r15_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r15_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r15.HoldsF .complex :=
  rubi1214r15_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #38: rewriting as the same integral. -/
private theorem rubi1214r38_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r38.conditions
      Rubi.Section1_2_1_4List.rubi1214r38.body Rubi.Section1_2_1_4List.rubi1214r38.result
      Rubi.Section1_2_1_4List.rubi1214r38.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r38, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1214r38_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r38.HoldsF .real :=
  rubi1214r38_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r38_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r38.HoldsF .complex :=
  rubi1214r38_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #40: rewriting as the same integral. -/
private theorem rubi1214r40_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r40.conditions
      Rubi.Section1_2_1_4List.rubi1214r40.body Rubi.Section1_2_1_4List.rubi1214r40.result
      Rubi.Section1_2_1_4List.rubi1214r40.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r40, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1214r40_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r40.HoldsF .real :=
  rubi1214r40_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r40_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r40.HoldsF .complex :=
  rubi1214r40_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #41: rewriting as another integral. -/
private theorem rubi1214r41_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r41.conditions
      Rubi.Section1_2_1_4List.rubi1214r41.body Rubi.Section1_2_1_4List.rubi1214r41.result
      Rubi.Section1_2_1_4List.rubi1214r41.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, he1, -, he2, hi1, ho1, hi2, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * t + c * t ^ 2) p = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow (f + g * t) n = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz3 : a + b * t + c * t ^ 2 = z3 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : b ^ 2 + -(4 * a * c) = w2 at *
  field_simp

theorem rubi1214r41_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r41.HoldsF .real :=
  rubi1214r41_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1214r41_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r41.HoldsF .complex :=
  rubi1214r41_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #42: rewriting as another integral. -/
private theorem rubi1214r42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r42.conditions
      Rubi.Section1_2_1_4List.rubi1214r42.body Rubi.Section1_2_1_4List.rubi1214r42.result
      Rubi.Section1_2_1_4List.rubi1214r42.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, he1, -, he2, hi1, ho1, hi2, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + c * t ^ 2) p = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow (f + g * t) n = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz3 : a + c * t ^ 2 = z3 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  field_simp

theorem rubi1214r42_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r42.HoldsF .real :=
  rubi1214r42_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1214r42_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r42.HoldsF .complex :=
  rubi1214r42_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #47: rewriting as the same integral. -/
private theorem rubi1214r47_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r47.conditions
      Rubi.Section1_2_1_4List.rubi1214r47.body Rubi.Section1_2_1_4List.rubi1214r47.result
      Rubi.Section1_2_1_4List.rubi1214r47.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r47, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1214r47_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r47.HoldsF .real :=
  rubi1214r47_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r47_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r47.HoldsF .complex :=
  rubi1214r47_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #48: rewriting as the same integral. -/
private theorem rubi1214r48_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r48.conditions
      Rubi.Section1_2_1_4List.rubi1214r48.body Rubi.Section1_2_1_4List.rubi1214r48.result
      Rubi.Section1_2_1_4List.rubi1214r48.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r48, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1214r48_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r48.HoldsF .real :=
  rubi1214r48_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r48_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r48.HoldsF .complex :=
  rubi1214r48_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #63: rewriting as the same integral. -/
private theorem rubi1214r63_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r63.conditions
      Rubi.Section1_2_1_4List.rubi1214r63.body Rubi.Section1_2_1_4List.rubi1214r63.result
      Rubi.Section1_2_1_4List.rubi1214r63.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r63, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1214r63_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r63.HoldsF .real :=
  rubi1214r63_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r63_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r63.HoldsF .complex :=
  rubi1214r63_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #64: rewriting as the same integral. -/
private theorem rubi1214r64_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r64.conditions
      Rubi.Section1_2_1_4List.rubi1214r64.body Rubi.Section1_2_1_4List.rubi1214r64.result
      Rubi.Section1_2_1_4List.rubi1214r64.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r64, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1214r64_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r64.HoldsF .real :=
  rubi1214r64_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r64_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r64.HoldsF .complex :=
  rubi1214r64_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #94: rewriting as the same integral. -/
private theorem rubi1214r94_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r94.conditions
      Rubi.Section1_2_1_4List.rubi1214r94.body Rubi.Section1_2_1_4List.rubi1214r94.result
      Rubi.Section1_2_1_4List.rubi1214r94.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r94, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1214r94_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r94.HoldsF .real :=
  rubi1214r94_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r94_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r94.HoldsF .complex :=
  rubi1214r94_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #95: rewriting as the same integral. -/
private theorem rubi1214r95_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r95.conditions
      Rubi.Section1_2_1_4List.rubi1214r95.body Rubi.Section1_2_1_4List.rubi1214r95.result
      Rubi.Section1_2_1_4List.rubi1214r95.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r95, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1214r95_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r95.HoldsF .real :=
  rubi1214r95_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r95_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r95.HoldsF .complex :=
  rubi1214r95_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #100: splitting into two integrals. -/
private theorem rubi1214r100_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r100.conditions
      Rubi.Section1_2_1_4List.rubi1214r100.body Rubi.Section1_2_1_4List.rubi1214r100.result
      Rubi.Section1_2_1_4List.rubi1214r100.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r100, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, hl1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f + g * t) (n + (-1)) = P.pow (f + g * t) n / (f + g * t) ^ 1 := by
    rw [K.pow_shift hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (f + g * t) (n + (-1)) = W3 at *
  generalize P.pow (f + g * t) n = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : b ^ 2 + -(4 * a * c) = w2 at *
  generalize hw3 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2 hz3
  grind

theorem rubi1214r100_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r100.HoldsF .real :=
  rubi1214r100_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1214r100_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r100.HoldsF .complex :=
  rubi1214r100_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.4 #101: splitting into two integrals. -/
private theorem rubi1214r101_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r101.conditions
      Rubi.Section1_2_1_4List.rubi1214r101.body Rubi.Section1_2_1_4List.rubi1214r101.result
      Rubi.Section1_2_1_4List.rubi1214r101.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r101, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, -, -, hl1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f + g * t) (n + (-1)) = P.pow (f + g * t) n / (f + g * t) ^ 1 := by
    rw [K.pow_shift hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (f + g * t) (n + (-1)) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (f + g * t) n = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : c * d ^ 2 + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

theorem rubi1214r101_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r101.HoldsF .real :=
  rubi1214r101_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1214r101_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r101.HoldsF .complex :=
  rubi1214r101_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.4 #105: rewriting as the same integral. -/
private theorem rubi1214r105_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r105.conditions
      Rubi.Section1_2_1_4List.rubi1214r105.body Rubi.Section1_2_1_4List.rubi1214r105.result
      Rubi.Section1_2_1_4List.rubi1214r105.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r105, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1214r105_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r105.HoldsF .real :=
  rubi1214r105_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r105_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r105.HoldsF .complex :=
  rubi1214r105_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #106: rewriting as the same integral. -/
private theorem rubi1214r106_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r106.conditions
      Rubi.Section1_2_1_4List.rubi1214r106.body Rubi.Section1_2_1_4List.rubi1214r106.result
      Rubi.Section1_2_1_4List.rubi1214r106.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r106, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1214r106_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r106.HoldsF .real :=
  rubi1214r106_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r106_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r106.HoldsF .complex :=
  rubi1214r106_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #108: rewriting as the same integral. -/
private theorem rubi1214r108_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r108.conditions
      Rubi.Section1_2_1_4List.rubi1214r108.body Rubi.Section1_2_1_4List.rubi1214r108.result
      Rubi.Section1_2_1_4List.rubi1214r108.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r108, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1214r108_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r108.HoldsF .real :=
  rubi1214r108_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r108_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r108.HoldsF .complex :=
  rubi1214r108_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #109: rewriting as the same integral. -/
private theorem rubi1214r109_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_4List.rubi1214r109.conditions
      Rubi.Section1_2_1_4List.rubi1214r109.body Rubi.Section1_2_1_4List.rubi1214r109.result
      Rubi.Section1_2_1_4List.rubi1214r109.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r109, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1214r109_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r109.HoldsF .real :=
  rubi1214r109_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1214r109_holdsF_complex : Rubi.Section1_2_1_4List.rubi1214r109.HoldsF .complex :=
  rubi1214r109_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.6 #14: rewriting as the same integral. -/
private theorem rubi1216r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_5.rubi1216r14.conditions
      Rubi.Section1_2_1_5.rubi1216r14.body Rubi.Section1_2_1_5.rubi1216r14.result
      Rubi.Section1_2_1_5.rubi1216r14.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_5.rubi1216r14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1216r14_holdsF_real : Rubi.Section1_2_1_5.rubi1216r14.HoldsF .real :=
  rubi1216r14_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r14_holdsF_complex : Rubi.Section1_2_1_5.rubi1216r14.HoldsF .complex :=
  rubi1216r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.6 #15: rewriting as the same integral. -/
private theorem rubi1216r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_5.rubi1216r15.conditions
      Rubi.Section1_2_1_5.rubi1216r15.body Rubi.Section1_2_1_5.rubi1216r15.result
      Rubi.Section1_2_1_5.rubi1216r15.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_5.rubi1216r15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1216r15_holdsF_real : Rubi.Section1_2_1_5.rubi1216r15.HoldsF .real :=
  rubi1216r15_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r15_holdsF_complex : Rubi.Section1_2_1_5.rubi1216r15.HoldsF .complex :=
  rubi1216r15_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.6 #16: raising `p` by 1 and lowering `q` by 1. -/
private theorem rubi1216r16_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_5.rubi1216r16.conditions
      Rubi.Section1_2_1_5.rubi1216r16.body Rubi.Section1_2_1_5.rubi1216r16.result
      Rubi.Section1_2_1_5.rubi1216r16.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_5.rubi1216r16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + e * v + f * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t + f * t ^ 2) (q + (-1)) = P.pow (d + e * t + f * t ^ 2) q /
    (d + e * t + f * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t + f * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W3 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi1216r16_holdsF_real : Rubi.Section1_2_1_5.rubi1216r16.HoldsF .real :=
  rubi1216r16_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1216r16_holdsF_complex : Rubi.Section1_2_1_5.rubi1216r16.HoldsF .complex :=
  rubi1216r16_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.6 #18: raising `p` by 1 and lowering `q` by 1. -/
private theorem rubi1216r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_5.rubi1216r18.conditions
      Rubi.Section1_2_1_5.rubi1216r18.body Rubi.Section1_2_1_5.rubi1216r18.result
      Rubi.Section1_2_1_5.rubi1216r18.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_5.rubi1216r18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env
    "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + f * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + f * t ^ 2) (q + (-1)) = P.pow (d + f * t ^ 2) q / (d + f * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + f * t ^ 2) (q + (-1)) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1216r18_holdsF_real : Rubi.Section1_2_1_5.rubi1216r18.HoldsF .real :=
  rubi1216r18_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1216r18_holdsF_complex : Rubi.Section1_2_1_5.rubi1216r18.HoldsF .complex :=
  rubi1216r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.6 #19: raising `p` by 1. -/
private theorem rubi1216r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_5.rubi1216r19.conditions
      Rubi.Section1_2_1_5.rubi1216r19.body Rubi.Section1_2_1_5.rubi1216r19.result
      Rubi.Section1_2_1_5.rubi1216r19.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_5.rubi1216r19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, hn3, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + e * v + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t + f * t ^ 2) (q + 1) = P.pow (d + e * t + f * t ^ 2) q *
    (d + e * t + f * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : (c * d + -(a * f)) ^ 2 + (a * e + -(b * d)) * (c * e + -(b * f)) = w3 at *
  generalize hw4 : p + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  grind

theorem rubi1216r19_holdsF_real : Rubi.Section1_2_1_5.rubi1216r19.HoldsF .real :=
  rubi1216r19_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1216r19_holdsF_complex : Rubi.Section1_2_1_5.rubi1216r19.HoldsF .complex :=
  rubi1216r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.6 #21: raising `p` by 1. -/
private theorem rubi1216r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_5.rubi1216r21.conditions
      Rubi.Section1_2_1_5.rubi1216r21.body Rubi.Section1_2_1_5.rubi1216r21.result
      Rubi.Section1_2_1_5.rubi1216r21.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_5.rubi1216r21, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env
    "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hn2, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + f * t ^ 2) (q + 1) = P.pow (d + f * t ^ 2) q * (d + f * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + f * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : b ^ 2 * d * f + (c * d + -(a * f)) ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi1216r21_holdsF_real : Rubi.Section1_2_1_5.rubi1216r21.HoldsF .real :=
  rubi1216r21_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1216r21_holdsF_complex : Rubi.Section1_2_1_5.rubi1216r21.HoldsF .complex :=
  rubi1216r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.5 #41: splitting into two integrals. -/
private theorem rubi1215r41_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_5.rubi1215r41.conditions
      Rubi.Section1_2_1_5.rubi1215r41.body Rubi.Section1_2_1_5.rubi1215r41.result
      Rubi.Section1_2_1_5.rubi1215r41.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_5.rubi1215r41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x + c * x ^ 2 = 0 ∨ P.powDefined (a + b * x + c * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + e * x + f * x ^ 2 = 0 ∨ P.powDefined (d + e * x + f * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba h1 h2
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hz3 : d + e * t + f * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : c ^ 2 * d ^ 2 + -(b * c * d * e) + a * c * e ^ 2 + b ^ 2 * d * f +
    -(2 * a * c * d * f) + -(a * b * e * f) + a ^ 2 * f ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz3
  grind

theorem rubi1215r41_holdsF_real : Rubi.Section1_2_1_5.rubi1215r41.HoldsF .real :=
  rubi1215r41_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1215r41_holdsF_complex : Rubi.Section1_2_1_5.rubi1215r41.HoldsF .complex :=
  rubi1215r41_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.5 #42: splitting into two integrals. -/
private theorem rubi1215r42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_5.rubi1215r42.conditions
      Rubi.Section1_2_1_5.rubi1215r42.body Rubi.Section1_2_1_5.rubi1215r42.result
      Rubi.Section1_2_1_5.rubi1215r42.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_5.rubi1215r42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env
    "h" = h at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, hn2⟩ := hcs
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x + c * x ^ 2 = 0 ∨ P.powDefined (a + b * x + c * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + f * x ^ 2 = 0 ∨ P.powDefined (d + f * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba h1 h2
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hz3 : d + f * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c ^ 2 * d ^ 2 + b ^ 2 * d * f + -(2 * a * c * d * f) + a ^ 2 * f ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem rubi1215r42_holdsF_real : Rubi.Section1_2_1_5.rubi1215r42.HoldsF .real :=
  rubi1215r42_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1215r42_holdsF_complex : Rubi.Section1_2_1_5.rubi1215r42.HoldsF .complex :=
  rubi1215r42_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.6 #33: rewriting as the same integral. -/
private theorem rubi1216r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_5.rubi1216r33.conditions
      Rubi.Section1_2_1_5.rubi1216r33.body Rubi.Section1_2_1_5.rubi1216r33.result
      Rubi.Section1_2_1_5.rubi1216r33.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_2_1_5.rubi1216r33, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1216r33_holdsF_real : Rubi.Section1_2_1_5.rubi1216r33.HoldsF .real :=
  rubi1216r33_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r33_holdsF_complex : Rubi.Section1_2_1_5.rubi1216r33.HoldsF .complex :=
  rubi1216r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.6 #34: rewriting as the same integral. -/
private theorem rubi1216r34_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_5.rubi1216r34.conditions
      Rubi.Section1_2_1_5.rubi1216r34.body Rubi.Section1_2_1_5.rubi1216r34.result
      Rubi.Section1_2_1_5.rubi1216r34.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_2_1_5.rubi1216r34, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1216r34_holdsF_real : Rubi.Section1_2_1_5.rubi1216r34.HoldsF .real :=
  rubi1216r34_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r34_holdsF_complex : Rubi.Section1_2_1_5.rubi1216r34.HoldsF .complex :=
  rubi1216r34_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.7 #15: raising `p` by 1. -/
private theorem rubi1217r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_7List.rubi1217r15.conditions
      Rubi.Section1_2_1_7List.rubi1217r15.body Rubi.Section1_2_1_7List.rubi1217r15.result
      Rubi.Section1_2_1_7List.rubi1217r15.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_7List.rubi1217r15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, hn3, -, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + e * v + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t + f * t ^ 2) (q + 1) = P.pow (d + e * t + f * t ^ 2) q *
    (d + e * t + f * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : (c * d + -(a * f)) ^ 2 + (a * e + -(b * d)) * (c * e + -(b * f)) = w3 at *
  generalize hw4 : p + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  grind

theorem rubi1217r15_holdsF_real : Rubi.Section1_2_1_7List.rubi1217r15.HoldsF .real :=
  rubi1217r15_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1217r15_holdsF_complex : Rubi.Section1_2_1_7List.rubi1217r15.HoldsF .complex :=
  rubi1217r15_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.7 #16: raising `p` by 1. -/
private theorem rubi1217r16_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_7List.rubi1217r16.conditions
      Rubi.Section1_2_1_7List.rubi1217r16.body Rubi.Section1_2_1_7List.rubi1217r16.result
      Rubi.Section1_2_1_7List.rubi1217r16.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_7List.rubi1217r16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, hn3, -, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + e * v + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t + f * t ^ 2) (q + 1) = P.pow (d + e * t + f * t ^ 2) q *
    (d + e * t + f * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : (c * d + -(a * f)) ^ 2 + (a * e + -(b * d)) * (c * e + -(b * f)) = w3 at *
  generalize hw4 : p + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  grind

theorem rubi1217r16_holdsF_real : Rubi.Section1_2_1_7List.rubi1217r16.HoldsF .real :=
  rubi1217r16_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1217r16_holdsF_complex : Rubi.Section1_2_1_7List.rubi1217r16.HoldsF .complex :=
  rubi1217r16_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.7 #19: raising `p` by 1. -/
private theorem rubi1217r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_7List.rubi1217r19.conditions
      Rubi.Section1_2_1_7List.rubi1217r19.body Rubi.Section1_2_1_7List.rubi1217r19.result
      Rubi.Section1_2_1_7List.rubi1217r19.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_7List.rubi1217r19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "f" = f, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hn2, -, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + f * t ^ 2) (q + 1) = P.pow (d + f * t ^ 2) q * (d + f * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + f * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : b ^ 2 * d * f + (c * d + -(a * f)) ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi1217r19_holdsF_real : Rubi.Section1_2_1_7List.rubi1217r19.HoldsF .real :=
  rubi1217r19_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1217r19_holdsF_complex : Rubi.Section1_2_1_7List.rubi1217r19.HoldsF .complex :=
  rubi1217r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.7 #20: raising `p` by 1. -/
private theorem rubi1217r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_7List.rubi1217r20.conditions
      Rubi.Section1_2_1_7List.rubi1217r20.body Rubi.Section1_2_1_7List.rubi1217r20.result
      Rubi.Section1_2_1_7List.rubi1217r20.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_7List.rubi1217r20, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "f" = f, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hn2, -, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + f * t ^ 2) (q + 1) = P.pow (d + f * t ^ 2) q * (d + f * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + f * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : b ^ 2 * d * f + (c * d + -(a * f)) ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi1217r20_holdsF_real : Rubi.Section1_2_1_7List.rubi1217r20.HoldsF .real :=
  rubi1217r20_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1217r20_holdsF_complex : Rubi.Section1_2_1_7List.rubi1217r20.HoldsF .complex :=
  rubi1217r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.2.1 #28: rewriting as the same integral. -/
private theorem r1221c28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_1.r1221c28.conditions
      Rubi.Section1_2_2_1.r1221c28.body Rubi.Section1_2_2_1.r1221c28.result
      Rubi.Section1_2_2_1.r1221c28.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_1.r1221c28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem r1221c28_holdsF_real : Rubi.Section1_2_2_1.r1221c28.HoldsF .real :=
  r1221c28_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1221c28_holdsF_complex : Rubi.Section1_2_2_1.r1221c28.HoldsF .complex :=
  r1221c28_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.1 #3: rewriting as the same integral. -/
private theorem rubi1221r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_1.rubi1221r3.conditions
      Rubi.Section1_2_2_1.rubi1221r3.body Rubi.Section1_2_2_1.rubi1221r3.result
      Rubi.Section1_2_2_1.rubi1221r3.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_1.rubi1221r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1221r3_holdsF_real : Rubi.Section1_2_2_1.rubi1221r3.HoldsF .real :=
  rubi1221r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1221r3_holdsF_complex : Rubi.Section1_2_2_1.rubi1221r3.HoldsF .complex :=
  rubi1221r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.2.2 #7: raising `m` by 4 and lowering `p` by 1. -/
private theorem r1222c7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_2.r1222c7.conditions
      Rubi.Section1_2_2_2.r1222c7.body Rubi.Section1_2_2_2.r1222c7.result
      Rubi.Section1_2_2_2.r1222c7.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.r1222c7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq (4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 2 * p + 1 = 0 := by grind
  have hg3 : ¬(d) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (b * t ^ 2 + c * t ^ 4) p /
    (b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * t) (m + 4) = P.pow (d * t) m * (d * t) ^ 4 :=
    K.pow_shift hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) (m + 4) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem r1222c7_holdsF_real : Rubi.Section1_2_2_2.r1222c7.HoldsF .real :=
  r1222c7_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem r1222c7_holdsF_complex : Rubi.Section1_2_2_2.r1222c7.HoldsF .complex :=
  r1222c7_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.2.2.2 #8: raising `m` by 2 and lowering `p` by 1. -/
private theorem r1222c8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_2.r1222c8.conditions
      Rubi.Section1_2_2_2.r1222c8.body Rubi.Section1_2_2_2.r1222c8.result
      Rubi.Section1_2_2_2.r1222c8.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.r1222c8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (b * t ^ 2 + c * t ^ 4) p /
    (b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem r1222c8_holdsF_real : Rubi.Section1_2_2_2.r1222c8.HoldsF .real :=
  r1222c8_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem r1222c8_holdsF_complex : Rubi.Section1_2_2_2.r1222c8.HoldsF .complex :=
  r1222c8_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.2 #15: rewriting as the same integral. -/
private theorem r1222c15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_2.r1222c15.conditions
      Rubi.Section1_2_2_2.r1222c15.body Rubi.Section1_2_2_2.r1222c15.result
      Rubi.Section1_2_2_2.r1222c15.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.r1222c15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem r1222c15_holdsF_real : Rubi.Section1_2_2_2.r1222c15.HoldsF .real :=
  r1222c15_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1222c15_holdsF_complex : Rubi.Section1_2_2_2.r1222c15.HoldsF .complex :=
  r1222c15_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.2.2 #19: raising `m` by 2 and lowering `p` by 1. -/
private theorem r1222c19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_2.r1222c19.conditions
      Rubi.Section1_2_2_2.r1222c19.body Rubi.Section1_2_2_2.r1222c19.result
      Rubi.Section1_2_2_2.r1222c19.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.r1222c19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1, hl1, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem r1222c19_holdsF_real : Rubi.Section1_2_2_2.r1222c19.HoldsF .real :=
  r1222c19_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem r1222c19_holdsF_complex : Rubi.Section1_2_2_2.r1222c19.HoldsF .complex :=
  r1222c19_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

/-- 1.2.2.2 #21: lowering `m` by 2 and raising `p` by 1. -/
private theorem r1222c21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_2.r1222c21.conditions
      Rubi.Section1_2_2_2.r1222c21.body Rubi.Section1_2_2_2.r1222c21.result
      Rubi.Section1_2_2_2.r1222c21.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.r1222c21, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hl2, -, hi1, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem r1222c21_holdsF_real : Rubi.Section1_2_2_2.r1222c21.HoldsF .real :=
  r1222c21_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem r1222c21_holdsF_complex : Rubi.Section1_2_2_2.r1222c21.HoldsF .complex :=
  r1222c21_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

/-- 1.2.2.2 #22: lowering `m` by 4 and raising `p` by 1. -/
private theorem r1222c22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_2.r1222c22.conditions
      Rubi.Section1_2_2_2.r1222c22.body Rubi.Section1_2_2_2.r1222c22.result
      Rubi.Section1_2_2_2.r1222c22.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.r1222c22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, ho1, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq (-3) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_shift hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-4)) = P.pow (d * t) m / (d * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-4)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem r1222c22_holdsF_real : Rubi.Section1_2_2_2.r1222c22.HoldsF .real :=
  r1222c22_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem r1222c22_holdsF_complex : Rubi.Section1_2_2_2.r1222c22.HoldsF .complex :=
  r1222c22_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.2.2 #2: rewriting as the same integral. -/
private theorem rubi1222r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_2.rubi1222r2.conditions
      Rubi.Section1_2_2_2.rubi1222r2.body Rubi.Section1_2_2_2.rubi1222r2.result
      Rubi.Section1_2_2_2.rubi1222r2.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.rubi1222r2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1222r2_holdsF_real : Rubi.Section1_2_2_2.rubi1222r2.HoldsF .real :=
  rubi1222r2_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1222r2_holdsF_complex : Rubi.Section1_2_2_2.rubi1222r2.HoldsF .complex :=
  rubi1222r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.2.2 #10: raising `m` by 2 and lowering `p` by 1. -/
private theorem rubi1222r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_2.rubi1222r10.conditions
      Rubi.Section1_2_2_2.rubi1222r10.body Rubi.Section1_2_2_2.rubi1222r10.result
      Rubi.Section1_2_2_2.rubi1222r10.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.rubi1222r10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1, hl1, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi1222r10_holdsF_real : Rubi.Section1_2_2_2.rubi1222r10.HoldsF .real :=
  rubi1222r10_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1222r10_holdsF_complex : Rubi.Section1_2_2_2.rubi1222r10.HoldsF .complex :=
  rubi1222r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

/-- 1.2.2.2 #11: lowering `p` by 1. -/
private theorem rubi1222r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_2.rubi1222r11.conditions
      Rubi.Section1_2_2_2.rubi1222r11.body Rubi.Section1_2_2_2.rubi1222r11.result
      Rubi.Section1_2_2_2.rubi1222r11.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.rubi1222r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1, hn2, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 4 * p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi1222r11_holdsF_real : Rubi.Section1_2_2_2.rubi1222r11.HoldsF .real :=
  rubi1222r11_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1222r11_holdsF_complex : Rubi.Section1_2_2_2.rubi1222r11.HoldsF .complex :=
  rubi1222r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.2.2.2 #12: lowering `m` by 2 and raising `p` by 1. -/
private theorem rubi1222r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_2.rubi1222r12.conditions
      Rubi.Section1_2_2_2.rubi1222r12.body Rubi.Section1_2_2_2.rubi1222r12.result
      Rubi.Section1_2_2_2.rubi1222r12.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.rubi1222r12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hl2, -, hi1, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi1222r12_holdsF_real : Rubi.Section1_2_2_2.rubi1222r12.HoldsF .real :=
  rubi1222r12_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1222r12_holdsF_complex : Rubi.Section1_2_2_2.rubi1222r12.HoldsF .complex :=
  rubi1222r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

/-- 1.2.2.2 #13: lowering `m` by 4 and raising `p` by 1. -/
private theorem rubi1222r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_2.rubi1222r13.conditions
      Rubi.Section1_2_2_2.rubi1222r13.body Rubi.Section1_2_2_2.rubi1222r13.result
      Rubi.Section1_2_2_2.rubi1222r13.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_2.rubi1222r13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, ho1, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq (-3) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_shift hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-4)) = P.pow (d * t) m / (d * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-4)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi1222r13_holdsF_real : Rubi.Section1_2_2_2.rubi1222r13.HoldsF .real :=
  rubi1222r13_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1222r13_holdsF_complex : Rubi.Section1_2_2_2.rubi1222r13.HoldsF .complex :=
  rubi1222r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.2.3 #11: rewriting as the same integral. -/
private theorem rubi1223r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.rubi1223r11.conditions
      Rubi.Section1_2_2_3.rubi1223r11.body Rubi.Section1_2_2_3.rubi1223r11.result
      Rubi.Section1_2_2_3.rubi1223r11.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1223r11_holdsF_real : Rubi.Section1_2_2_3.rubi1223r11.HoldsF .real :=
  rubi1223r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1223r11_holdsF_complex : Rubi.Section1_2_2_3.rubi1223r11.HoldsF .complex :=
  rubi1223r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #12: rewriting as the same integral. -/
private theorem rubi1223r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.rubi1223r12.conditions
      Rubi.Section1_2_2_3.rubi1223r12.body Rubi.Section1_2_2_3.rubi1223r12.result
      Rubi.Section1_2_2_3.rubi1223r12.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1223r12_holdsF_real : Rubi.Section1_2_2_3.rubi1223r12.HoldsF .real :=
  rubi1223r12_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1223r12_holdsF_complex : Rubi.Section1_2_2_3.rubi1223r12.HoldsF .complex :=
  rubi1223r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #17: rewriting as the same integral. -/
private theorem rubi1223r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.rubi1223r17.conditions
      Rubi.Section1_2_2_3.rubi1223r17.body Rubi.Section1_2_2_3.rubi1223r17.result
      Rubi.Section1_2_2_3.rubi1223r17.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1223r17_holdsF_real : Rubi.Section1_2_2_3.rubi1223r17.HoldsF .real :=
  rubi1223r17_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1223r17_holdsF_complex : Rubi.Section1_2_2_3.rubi1223r17.HoldsF .complex :=
  rubi1223r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #18: rewriting as the same integral. -/
private theorem rubi1223r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.rubi1223r18.conditions
      Rubi.Section1_2_2_3.rubi1223r18.body Rubi.Section1_2_2_3.rubi1223r18.result
      Rubi.Section1_2_2_3.rubi1223r18.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1223r18_holdsF_real : Rubi.Section1_2_2_3.rubi1223r18.HoldsF .real :=
  rubi1223r18_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1223r18_holdsF_complex : Rubi.Section1_2_2_3.rubi1223r18.HoldsF .complex :=
  rubi1223r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #19: splitting into two integrals. -/
private theorem rubi1223r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.rubi1223r19.conditions
      Rubi.Section1_2_2_3.rubi1223r19.body Rubi.Section1_2_2_3.rubi1223r19.result
      Rubi.Section1_2_2_3.rubi1223r19.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1223r19_holdsF_real : Rubi.Section1_2_2_3.rubi1223r19.HoldsF .real :=
  rubi1223r19_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1223r19_holdsF_complex : Rubi.Section1_2_2_3.rubi1223r19.HoldsF .complex :=
  rubi1223r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.2.3 #20: splitting into two integrals. -/
private theorem rubi1223r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.rubi1223r20.conditions
      Rubi.Section1_2_2_3.rubi1223r20.body Rubi.Section1_2_2_3.rubi1223r20.result
      Rubi.Section1_2_2_3.rubi1223r20.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r20, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi1223r20_holdsF_real : Rubi.Section1_2_2_3.rubi1223r20.HoldsF .real :=
  rubi1223r20_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1223r20_holdsF_complex : Rubi.Section1_2_2_3.rubi1223r20.HoldsF .complex :=
  rubi1223r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.2.3 #28: rewriting as the same integral. -/
private theorem rubi1223r28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.rubi1223r28.conditions
      Rubi.Section1_2_2_3.rubi1223r28.body Rubi.Section1_2_2_3.rubi1223r28.result
      Rubi.Section1_2_2_3.rubi1223r28.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1223r28_holdsF_real : Rubi.Section1_2_2_3.rubi1223r28.HoldsF .real :=
  rubi1223r28_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1223r28_holdsF_complex : Rubi.Section1_2_2_3.rubi1223r28.HoldsF .complex :=
  rubi1223r28_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #29: rewriting as the same integral. -/
private theorem rubi1223r29_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.rubi1223r29.conditions
      Rubi.Section1_2_2_3.rubi1223r29.body Rubi.Section1_2_2_3.rubi1223r29.result
      Rubi.Section1_2_2_3.rubi1223r29.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1223r29_holdsF_real : Rubi.Section1_2_2_3.rubi1223r29.HoldsF .real :=
  rubi1223r29_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1223r29_holdsF_complex : Rubi.Section1_2_2_3.rubi1223r29.HoldsF .complex :=
  rubi1223r29_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.2.3 #70: splitting into two integrals. -/
private theorem r1223c70_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.r1223c70.conditions
      Rubi.Section1_2_2_3.r1223c70.body Rubi.Section1_2_2_3.r1223c70.result
      Rubi.Section1_2_2_3.r1223c70.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.r1223c70, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem r1223c70_holdsF_real : Rubi.Section1_2_2_3.r1223c70.HoldsF .real :=
  r1223c70_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem r1223c70_holdsF_complex : Rubi.Section1_2_2_3.r1223c70.HoldsF .complex :=
  r1223c70_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.2.2.3 #71: splitting into two integrals. -/
private theorem r1223c71_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.r1223c71.conditions
      Rubi.Section1_2_2_3.r1223c71.body Rubi.Section1_2_2_3.r1223c71.result
      Rubi.Section1_2_2_3.r1223c71.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.r1223c71, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem r1223c71_holdsF_real : Rubi.Section1_2_2_3.r1223c71.HoldsF .real :=
  r1223c71_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem r1223c71_holdsF_complex : Rubi.Section1_2_2_3.r1223c71.HoldsF .complex :=
  r1223c71_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.2.2.3 #88: splitting into two integrals. -/
private theorem r1223c88_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.r1223c88.conditions
      Rubi.Section1_2_2_3.r1223c88.body Rubi.Section1_2_2_3.r1223c88.result
      Rubi.Section1_2_2_3.r1223c88.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.r1223c88, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem r1223c88_holdsF_real : Rubi.Section1_2_2_3.r1223c88.HoldsF .real :=
  r1223c88_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem r1223c88_holdsF_complex : Rubi.Section1_2_2_3.r1223c88.HoldsF .complex :=
  r1223c88_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.2.2.3 #89: splitting into two integrals. -/
private theorem r1223c89_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.r1223c89.conditions
      Rubi.Section1_2_2_3.r1223c89.body Rubi.Section1_2_2_3.r1223c89.result
      Rubi.Section1_2_2_3.r1223c89.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.r1223c89, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem r1223c89_holdsF_real : Rubi.Section1_2_2_3.r1223c89.HoldsF .real :=
  r1223c89_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem r1223c89_holdsF_complex : Rubi.Section1_2_2_3.r1223c89.HoldsF .complex :=
  r1223c89_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #53: rewriting as the same integral. -/
private theorem rubi1223r53_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.rubi1223r53.conditions
      Rubi.Section1_2_2_3.rubi1223r53.body Rubi.Section1_2_2_3.rubi1223r53.result
      Rubi.Section1_2_2_3.rubi1223r53.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r53, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1223r53_holdsF_real : Rubi.Section1_2_2_3.rubi1223r53.HoldsF .real :=
  rubi1223r53_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1223r53_holdsF_complex : Rubi.Section1_2_2_3.rubi1223r53.HoldsF .complex :=
  rubi1223r53_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #54: rewriting as the same integral. -/
private theorem rubi1223r54_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.rubi1223r54.conditions
      Rubi.Section1_2_2_3.rubi1223r54.body Rubi.Section1_2_2_3.rubi1223r54.result
      Rubi.Section1_2_2_3.rubi1223r54.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r54, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1223r54_holdsF_real : Rubi.Section1_2_2_3.rubi1223r54.HoldsF .real :=
  rubi1223r54_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1223r54_holdsF_complex : Rubi.Section1_2_2_3.rubi1223r54.HoldsF .complex :=
  rubi1223r54_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #56: rewriting as the same integral. -/
private theorem rubi1223r56_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.rubi1223r56.conditions
      Rubi.Section1_2_2_3.rubi1223r56.body Rubi.Section1_2_2_3.rubi1223r56.result
      Rubi.Section1_2_2_3.rubi1223r56.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_2_2_3.rubi1223r56, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1223r56_holdsF_real : Rubi.Section1_2_2_3.rubi1223r56.HoldsF .real :=
  rubi1223r56_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1223r56_holdsF_complex : Rubi.Section1_2_2_3.rubi1223r56.HoldsF .complex :=
  rubi1223r56_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #57: rewriting as the same integral. -/
private theorem rubi1223r57_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.rubi1223r57.conditions
      Rubi.Section1_2_2_3.rubi1223r57.body Rubi.Section1_2_2_3.rubi1223r57.result
      Rubi.Section1_2_2_3.rubi1223r57.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_2_2_3.rubi1223r57, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1223r57_holdsF_real : Rubi.Section1_2_2_3.rubi1223r57.HoldsF .real :=
  rubi1223r57_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1223r57_holdsF_complex : Rubi.Section1_2_2_3.rubi1223r57.HoldsF .complex :=
  rubi1223r57_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.2.3 #37: splitting into two integrals. -/
private theorem rubi1223r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.rubi1223r37.conditions
      Rubi.Section1_2_2_3.rubi1223r37.body Rubi.Section1_2_2_3.rubi1223r37.result
      Rubi.Section1_2_2_3.rubi1223r37.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1223r37_holdsF_real : Rubi.Section1_2_2_3.rubi1223r37.HoldsF .real :=
  rubi1223r37_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1223r37_holdsF_complex : Rubi.Section1_2_2_3.rubi1223r37.HoldsF .complex :=
  rubi1223r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.2.2.3 #38: splitting into two integrals. -/
private theorem rubi1223r38_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_3.rubi1223r38.conditions
      Rubi.Section1_2_2_3.rubi1223r38.body Rubi.Section1_2_2_3.rubi1223r38.result
      Rubi.Section1_2_2_3.rubi1223r38.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r38, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi1223r38_holdsF_real : Rubi.Section1_2_2_3.rubi1223r38.HoldsF .real :=
  rubi1223r38_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1223r38_holdsF_complex : Rubi.Section1_2_2_3.rubi1223r38.HoldsF .complex :=
  rubi1223r38_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #19: rewriting as the same integral. -/
private theorem rubi1224r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r19.conditions
      Rubi.Section1_2_2_4.rubi1224r19.body Rubi.Section1_2_2_4.rubi1224r19.result
      Rubi.Section1_2_2_4.rubi1224r19.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1224r19_holdsF_real : Rubi.Section1_2_2_4.rubi1224r19.HoldsF .real :=
  rubi1224r19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r19_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r19.HoldsF .complex :=
  rubi1224r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #20: rewriting as the same integral. -/
private theorem rubi1224r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r20.conditions
      Rubi.Section1_2_2_4.rubi1224r20.body Rubi.Section1_2_2_4.rubi1224r20.result
      Rubi.Section1_2_2_4.rubi1224r20.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r20, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1224r20_holdsF_real : Rubi.Section1_2_2_4.rubi1224r20.HoldsF .real :=
  rubi1224r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r20_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r20.HoldsF .complex :=
  rubi1224r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.2.4 #23: raising `m` by 2 and lowering `p` by 1. -/
private theorem rubi1224r23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r23.conditions
      Rubi.Section1_2_2_4.rubi1224r23.body Rubi.Section1_2_2_4.rubi1224r23.result
      Rubi.Section1_2_2_4.rubi1224r23.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1, hl1, hn2, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 4 * p + 3 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rubi1224r23_holdsF_real : Rubi.Section1_2_2_4.rubi1224r23.HoldsF .real :=
  rubi1224r23_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1224r23_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r23.HoldsF .complex :=
  rubi1224r23_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

/-- 1.2.2.4 #24: raising `m` by 2 and lowering `p` by 1. -/
private theorem rubi1224r24_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r24.conditions
      Rubi.Section1_2_2_4.rubi1224r24.body Rubi.Section1_2_2_4.rubi1224r24.result
      Rubi.Section1_2_2_4.rubi1224r24.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r24, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hl1, hn1, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 4)
    hbb.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 3 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi1224r24_holdsF_real : Rubi.Section1_2_2_4.rubi1224r24.HoldsF .real :=
  rubi1224r24_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1224r24_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r24.HoldsF .complex :=
  rubi1224r24_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

/-- 1.2.2.4 #27: lowering `m` by 2 and raising `p` by 1. -/
private theorem rubi1224r27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r27.conditions
      Rubi.Section1_2_2_4.rubi1224r27.body Rubi.Section1_2_2_4.rubi1224r27.result
      Rubi.Section1_2_2_4.rubi1224r27.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hl2, hi1, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi1224r27_holdsF_real : Rubi.Section1_2_2_4.rubi1224r27.HoldsF .real :=
  rubi1224r27_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1224r27_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r27.HoldsF .complex :=
  rubi1224r27_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.2.2.4 #35: rewriting as the same integral. -/
private theorem rubi1224r35_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r35.conditions
      Rubi.Section1_2_2_4.rubi1224r35.body Rubi.Section1_2_2_4.rubi1224r35.result
      Rubi.Section1_2_2_4.rubi1224r35.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r35, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1224r35_holdsF_real : Rubi.Section1_2_2_4.rubi1224r35.HoldsF .real :=
  rubi1224r35_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r35_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r35.HoldsF .complex :=
  rubi1224r35_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #36: rewriting as the same integral. -/
private theorem rubi1224r36_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r36.conditions
      Rubi.Section1_2_2_4.rubi1224r36.body Rubi.Section1_2_2_4.rubi1224r36.result
      Rubi.Section1_2_2_4.rubi1224r36.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r36, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1224r36_holdsF_real : Rubi.Section1_2_2_4.rubi1224r36.HoldsF .real :=
  rubi1224r36_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r36_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r36.HoldsF .complex :=
  rubi1224r36_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #37: rewriting as another integral. -/
private theorem rubi1224r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r37.conditions
      Rubi.Section1_2_2_4.rubi1224r37.body Rubi.Section1_2_2_4.rubi1224r37.result
      Rubi.Section1_2_2_4.rubi1224r37.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hi1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi1224r37_holdsF_real : Rubi.Section1_2_2_4.rubi1224r37.HoldsF .real :=
  rubi1224r37_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r37_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r37.HoldsF .complex :=
  rubi1224r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #38: rewriting as another integral. -/
private theorem rubi1224r38_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r38.conditions
      Rubi.Section1_2_2_4.rubi1224r38.body Rubi.Section1_2_2_4.rubi1224r38.result
      Rubi.Section1_2_2_4.rubi1224r38.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r38, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp

theorem rubi1224r38_holdsF_real : Rubi.Section1_2_2_4.rubi1224r38.HoldsF .real :=
  rubi1224r38_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r38_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r38.HoldsF .complex :=
  rubi1224r38_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #51: rewriting as another integral. -/
private theorem rubi1224r51_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r51.conditions
      Rubi.Section1_2_2_4.rubi1224r51.body Rubi.Section1_2_2_4.rubi1224r51.result
      Rubi.Section1_2_2_4.rubi1224r51.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r51, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, hi1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi1224r51_holdsF_real : Rubi.Section1_2_2_4.rubi1224r51.HoldsF .real :=
  rubi1224r51_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r51_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r51.HoldsF .complex :=
  rubi1224r51_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #52: rewriting as another integral. -/
private theorem rubi1224r52_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r52.conditions
      Rubi.Section1_2_2_4.rubi1224r52.body Rubi.Section1_2_2_4.rubi1224r52.result
      Rubi.Section1_2_2_4.rubi1224r52.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r52, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, hi1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp

theorem rubi1224r52_holdsF_real : Rubi.Section1_2_2_4.rubi1224r52.HoldsF .real :=
  rubi1224r52_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r52_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r52.HoldsF .complex :=
  rubi1224r52_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.2.4 #85: splitting into two integrals. -/
private theorem r1224c85_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.r1224c85.conditions
      Rubi.Section1_2_2_4.r1224c85.body Rubi.Section1_2_2_4.r1224c85.result
      Rubi.Section1_2_2_4.r1224c85.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.r1224c85, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ⟨hn2, ho1⟩, he1⟩ := hcs
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * x ^ 2 + c * x ^ 4) 2 = 0 ∨ P.powDefined
    (I.root (a + b * x ^ 2 + c * x ^ 4) 2) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + b * t ^ 2 + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem r1224c85_holdsF_real : Rubi.Section1_2_2_4.r1224c85.HoldsF .real :=
  r1224c85_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem r1224c85_holdsF_complex : Rubi.Section1_2_2_4.r1224c85.HoldsF .complex :=
  r1224c85_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex OrdCalc.complex

/-- 1.2.2.4 #86: splitting into two integrals. -/
private theorem r1224c86_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.r1224c86.conditions
      Rubi.Section1_2_2_4.r1224c86.body Rubi.Section1_2_2_4.r1224c86.result
      Rubi.Section1_2_2_4.r1224c86.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.r1224c86, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hn1, ho1⟩, he1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + c * x ^ 4) 2 = 0 ∨ P.powDefined (I.root (a + c * x ^ 4) 2)
    (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  field_simp
  subst hz3
  grind

theorem r1224c86_holdsF_real : Rubi.Section1_2_2_4.r1224c86.HoldsF .real :=
  r1224c86_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem r1224c86_holdsF_complex : Rubi.Section1_2_2_4.r1224c86.HoldsF .complex :=
  r1224c86_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #73: rewriting as the same integral. -/
private theorem rubi1224r73_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r73.conditions
      Rubi.Section1_2_2_4.rubi1224r73.body Rubi.Section1_2_2_4.rubi1224r73.result
      Rubi.Section1_2_2_4.rubi1224r73.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r73, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1224r73_holdsF_real : Rubi.Section1_2_2_4.rubi1224r73.HoldsF .real :=
  rubi1224r73_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r73_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r73.HoldsF .complex :=
  rubi1224r73_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #74: rewriting as the same integral. -/
private theorem rubi1224r74_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r74.conditions
      Rubi.Section1_2_2_4.rubi1224r74.body Rubi.Section1_2_2_4.rubi1224r74.result
      Rubi.Section1_2_2_4.rubi1224r74.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r74, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1224r74_holdsF_real : Rubi.Section1_2_2_4.rubi1224r74.HoldsF .real :=
  rubi1224r74_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r74_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r74.HoldsF .complex :=
  rubi1224r74_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #76: rewriting as the same integral. -/
private theorem rubi1224r76_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r76.conditions
      Rubi.Section1_2_2_4.rubi1224r76.body Rubi.Section1_2_2_4.rubi1224r76.result
      Rubi.Section1_2_2_4.rubi1224r76.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_2_2_4.rubi1224r76, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1224r76_holdsF_real : Rubi.Section1_2_2_4.rubi1224r76.HoldsF .real :=
  rubi1224r76_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r76_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r76.HoldsF .complex :=
  rubi1224r76_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #77: rewriting as the same integral. -/
private theorem rubi1224r77_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r77.conditions
      Rubi.Section1_2_2_4.rubi1224r77.body Rubi.Section1_2_2_4.rubi1224r77.result
      Rubi.Section1_2_2_4.rubi1224r77.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_2_2_4.rubi1224r77, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1224r77_holdsF_real : Rubi.Section1_2_2_4.rubi1224r77.HoldsF .real :=
  rubi1224r77_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r77_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r77.HoldsF .complex :=
  rubi1224r77_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #53: rewriting as the same integral. -/
private theorem rubi1224r53_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r53.conditions
      Rubi.Section1_2_2_4.rubi1224r53.body Rubi.Section1_2_2_4.rubi1224r53.result
      Rubi.Section1_2_2_4.rubi1224r53.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r53, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1224r53_holdsF_real : Rubi.Section1_2_2_4.rubi1224r53.HoldsF .real :=
  rubi1224r53_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r53_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r53.HoldsF .complex :=
  rubi1224r53_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #54: rewriting as the same integral. -/
private theorem rubi1224r54_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r54.conditions
      Rubi.Section1_2_2_4.rubi1224r54.body Rubi.Section1_2_2_4.rubi1224r54.result
      Rubi.Section1_2_2_4.rubi1224r54.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r54, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1224r54_holdsF_real : Rubi.Section1_2_2_4.rubi1224r54.HoldsF .real :=
  rubi1224r54_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r54_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r54.HoldsF .complex :=
  rubi1224r54_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.2.4 #63: splitting into two integrals. -/
private theorem rubi1224r63_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r63.conditions
      Rubi.Section1_2_2_4.rubi1224r63.body Rubi.Section1_2_2_4.rubi1224r63.result
      Rubi.Section1_2_2_4.rubi1224r63.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r63, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, ⟨hn3, ho1⟩, he1⟩ := hcs
  have hn3 := K.ne_of_closed_neg_one hn3
  have ho1n := oc.ne _ _ ho1
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * x ^ 2 + c * x ^ 4) 2 = 0 ∨ P.powDefined
    (I.root (a + b * x ^ 2 + c * x ^ 4) 2) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + b * t ^ 2 + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem rubi1224r63_holdsF_real : Rubi.Section1_2_2_4.rubi1224r63.HoldsF .real :=
  rubi1224r63_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi1224r63_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r63.HoldsF .complex :=
  rubi1224r63_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 1.2.2.4 #64: splitting into two integrals. -/
private theorem rubi1224r64_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r64.conditions
      Rubi.Section1_2_2_4.rubi1224r64.body Rubi.Section1_2_2_4.rubi1224r64.result
      Rubi.Section1_2_2_4.rubi1224r64.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r64, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ⟨hn2, ho1⟩, he1⟩ := hcs
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + c * x ^ 4) 2 = 0 ∨ P.powDefined (I.root (a + c * x ^ 4) 2)
    (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi1224r64_holdsF_real : Rubi.Section1_2_2_4.rubi1224r64.HoldsF .real :=
  rubi1224r64_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi1224r64_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r64.HoldsF .complex :=
  rubi1224r64_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 1.2.2.4 #65: splitting into two integrals. -/
private theorem rubi1224r65_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r65.conditions
      Rubi.Section1_2_2_4.rubi1224r65.body Rubi.Section1_2_2_4.rubi1224r65.result
      Rubi.Section1_2_2_4.rubi1224r65.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r65, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ⟨hn2, ho1⟩, he1⟩ := hcs
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * x ^ 2 + c * x ^ 4) 2 = 0 ∨ P.powDefined
    (I.root (a + b * x ^ 2 + c * x ^ 4) 2) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + b * t ^ 2 + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi1224r65_holdsF_real : Rubi.Section1_2_2_4.rubi1224r65.HoldsF .real :=
  rubi1224r65_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi1224r65_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r65.HoldsF .complex :=
  rubi1224r65_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 1.2.2.4 #66: splitting into two integrals. -/
private theorem rubi1224r66_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_4.rubi1224r66.conditions
      Rubi.Section1_2_2_4.rubi1224r66.body Rubi.Section1_2_2_4.rubi1224r66.result
      Rubi.Section1_2_2_4.rubi1224r66.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_4.rubi1224r66, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hn1, ho1⟩, he1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + c * x ^ 4) 2 = 0 ∨ P.powDefined (I.root (a + c * x ^ 4) 2)
    (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi1224r66_holdsF_real : Rubi.Section1_2_2_4.rubi1224r66.HoldsF .real :=
  rubi1224r66_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi1224r66_holdsF_complex : Rubi.Section1_2_2_4.rubi1224r66.HoldsF .complex :=
  rubi1224r66_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 1.2.2.7 #17: splitting into two integrals. -/
private theorem r1227c17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_7.r1227c17.conditions
      Rubi.Section1_2_2_7.r1227c17.body Rubi.Section1_2_2_7.r1227c17.result
      Rubi.Section1_2_2_7.r1227c17.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_7.r1227c17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ⟨hn2, ho1⟩, he1, hn3, ho2⟩ := hcs
  have hn2 := K.ne_of_closed_neg_one hn2
  have hn3 := K.ne_of_closed_neg_one hn3
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬B * d + A * e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * x ^ 2 + c * x ^ 4) 2 = 0 ∨ P.powDefined
    (I.root (a + b * x ^ 2 + c * x ^ 4) 2) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + b * t ^ 2 + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : c * d ^ 2 + -(a * e ^ 2) = w1 at *
  generalize hw2 : B * d + A * e = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem r1227c17_holdsF_real : Rubi.Section1_2_2_7.r1227c17.HoldsF .real :=
  r1227c17_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem r1227c17_holdsF_complex : Rubi.Section1_2_2_7.r1227c17.HoldsF .complex :=
  r1227c17_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex OrdCalc.complex

/-- 1.2.2.7 #18: splitting into two integrals. -/
private theorem r1227c18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_2_7.r1227c18.conditions
      Rubi.Section1_2_2_7.r1227c18.body Rubi.Section1_2_2_7.r1227c18.result
      Rubi.Section1_2_2_7.r1227c18.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_2_7.r1227c18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ⟨hn2, ho1⟩, he1, hn3, ho2⟩ := hcs
  have hn2 := K.ne_of_closed_neg_one hn2
  have hn3 := K.ne_of_closed_neg_one hn3
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬B * d + A * e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + c * x ^ 4) 2 = 0 ∨ P.powDefined (I.root (a + c * x ^ 4) 2)
    (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : c * d ^ 2 + -(a * e ^ 2) = w1 at *
  generalize hw2 : B * d + A * e = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem r1227c18_holdsF_real : Rubi.Section1_2_2_7.r1227c18.HoldsF .real :=
  r1227c18_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem r1227c18_holdsF_complex : Rubi.Section1_2_2_7.r1227c18.HoldsF .complex :=
  r1227c18_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.3.3 #21: splitting into two integrals. -/
private theorem rubi1233r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_3_3.rubi1233r21.conditions
      Rubi.Section1_2_3_3.rubi1233r21.body Rubi.Section1_2_3_3.rubi1233r21.result
      Rubi.Section1_2_3_3.rubi1233r21.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_3_3.rubi1233r21, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hn1, -⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc h1 h2 hp1
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + c * W1 = z3 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp

theorem rubi1233r21_holdsF_real : Rubi.Section1_2_3_3.rubi1233r21.HoldsF .real :=
  rubi1233r21_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rubi1233r21_holdsF_complex : Rubi.Section1_2_3_3.rubi1233r21.HoldsF .complex :=
  rubi1233r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

omit [CharZero 𝕜] in
/-- 1.2.3.4 #43: rewriting as another integral. -/
private theorem rubi1234r43_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_3_4.rubi1234r43.conditions
      Rubi.Section1_2_3_4.rubi1234r43.body Rubi.Section1_2_3_4.rubi1234r43.result
      Rubi.Section1_2_3_4.rubi1234r43.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_3_4.rubi1234r43, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hi1, ho1, hi2, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (d + e * P.pow t n) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W4 = z3 at *
  generalize hz6 : a + b * W4 + c * W3 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi1234r43_holdsF_real : Rubi.Section1_2_3_4.rubi1234r43.HoldsF .real :=
  rubi1234r43_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rubi1234r43_holdsF_complex : Rubi.Section1_2_3_4.rubi1234r43.HoldsF .complex :=
  rubi1234r43_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.3.4 #44: rewriting as another integral. -/
private theorem rubi1234r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_3_4.rubi1234r44.conditions
      Rubi.Section1_2_3_4.rubi1234r44.body Rubi.Section1_2_3_4.rubi1234r44.result
      Rubi.Section1_2_3_4.rubi1234r44.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_3_4.rubi1234r44, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe h1 hp1
  generalize P.pow (d + e * P.pow t n) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W4 = z3 at *
  generalize hz5 : a + c * W3 = z5 at *
  field_simp

theorem rubi1234r44_holdsF_real : Rubi.Section1_2_3_4.rubi1234r44.HoldsF .real :=
  rubi1234r44_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rubi1234r44_holdsF_complex : Rubi.Section1_2_3_4.rubi1234r44.HoldsF .complex :=
  rubi1234r44_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.3.4 #57: rewriting as another integral. -/
private theorem rubi1234r57_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_3_4.rubi1234r57.conditions
      Rubi.Section1_2_3_4.rubi1234r57.body Rubi.Section1_2_3_4.rubi1234r57.result
      Rubi.Section1_2_3_4.rubi1234r57.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_3_4.rubi1234r57, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hi1, ho1, -, hi2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (d + e * P.pow t n) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W4 = z3 at *
  generalize hz6 : a + b * W4 + c * W3 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi1234r57_holdsF_real : Rubi.Section1_2_3_4.rubi1234r57.HoldsF .real :=
  rubi1234r57_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rubi1234r57_holdsF_complex : Rubi.Section1_2_3_4.rubi1234r57.HoldsF .complex :=
  rubi1234r57_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.3.4 #58: rewriting as another integral. -/
private theorem rubi1234r58_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_3_4.rubi1234r58.conditions
      Rubi.Section1_2_3_4.rubi1234r58.body Rubi.Section1_2_3_4.rubi1234r58.result
      Rubi.Section1_2_3_4.rubi1234r58.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_3_4.rubi1234r58, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, -, hi2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe h1 hp1
  generalize P.pow (d + e * P.pow t n) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W4 = z3 at *
  generalize hz5 : a + c * W3 = z5 at *
  field_simp

theorem rubi1234r58_holdsF_real : Rubi.Section1_2_3_4.rubi1234r58.HoldsF .real :=
  rubi1234r58_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rubi1234r58_holdsF_complex : Rubi.Section1_2_3_4.rubi1234r58.HoldsF .complex :=
  rubi1234r58_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.3.4 #73: rewriting as another integral. -/
private theorem r1234c73_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_3_4.r1234c73.conditions
      Rubi.Section1_2_3_4.r1234c73.body Rubi.Section1_2_3_4.r1234c73.result
      Rubi.Section1_2_3_4.r1234c73.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_3_4.r1234c73, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hi1, ho1, hi2, ho2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = W1 at *
  generalize P.pow (d + e * P.pow t n) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz6 : a + b * W5 + c * W4 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem r1234c73_holdsF_real : Rubi.Section1_2_3_4.r1234c73.HoldsF .real :=
  r1234c73_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem r1234c73_holdsF_complex : Rubi.Section1_2_3_4.r1234c73.HoldsF .complex :=
  r1234c73_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.3.4 #70: rewriting as another integral. -/
private theorem rubi1234r70_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_3_4.rubi1234r70.conditions
      Rubi.Section1_2_3_4.rubi1234r70.body Rubi.Section1_2_3_4.rubi1234r70.result
      Rubi.Section1_2_3_4.rubi1234r70.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_3_4.rubi1234r70, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, ho2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe h1 hp1
  generalize P.pow (a + c * P.pow t (2 * n)) p = W1 at *
  generalize P.pow (d + e * P.pow t n) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz5 : a + c * W4 = z5 at *
  field_simp

theorem rubi1234r70_holdsF_real : Rubi.Section1_2_3_4.rubi1234r70.HoldsF .real :=
  rubi1234r70_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rubi1234r70_holdsF_complex : Rubi.Section1_2_3_4.rubi1234r70.HoldsF .complex :=
  rubi1234r70_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.3.4 #69: rewriting as another integral. -/
private theorem rubi1234r69_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_3_4.rubi1234r69.conditions
      Rubi.Section1_2_3_4.rubi1234r69.body Rubi.Section1_2_3_4.rubi1234r69.result
      Rubi.Section1_2_3_4.rubi1234r69.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_3_4.rubi1234r69, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hi1, ho1, -, hi2, -, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = W1 at *
  generalize P.pow (d + e * P.pow t n) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz6 : a + b * W5 + c * W4 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi1234r69_holdsF_real : Rubi.Section1_2_3_4.rubi1234r69.HoldsF .real :=
  rubi1234r69_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rubi1234r69_holdsF_complex : Rubi.Section1_2_3_4.rubi1234r69.HoldsF .complex :=
  rubi1234r69_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.3.2 #3: rewriting as the same integral. -/
private theorem rubi132r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_3_1.rubi132r3.conditions
      Rubi.Section1_3_1.rubi132r3.body Rubi.Section1_3_1.rubi132r3.result
      Rubi.Section1_3_1.rubi132r3.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_3_1.rubi132r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi132r3_holdsF_real : Rubi.Section1_3_1.rubi132r3.HoldsF .real :=
  rubi132r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi132r3_holdsF_complex : Rubi.Section1_3_1.rubi132r3.HoldsF .complex :=
  rubi132r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end OSR.Rubi.Section1StatedQuadratic
