module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.HalfPowers
public import OSR.Rubi.Stated.Section1_1_1_2
public import OSR.Rubi.Stated.Section1_1_1_3
public import OSR.Rubi.Stated.Section1_1_1_4
public import OSR.Rubi.Stated.Section1_1_2_1
public import OSR.Rubi.Stated.Section1_1_2_2
public import OSR.Rubi.Stated.Section1_1_2_3
public import OSR.Rubi.Stated.Section1_1_2_4
public import OSR.Rubi.Stated.Section1_1_2_5
public import OSR.Rubi.Stated.Section1_1_2_6
public import OSR.Rubi.Stated.Section1_1_2_7
public import OSR.Rubi.Stated.Section1_1_2_8
public import OSR.Rubi.Stated.Section1_1_2_9
public import OSR.Rubi.Stated.Section1_1_3_1
public import OSR.Rubi.Stated.Section1_1_3_2
public import OSR.Rubi.Stated.Section1_1_3_3
public import OSR.Rubi.Stated.Section1_1_3_4
public import OSR.Rubi.Stated.Section1_1_3_5
public import OSR.Rubi.Stated.Section1_1_3_6
public import OSR.Rubi.Stated.Section1_1_4_1
public import OSR.Rubi.Stated.Section1_2_1_1

@[expose] public section

/-! # RUBI chapter 1: algebraic functions, sections 1.1 and 1.2.1.1, mechanically stated rules

Proofs under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. -/

namespace OSR.Rubi.Section1StatedLinear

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

private theorem real_ordb : (∀ a, Interp.real.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
    ∀ a, Interp.real.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0 := by
  refine ⟨fun a (h : a < -2) => ⟨?_, ?_, ?_⟩, fun a (h : 2 < a) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

private theorem complex_ordb : (∀ a, Interp.complex.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
    ∀ a, Interp.complex.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

private theorem noInt_2_3 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (2 * 3⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((2 : ℤ) : 𝕜) = ((3 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

private theorem noInt_3_2 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (3 * 2⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((3 : ℤ) : 𝕜) = ((2 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

private theorem noInt_3_4 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (3 * 4⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((3 : ℤ) : 𝕜) = ((4 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

private theorem noInt_3 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (3⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((1 : ℤ) : 𝕜) = ((3 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

private theorem noInt_4 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (4⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((1 : ℤ) : 𝕜) = ((4 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

private theorem noInt_5_4 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (5 * 4⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((5 : ℤ) : 𝕜) = ((4 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

private theorem noInt_6 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (6⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((1 : ℤ) : 𝕜) = ((6 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

private theorem noInt_7_6 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (7 * 6⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((7 : ℤ) : 𝕜) = ((6 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

variable [CharZero 𝕜]

/-- 1.1.1.2 #5: lowering `m` by 1. -/
private theorem rubi1112r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_2.rubi1112r5.conditions
      Rubi.Section1_1_1_2.rubi1112r5.body Rubi.Section1_1_1_2.rubi1112r5.result
      Rubi.Section1_1_1_2.rubi1112r5.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_2.rubi1112r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v)
    hba.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi1112r5_holdsF_real : Rubi.Section1_1_1_2.rubi1112r5.HoldsF .real :=
  rubi1112r5_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1112r5_holdsF_complex : Rubi.Section1_1_1_2.rubi1112r5.HoldsF .complex :=
  rubi1112r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.2 #17: rewriting as the same integral. -/
private theorem r1112c17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_2.r1112c17.conditions
      Rubi.Section1_1_1_2.r1112c17.body Rubi.Section1_1_1_2.r1112c17.result
      Rubi.Section1_1_1_2.r1112c17.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_2.r1112c17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem r1112c17_holdsF_real : Rubi.Section1_1_1_2.r1112c17.HoldsF .real :=
  r1112c17_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1112c17_holdsF_complex : Rubi.Section1_1_1_2.r1112c17.HoldsF .complex :=
  r1112c17_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.2 #21: rewriting as the same integral. -/
private theorem r1112c21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_2.r1112c21.conditions
      Rubi.Section1_1_1_2.r1112c21.body Rubi.Section1_1_1_2.r1112c21.result
      Rubi.Section1_1_1_2.r1112c21.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_2.r1112c21, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem r1112c21_holdsF_real : Rubi.Section1_1_1_2.r1112c21.HoldsF .real :=
  r1112c21_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1112c21_holdsF_complex : Rubi.Section1_1_1_2.r1112c21.HoldsF .complex :=
  r1112c21_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.2 #22: rewriting as the same integral. -/
private theorem r1112c22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_2.r1112c22.conditions
      Rubi.Section1_1_1_2.r1112c22.body Rubi.Section1_1_1_2.r1112c22.result
      Rubi.Section1_1_1_2.r1112c22.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_2.r1112c22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem r1112c22_holdsF_real : Rubi.Section1_1_1_2.r1112c22.HoldsF .real :=
  r1112c22_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1112c22_holdsF_complex : Rubi.Section1_1_1_2.r1112c22.HoldsF .complex :=
  r1112c22_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.2 #11: raising `m` by 1. -/
private theorem rubi1112r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_2.rubi1112r11.conditions
      Rubi.Section1_1_1_2.rubi1112r11.body Rubi.Section1_1_1_2.rubi1112r11.result
      Rubi.Section1_1_1_2.rubi1112r11.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_2.rubi1112r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, hl1, -, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1112r11_holdsF_real : Rubi.Section1_1_1_2.rubi1112r11.HoldsF .real :=
  rubi1112r11_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1112r11_holdsF_complex : Rubi.Section1_1_1_2.rubi1112r11.HoldsF .complex :=
  rubi1112r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.1.1.2 #12: rewriting as the same integral. -/
private theorem rubi1112r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_2.rubi1112r12.conditions
      Rubi.Section1_1_1_2.rubi1112r12.body Rubi.Section1_1_1_2.rubi1112r12.result
      Rubi.Section1_1_1_2.rubi1112r12.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_2.rubi1112r12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1112r12_holdsF_real : Rubi.Section1_1_1_2.rubi1112r12.HoldsF .real :=
  rubi1112r12_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1112r12_holdsF_complex : Rubi.Section1_1_1_2.rubi1112r12.HoldsF .complex :=
  rubi1112r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.2 #13: rewriting as the same integral. -/
private theorem rubi1112r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_2.rubi1112r13.conditions
      Rubi.Section1_1_1_2.rubi1112r13.body Rubi.Section1_1_1_2.rubi1112r13.result
      Rubi.Section1_1_1_2.rubi1112r13.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_2.rubi1112r13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1112r13_holdsF_real : Rubi.Section1_1_1_2.rubi1112r13.HoldsF .real :=
  rubi1112r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1112r13_holdsF_complex : Rubi.Section1_1_1_2.rubi1112r13.HoldsF .complex :=
  rubi1112r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.1.2 #14: raising `m` by 1. -/
private theorem rubi1112r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_2.rubi1112r14.conditions
      Rubi.Section1_1_1_2.rubi1112r14.body Rubi.Section1_1_1_2.rubi1112r14.result
      Rubi.Section1_1_1_2.rubi1112r14.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_2.rubi1112r14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2, -, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1112r14_holdsF_real : Rubi.Section1_1_1_2.rubi1112r14.HoldsF .real :=
  rubi1112r14_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1112r14_holdsF_complex : Rubi.Section1_1_1_2.rubi1112r14.HoldsF .complex :=
  rubi1112r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #3: rewriting as the same integral. -/
private theorem r1113c3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_3.r1113c3.conditions
      Rubi.Section1_1_1_3.r1113c3.body Rubi.Section1_1_1_3.r1113c3.result
      Rubi.Section1_1_1_3.r1113c3.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_3.r1113c3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem r1113c3_holdsF_real : Rubi.Section1_1_1_3.r1113c3.HoldsF .real :=
  r1113c3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1113c3_holdsF_complex : Rubi.Section1_1_1_3.r1113c3.HoldsF .complex :=
  r1113c3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #4: rewriting as the same integral. -/
private theorem r1113c4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_3.r1113c4.conditions
      Rubi.Section1_1_1_3.r1113c4.body Rubi.Section1_1_1_3.r1113c4.result
      Rubi.Section1_1_1_3.r1113c4.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_3.r1113c4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem r1113c4_holdsF_real : Rubi.Section1_1_1_3.r1113c4.HoldsF .real :=
  r1113c4_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1113c4_holdsF_complex : Rubi.Section1_1_1_3.r1113c4.HoldsF .complex :=
  r1113c4_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #12: rewriting as the same integral. -/
private theorem r1113c12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_3.r1113c12.conditions
      Rubi.Section1_1_1_3.r1113c12.body Rubi.Section1_1_1_3.r1113c12.result
      Rubi.Section1_1_1_3.r1113c12.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_3.r1113c12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem r1113c12_holdsF_real : Rubi.Section1_1_1_3.r1113c12.HoldsF .real :=
  r1113c12_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1113c12_holdsF_complex : Rubi.Section1_1_1_3.r1113c12.HoldsF .complex :=
  r1113c12_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #18: rewriting as the same integral. -/
private theorem r1113c18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_3.r1113c18.conditions
      Rubi.Section1_1_1_3.r1113c18.body Rubi.Section1_1_1_3.r1113c18.result
      Rubi.Section1_1_1_3.r1113c18.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_3.r1113c18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem r1113c18_holdsF_real : Rubi.Section1_1_1_3.r1113c18.HoldsF .real :=
  r1113c18_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1113c18_holdsF_complex : Rubi.Section1_1_1_3.r1113c18.HoldsF .complex :=
  r1113c18_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #60: rewriting as the same integral. -/
private theorem r1113c60_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_3.r1113c60.conditions
      Rubi.Section1_1_1_3.r1113c60.body Rubi.Section1_1_1_3.r1113c60.result
      Rubi.Section1_1_1_3.r1113c60.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_3.r1113c60, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem r1113c60_holdsF_real : Rubi.Section1_1_1_3.r1113c60.HoldsF .real :=
  r1113c60_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1113c60_holdsF_complex : Rubi.Section1_1_1_3.r1113c60.HoldsF .complex :=
  r1113c60_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #3: rewriting as the same integral. -/
private theorem rubi1113r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_3.rubi1113r3.conditions
      Rubi.Section1_1_1_3.rubi1113r3.body Rubi.Section1_1_1_3.rubi1113r3.result
      Rubi.Section1_1_1_3.rubi1113r3.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_3.rubi1113r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1113r3_holdsF_real : Rubi.Section1_1_1_3.rubi1113r3.HoldsF .real :=
  rubi1113r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r3_holdsF_complex : Rubi.Section1_1_1_3.rubi1113r3.HoldsF .complex :=
  rubi1113r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #4: rewriting as the same integral. -/
private theorem rubi1113r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_3.rubi1113r4.conditions
      Rubi.Section1_1_1_3.rubi1113r4.body Rubi.Section1_1_1_3.rubi1113r4.result
      Rubi.Section1_1_1_3.rubi1113r4.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_3.rubi1113r4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1113r4_holdsF_real : Rubi.Section1_1_1_3.rubi1113r4.HoldsF .real :=
  rubi1113r4_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r4_holdsF_complex : Rubi.Section1_1_1_3.rubi1113r4.HoldsF .complex :=
  rubi1113r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #11: rewriting as the same integral. -/
private theorem rubi1113r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_3.rubi1113r11.conditions
      Rubi.Section1_1_1_3.rubi1113r11.body Rubi.Section1_1_1_3.rubi1113r11.result
      Rubi.Section1_1_1_3.rubi1113r11.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_3.rubi1113r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1113r11_holdsF_real : Rubi.Section1_1_1_3.rubi1113r11.HoldsF .real :=
  rubi1113r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r11_holdsF_complex : Rubi.Section1_1_1_3.rubi1113r11.HoldsF .complex :=
  rubi1113r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #17: rewriting as the same integral. -/
private theorem rubi1113r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_3.rubi1113r17.conditions
      Rubi.Section1_1_1_3.rubi1113r17.body Rubi.Section1_1_1_3.rubi1113r17.result
      Rubi.Section1_1_1_3.rubi1113r17.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_3.rubi1113r17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1113r17_holdsF_real : Rubi.Section1_1_1_3.rubi1113r17.HoldsF .real :=
  rubi1113r17_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r17_holdsF_complex : Rubi.Section1_1_1_3.rubi1113r17.HoldsF .complex :=
  rubi1113r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #52: rewriting as the same integral. -/
private theorem rubi1113r52_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_3.rubi1113r52.conditions
      Rubi.Section1_1_1_3.rubi1113r52.body Rubi.Section1_1_1_3.rubi1113r52.result
      Rubi.Section1_1_1_3.rubi1113r52.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_3.rubi1113r52, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1113r52_holdsF_real : Rubi.Section1_1_1_3.rubi1113r52.HoldsF .real :=
  rubi1113r52_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1113r52_holdsF_complex : Rubi.Section1_1_1_3.rubi1113r52.HoldsF .complex :=
  rubi1113r52_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #1: rewriting as the same integral. -/
private theorem r1114c1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_4.r1114c1.conditions
      Rubi.Section1_1_1_4.r1114c1.body Rubi.Section1_1_1_4.r1114c1.result
      Rubi.Section1_1_1_4.r1114c1.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_4.r1114c1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem r1114c1_holdsF_real : Rubi.Section1_1_1_4.r1114c1.HoldsF .real :=
  r1114c1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1114c1_holdsF_complex : Rubi.Section1_1_1_4.r1114c1.HoldsF .complex :=
  r1114c1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #7: rewriting as the same integral. -/
private theorem r1114c7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_4.r1114c7.conditions
      Rubi.Section1_1_1_4.r1114c7.body Rubi.Section1_1_1_4.r1114c7.result
      Rubi.Section1_1_1_4.r1114c7.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_4.r1114c7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem r1114c7_holdsF_real : Rubi.Section1_1_1_4.r1114c7.HoldsF .real :=
  r1114c7_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1114c7_holdsF_complex : Rubi.Section1_1_1_4.r1114c7.HoldsF .complex :=
  r1114c7_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #42: rewriting as the same integral. -/
private theorem r1114c42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_4.r1114c42.conditions
      Rubi.Section1_1_1_4.r1114c42.body Rubi.Section1_1_1_4.r1114c42.result
      Rubi.Section1_1_1_4.r1114c42.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_4.r1114c42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem r1114c42_holdsF_real : Rubi.Section1_1_1_4.r1114c42.HoldsF .real :=
  r1114c42_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1114c42_holdsF_complex : Rubi.Section1_1_1_4.r1114c42.HoldsF .complex :=
  r1114c42_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #44: rewriting as the same integral. -/
private theorem r1114c44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_4.r1114c44.conditions
      Rubi.Section1_1_1_4.r1114c44.body Rubi.Section1_1_1_4.r1114c44.result
      Rubi.Section1_1_1_4.r1114c44.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_1_1_4.r1114c44, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem r1114c44_holdsF_real : Rubi.Section1_1_1_4.r1114c44.HoldsF .real :=
  r1114c44_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1114c44_holdsF_complex : Rubi.Section1_1_1_4.r1114c44.HoldsF .complex :=
  r1114c44_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #1: rewriting as the same integral. -/
private theorem rubi1114r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_4.rubi1114r1.conditions
      Rubi.Section1_1_1_4.rubi1114r1.body Rubi.Section1_1_1_4.rubi1114r1.result
      Rubi.Section1_1_1_4.rubi1114r1.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_4.rubi1114r1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1114r1_holdsF_real : Rubi.Section1_1_1_4.rubi1114r1.HoldsF .real :=
  rubi1114r1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1114r1_holdsF_complex : Rubi.Section1_1_1_4.rubi1114r1.HoldsF .complex :=
  rubi1114r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #7: rewriting as the same integral. -/
private theorem rubi1114r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_4.rubi1114r7.conditions
      Rubi.Section1_1_1_4.rubi1114r7.body Rubi.Section1_1_1_4.rubi1114r7.result
      Rubi.Section1_1_1_4.rubi1114r7.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_4.rubi1114r7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1114r7_holdsF_real : Rubi.Section1_1_1_4.rubi1114r7.HoldsF .real :=
  rubi1114r7_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1114r7_holdsF_complex : Rubi.Section1_1_1_4.rubi1114r7.HoldsF .complex :=
  rubi1114r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #40: rewriting as the same integral. -/
private theorem rubi1114r40_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_4.rubi1114r40.conditions
      Rubi.Section1_1_1_4.rubi1114r40.body Rubi.Section1_1_1_4.rubi1114r40.result
      Rubi.Section1_1_1_4.rubi1114r40.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_1_4.rubi1114r40, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1114r40_holdsF_real : Rubi.Section1_1_1_4.rubi1114r40.HoldsF .real :=
  rubi1114r40_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1114r40_holdsF_complex : Rubi.Section1_1_1_4.rubi1114r40.HoldsF .complex :=
  rubi1114r40_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #42: rewriting as the same integral. -/
private theorem rubi1114r42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_1_4.rubi1114r42.conditions
      Rubi.Section1_1_1_4.rubi1114r42.body Rubi.Section1_1_1_4.rubi1114r42.result
      Rubi.Section1_1_1_4.rubi1114r42.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_1_1_4.rubi1114r42, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1114r42_holdsF_real : Rubi.Section1_1_1_4.rubi1114r42.HoldsF .real :=
  rubi1114r42_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1114r42_holdsF_complex : Rubi.Section1_1_1_4.rubi1114r42.HoldsF .complex :=
  rubi1114r42_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.1 #5: rewriting as the same integral. -/
private theorem rubi1121r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_1.rubi1121r5.conditions
      Rubi.Section1_1_2_1.rubi1121r5.body Rubi.Section1_1_2_1.rubi1121r5.result
      Rubi.Section1_1_2_1.rubi1121r5.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_1.rubi1121r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1121r5_holdsF_real : Rubi.Section1_1_2_1.rubi1121r5.HoldsF .real :=
  rubi1121r5_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1121r5_holdsF_complex : Rubi.Section1_1_2_1.rubi1121r5.HoldsF .complex :=
  rubi1121r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.3.1 #25: raising `4⁻¹` by 1. -/
private theorem rubi1131r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_1.rubi1131r25.conditions
      Rubi.Section1_1_2_1.rubi1131r25.body Rubi.Section1_1_2_1.rubi1131r25.result
      Rubi.Section1_1_2_1.rubi1131r25.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_1.rubi1131r25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_4 I, noInt_5_4 I, false_or] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hn1, ho2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (5 * 4⁻¹) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 2) (5 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 2) (5 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_of_closed_neg_one hbb
    have := (PowerAlg.combo K al (1) (0) (1) (5 * 4⁻¹) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).const_mul _).fun_mul ((K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 2) hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _)).fun_inv hbb0)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (5 * 4⁻¹) = P.pow (a + b * t ^ 2) (4⁻¹) * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2) (5 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 2) (4⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi1131r25_holdsF_real : Rubi.Section1_1_2_1.rubi1131r25.HoldsF .real :=
  rubi1131r25_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rubi1131r25_holdsF_complex : Rubi.Section1_1_2_1.rubi1131r25.HoldsF .complex :=
  rubi1131r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

/-- 1.1.3.1 #36: raising `6⁻¹` by 1. -/
private theorem rubi1131r36_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_1.rubi1131r36.conditions
      Rubi.Section1_1_2_1.rubi1131r36.body Rubi.Section1_1_2_1.rubi1131r36.result
      Rubi.Section1_1_2_1.rubi1131r36.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_1_2_1.rubi1131r36, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_6 I, noInt_7_6 I, false_or] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (7 * 6⁻¹) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 2) (7 * 6⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 2) (7 * 6⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_of_closed_neg_one hbb
    have := (PowerAlg.combo K al (1) (0) (1) (7 * 6⁻¹) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 2) 6⁻¹ = 0 ∨ P.powDefined
    (2 * P.pow (a + b * x ^ 2) (6⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_of_closed_neg_one hbb
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).const_mul _).fun_mul (((K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 2) hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _)).const_mul _).fun_inv (by grind))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (7 * 6⁻¹) = P.pow (a + b * t ^ 2) (6⁻¹) * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2) (7 * 6⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 2) (6⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi1131r36_holdsF_real : Rubi.Section1_1_2_1.rubi1131r36.HoldsF .real :=
  rubi1131r36_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rubi1131r36_holdsF_complex : Rubi.Section1_1_2_1.rubi1131r36.HoldsF .complex :=
  rubi1131r36_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

omit [CharZero 𝕜] in
/-- 1.1.2.2 #6: rewriting as the same integral. -/
private theorem rubi1122r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_2.rubi1122r6.conditions
      Rubi.Section1_1_2_2.rubi1122r6.body Rubi.Section1_1_2_2.rubi1122r6.result
      Rubi.Section1_1_2_2.rubi1122r6.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_2.rubi1122r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1122r6_holdsF_real : Rubi.Section1_1_2_2.rubi1122r6.HoldsF .real :=
  rubi1122r6_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1122r6_holdsF_complex : Rubi.Section1_1_2_2.rubi1122r6.HoldsF .complex :=
  rubi1122r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.3.2 #41: raising `4⁻¹` by 1. -/
private theorem rubi1132r41_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_2.rubi1132r41.conditions
      Rubi.Section1_1_2_2.rubi1132r41.body Rubi.Section1_1_2_2.rubi1132r41.result
      Rubi.Section1_1_2_2.rubi1132r41.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_2.rubi1132r41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_3_2 I, noInt_4 I, noInt_5_4 I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, ho1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (5 * 4⁻¹) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 2) (5 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 2) (5 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_of_closed_neg_one hbb
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have := (PowerAlg.combo K al (1) (0) (1) (5 * 4⁻¹) hbc hbc (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, (¬c = 0 ∧ ¬I.root (c * x) 2 = 0) ∧ ¬P.pow (a + b * x ^ 2) 4⁻¹ = 0 ∨
    P.powDefined (c * I.root (c * x) 2 * P.pow (a + b * x ^ 2) (4⁻¹)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_of_closed_neg_one hbb
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbcw := al.ne_zero _ _ hbc
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => c * v) (ic.root _ hba.self_of_nhds hbb0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hbc.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_inv (by grind)).const_mul
    _).fun_neg).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (5 * 4⁻¹) = P.pow (a + b * t ^ 2) (4⁻¹) * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2) (5 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 2) (4⁻¹) = W2 at *
  generalize I.root (c * t) 2 = z1 at *
  have hbb_c : c ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_t : t ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz3 : a + b * t ^ 2 = z3 at *
  have hbda_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbda0
  field_simp
  subst hz3
  grind

theorem rubi1132r41_holdsF_real : Rubi.Section1_1_2_2.rubi1132r41.HoldsF .real :=
  rubi1132r41_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real
    PowerAlg.real OrdCalc.real

theorem rubi1132r41_holdsF_complex : Rubi.Section1_1_2_2.rubi1132r41.HoldsF .complex :=
  rubi1132r41_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex PowerAlg.complex OrdCalc.complex

/-- 1.1.2.2 #33: lowering `p` by 1. -/
private theorem rubi1122r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_2.rubi1122r33.conditions
      Rubi.Section1_1_2_2.rubi1122r33.body Rubi.Section1_1_2_2.rubi1122r33.result
      Rubi.Section1_1_2_2.rubi1122r33.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_2.rubi1122r33, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2)
    hbb.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (c * t) (m + 1) = W3 at *
  generalize P.pow (c * t) m = W4 at *
  have hba_c : c ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi1122r33_holdsF_real : Rubi.Section1_1_2_2.rubi1122r33.HoldsF .real :=
  rubi1122r33_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1122r33_holdsF_complex : Rubi.Section1_1_2_2.rubi1122r33.HoldsF .complex :=
  rubi1122r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.3 #28: rewriting as the same integral. -/
private theorem rubi1123r28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_3.rubi1123r28.conditions
      Rubi.Section1_1_2_3.rubi1123r28.body Rubi.Section1_1_2_3.rubi1123r28.result
      Rubi.Section1_1_2_3.rubi1123r28.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_3.rubi1123r28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1123r28_holdsF_real : Rubi.Section1_1_2_3.rubi1123r28.HoldsF .real :=
  rubi1123r28_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1123r28_holdsF_complex : Rubi.Section1_1_2_3.rubi1123r28.HoldsF .complex :=
  rubi1123r28_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.3 #53: rewriting as the same integral. -/
private theorem rubi1123r53_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_3.rubi1123r53.conditions
      Rubi.Section1_1_2_3.rubi1123r53.body Rubi.Section1_1_2_3.rubi1123r53.result
      Rubi.Section1_1_2_3.rubi1123r53.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_3.rubi1123r53, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1123r53_holdsF_real : Rubi.Section1_1_2_3.rubi1123r53.HoldsF .real :=
  rubi1123r53_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1123r53_holdsF_complex : Rubi.Section1_1_2_3.rubi1123r53.HoldsF .complex :=
  rubi1123r53_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.3 #68: rewriting as the same integral. -/
private theorem rubi1123r68_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_3.rubi1123r68.conditions
      Rubi.Section1_1_2_3.rubi1123r68.body Rubi.Section1_1_2_3.rubi1123r68.result
      Rubi.Section1_1_2_3.rubi1123r68.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_3.rubi1123r68, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1123r68_holdsF_real : Rubi.Section1_1_2_3.rubi1123r68.HoldsF .real :=
  rubi1123r68_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1123r68_holdsF_complex : Rubi.Section1_1_2_3.rubi1123r68.HoldsF .complex :=
  rubi1123r68_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.4 #24: raising `m` by 4 and lowering `p` by 1. -/
private theorem rubi1124r24_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_4.rubi1124r24.conditions
      Rubi.Section1_1_2_4.rubi1124r24.body Rubi.Section1_1_2_4.rubi1124r24.result
      Rubi.Section1_1_2_4.rubi1124r24.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_4.rubi1124r24, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ho1, hl1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq (4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬(e) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd4.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2)
    hbb.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v ^ 2) hbc.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t ^ 2) (p + (-1)) = P.pow (c + d * t ^ 2) p / (c + d * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e * t) (m + 4) = P.pow (e * t) m * (e * t) ^ 4 :=
    K.pow_shift hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) p = W4 at *
  generalize P.pow (e * t) (m + 1) = W5 at *
  generalize P.pow (e * t) (m + 4) = W6 at *
  generalize P.pow (e * t) m = W7 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi1124r24_holdsF_real : Rubi.Section1_1_2_4.rubi1124r24.HoldsF .real :=
  rubi1124r24_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1124r24_holdsF_complex : Rubi.Section1_1_2_4.rubi1124r24.HoldsF .complex :=
  rubi1124r24_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

/-- 1.1.3.4 #5: rewriting as the same integral. -/
private theorem rubi1134r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_4.rubi1134r5.conditions
      Rubi.Section1_1_2_4.rubi1134r5.body Rubi.Section1_1_2_4.rubi1134r5.result
      Rubi.Section1_1_2_4.rubi1134r5.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_4.rubi1134r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_4 I, false_or] at *
  tauto

theorem rubi1134r5_holdsF_real : Rubi.Section1_1_2_4.rubi1134r5.HoldsF .real :=
  rubi1134r5_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1134r5_holdsF_complex : Rubi.Section1_1_2_4.rubi1134r5.HoldsF .complex :=
  rubi1134r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.3.4 #8: rewriting as the same integral. -/
private theorem rubi1134r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_4.rubi1134r8.conditions
      Rubi.Section1_1_2_4.rubi1134r8.body Rubi.Section1_1_2_4.rubi1134r8.result
      Rubi.Section1_1_2_4.rubi1134r8.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_4.rubi1134r8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_3_4 I, false_or] at *
  tauto

theorem rubi1134r8_holdsF_real : Rubi.Section1_1_2_4.rubi1134r8.HoldsF .real :=
  rubi1134r8_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1134r8_holdsF_complex : Rubi.Section1_1_2_4.rubi1134r8.HoldsF .complex :=
  rubi1134r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.4 #40: rewriting as the same integral. -/
private theorem rubi1124r40_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_4.rubi1124r40.conditions
      Rubi.Section1_1_2_4.rubi1124r40.body Rubi.Section1_1_2_4.rubi1124r40.result
      Rubi.Section1_1_2_4.rubi1124r40.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_4.rubi1124r40, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1124r40_holdsF_real : Rubi.Section1_1_2_4.rubi1124r40.HoldsF .real :=
  rubi1124r40_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1124r40_holdsF_complex : Rubi.Section1_1_2_4.rubi1124r40.HoldsF .complex :=
  rubi1124r40_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.4 #82: rewriting as the same integral. -/
private theorem rubi1124r82_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_4.rubi1124r82.conditions
      Rubi.Section1_1_2_4.rubi1124r82.body Rubi.Section1_1_2_4.rubi1124r82.result
      Rubi.Section1_1_2_4.rubi1124r82.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_4.rubi1124r82, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1124r82_holdsF_real : Rubi.Section1_1_2_4.rubi1124r82.HoldsF .real :=
  rubi1124r82_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1124r82_holdsF_complex : Rubi.Section1_1_2_4.rubi1124r82.HoldsF .complex :=
  rubi1124r82_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.5 #1: rewriting as the same integral. -/
private theorem rubi1125r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_5.rubi1125r1.conditions
      Rubi.Section1_1_2_5.rubi1125r1.body Rubi.Section1_1_2_5.rubi1125r1.result
      Rubi.Section1_1_2_5.rubi1125r1.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_5.rubi1125r1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1125r1_holdsF_real : Rubi.Section1_1_2_5.rubi1125r1.HoldsF .real :=
  rubi1125r1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1125r1_holdsF_complex : Rubi.Section1_1_2_5.rubi1125r1.HoldsF .complex :=
  rubi1125r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.5 #39: rewriting as the same integral. -/
private theorem rubi1125r39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_5.rubi1125r39.conditions
      Rubi.Section1_1_2_5.rubi1125r39.body Rubi.Section1_1_2_5.rubi1125r39.result
      Rubi.Section1_1_2_5.rubi1125r39.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_1_2_5.rubi1125r39, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1125r39_holdsF_real : Rubi.Section1_1_2_5.rubi1125r39.HoldsF .real :=
  rubi1125r39_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1125r39_holdsF_complex : Rubi.Section1_1_2_5.rubi1125r39.HoldsF .complex :=
  rubi1125r39_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #3: rewriting as the same integral. -/
private theorem rubi1126r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_6.rubi1126r3.conditions
      Rubi.Section1_1_2_6.rubi1126r3.body Rubi.Section1_1_2_6.rubi1126r3.result
      Rubi.Section1_1_2_6.rubi1126r3.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_6.rubi1126r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1126r3_holdsF_real : Rubi.Section1_1_2_6.rubi1126r3.HoldsF .real :=
  rubi1126r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1126r3_holdsF_complex : Rubi.Section1_1_2_6.rubi1126r3.HoldsF .complex :=
  rubi1126r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #12: rewriting as the same integral. -/
private theorem rubi1126r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_6.rubi1126r12.conditions
      Rubi.Section1_1_2_6.rubi1126r12.body Rubi.Section1_1_2_6.rubi1126r12.result
      Rubi.Section1_1_2_6.rubi1126r12.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_1_2_6.rubi1126r12, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1126r12_holdsF_real : Rubi.Section1_1_2_6.rubi1126r12.HoldsF .real :=
  rubi1126r12_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1126r12_holdsF_complex : Rubi.Section1_1_2_6.rubi1126r12.HoldsF .complex :=
  rubi1126r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #20: rewriting as the same integral. -/
private theorem rubi1126r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_6.rubi1126r20.conditions
      Rubi.Section1_1_2_6.rubi1126r20.body Rubi.Section1_1_2_6.rubi1126r20.result
      Rubi.Section1_1_2_6.rubi1126r20.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_1_2_6.rubi1126r20, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1126r20_holdsF_real : Rubi.Section1_1_2_6.rubi1126r20.HoldsF .real :=
  rubi1126r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1126r20_holdsF_complex : Rubi.Section1_1_2_6.rubi1126r20.HoldsF .complex :=
  rubi1126r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.7 #35: rewriting as the same integral. -/
private theorem rubi1127r35_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_7.rubi1127r35.conditions
      Rubi.Section1_1_2_7.rubi1127r35.body Rubi.Section1_1_2_7.rubi1127r35.result
      Rubi.Section1_1_2_7.rubi1127r35.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_7.rubi1127r35, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1127r35_holdsF_real : Rubi.Section1_1_2_7.rubi1127r35.HoldsF .real :=
  rubi1127r35_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1127r35_holdsF_complex : Rubi.Section1_1_2_7.rubi1127r35.HoldsF .complex :=
  rubi1127r35_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.7 #37: rewriting as the same integral. -/
private theorem rubi1127r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_7.rubi1127r37.conditions
      Rubi.Section1_1_2_7.rubi1127r37.body Rubi.Section1_1_2_7.rubi1127r37.result
      Rubi.Section1_1_2_7.rubi1127r37.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_7.rubi1127r37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1127r37_holdsF_real : Rubi.Section1_1_2_7.rubi1127r37.HoldsF .real :=
  rubi1127r37_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1127r37_holdsF_complex : Rubi.Section1_1_2_7.rubi1127r37.HoldsF .complex :=
  rubi1127r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.7 #44: rewriting as the same integral. -/
private theorem rubi1127r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_7.rubi1127r44.conditions
      Rubi.Section1_1_2_7.rubi1127r44.body Rubi.Section1_1_2_7.rubi1127r44.result
      Rubi.Section1_1_2_7.rubi1127r44.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_7.rubi1127r44, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1127r44_holdsF_real : Rubi.Section1_1_2_7.rubi1127r44.HoldsF .real :=
  rubi1127r44_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1127r44_holdsF_complex : Rubi.Section1_1_2_7.rubi1127r44.HoldsF .complex :=
  rubi1127r44_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.8 #78: rewriting as the same integral. -/
private theorem rubi1128r78_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_8.rubi1128r78.conditions
      Rubi.Section1_1_2_8.rubi1128r78.body Rubi.Section1_1_2_8.rubi1128r78.result
      Rubi.Section1_1_2_8.rubi1128r78.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_8.rubi1128r78, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1128r78_holdsF_real : Rubi.Section1_1_2_8.rubi1128r78.HoldsF .real :=
  rubi1128r78_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1128r78_holdsF_complex : Rubi.Section1_1_2_8.rubi1128r78.HoldsF .complex :=
  rubi1128r78_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.8 #79: rewriting as the same integral. -/
private theorem rubi1128r79_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_8.rubi1128r79.conditions
      Rubi.Section1_1_2_8.rubi1128r79.body Rubi.Section1_1_2_8.rubi1128r79.result
      Rubi.Section1_1_2_8.rubi1128r79.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_8.rubi1128r79, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1128r79_holdsF_real : Rubi.Section1_1_2_8.rubi1128r79.HoldsF .real :=
  rubi1128r79_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1128r79_holdsF_complex : Rubi.Section1_1_2_8.rubi1128r79.HoldsF .complex :=
  rubi1128r79_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.8 #91: lowering `p` by 1. -/
private theorem rubi1128r91_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (op : OrdPos I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_8.rubi1128r91.conditions
      Rubi.Section1_1_2_8.rubi1128r91.body Rubi.Section1_1_2_8.rubi1128r91.result
      Rubi.Section1_1_2_8.rubi1128r91.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_8.rubi1128r91, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hi1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p = 0 := by grind
  have hg2 : ¬2 * p + 1 = 0 := by exact op.odd_ne _ ho1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hba.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  generalize hw1 : 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi1128r91_holdsF_real : Rubi.Section1_1_2_8.rubi1128r91.HoldsF .real :=
  rubi1128r91_holdsF Interp.real PowerExt.real PowerCalc.real OrdPos.real OrdCalc.real

theorem rubi1128r91_holdsF_complex : Rubi.Section1_1_2_8.rubi1128r91.HoldsF .complex :=
  rubi1128r91_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdPos.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.8 #92: raising `m` by 2 and lowering `p` by 1. -/
private theorem rubi1128r92_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_8.rubi1128r92.conditions
      Rubi.Section1_1_2_8.rubi1128r92.body Rubi.Section1_1_2_8.rubi1128r92.result
      Rubi.Section1_1_2_8.rubi1128r92.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_8.rubi1128r92, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, hl1, ho1, -, hi2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord2.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hg2 : ¬m + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow t (m + 2) = P.pow t m * t ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + 2) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi1128r92_holdsF_real : Rubi.Section1_1_2_8.rubi1128r92.HoldsF .real :=
  rubi1128r92_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ordb

theorem rubi1128r92_holdsF_complex : Rubi.Section1_1_2_8.rubi1128r92.HoldsF .complex :=
  rubi1128r92_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ordb

omit [CharZero 𝕜] in
/-- 1.1.2.8 #97: splitting into two integrals. -/
private theorem rubi1128r97_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_8.rubi1128r97.conditions
      Rubi.Section1_1_2_8.rubi1128r97.body Rubi.Section1_1_2_8.rubi1128r97.result
      Rubi.Section1_1_2_8.rubi1128r97.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_8.rubi1128r97, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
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
  generalize P.pow (a + b * t ^ 2) p = W1 at *
  generalize P.pow t (m + 1) = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  field_simp

theorem rubi1128r97_holdsF_real : Rubi.Section1_1_2_8.rubi1128r97.HoldsF .real :=
  rubi1128r97_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1128r97_holdsF_complex : Rubi.Section1_1_2_8.rubi1128r97.HoldsF .complex :=
  rubi1128r97_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.8 #99: raising `m` by 2 and lowering `p` by 1. -/
private theorem rubi1128r99_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_8.rubi1128r99.conditions
      Rubi.Section1_1_2_8.rubi1128r99.body Rubi.Section1_1_2_8.rubi1128r99.result
      Rubi.Section1_1_2_8.rubi1128r99.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_8.rubi1128r99, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hl1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord2.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬m + 2 = 0 := by grind
  have hg4 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_id' t).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 2) = P.pow (e * t) m * (e * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) (m + 2) = W4 at *
  generalize P.pow (e * t) m = W5 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi1128r99_holdsF_real : Rubi.Section1_1_2_8.rubi1128r99.HoldsF .real :=
  rubi1128r99_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ordb

theorem rubi1128r99_holdsF_complex : Rubi.Section1_1_2_8.rubi1128r99.HoldsF .complex :=
  rubi1128r99_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ordb

omit [CharZero 𝕜] in
/-- 1.1.2.8 #133: rewriting as the same integral. -/
private theorem rubi1128r133_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_8.rubi1128r133.conditions
      Rubi.Section1_1_2_8.rubi1128r133.body Rubi.Section1_1_2_8.rubi1128r133.result
      Rubi.Section1_1_2_8.rubi1128r133.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_8.rubi1128r133, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1128r133_holdsF_real : Rubi.Section1_1_2_8.rubi1128r133.HoldsF .real :=
  rubi1128r133_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1128r133_holdsF_complex : Rubi.Section1_1_2_8.rubi1128r133.HoldsF .complex :=
  rubi1128r133_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.8 #143: raising `p` by 1. -/
private theorem rubi1128r143_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_8.rubi1128r143.conditions
      Rubi.Section1_1_2_8.rubi1128r143.body Rubi.Section1_1_2_8.rubi1128r143.result
      Rubi.Section1_1_2_8.rubi1128r143.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_8.rubi1128r143, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c ^ 2 + a * d ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1128r143_holdsF_real : Rubi.Section1_1_2_8.rubi1128r143.HoldsF .real :=
  rubi1128r143_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1128r143_holdsF_complex : Rubi.Section1_1_2_8.rubi1128r143.HoldsF .complex :=
  rubi1128r143_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.1.2.8 #144: raising `n` by 1. -/
private theorem rubi1128r144_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_8.rubi1128r144.conditions
      Rubi.Section1_1_2_8.rubi1128r144.body Rubi.Section1_1_2_8.rubi1128r144.result
      Rubi.Section1_1_2_8.rubi1128r144.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_8.rubi1128r144, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c ^ 2 + a * d ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1128r144_holdsF_real : Rubi.Section1_1_2_8.rubi1128r144.HoldsF .real :=
  rubi1128r144_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1128r144_holdsF_complex : Rubi.Section1_1_2_8.rubi1128r144.HoldsF .complex :=
  rubi1128r144_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.1.2.8 #165: rewriting as the same integral. -/
private theorem rubi1128r165_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_8.rubi1128r165.conditions
      Rubi.Section1_1_2_8.rubi1128r165.body Rubi.Section1_1_2_8.rubi1128r165.result
      Rubi.Section1_1_2_8.rubi1128r165.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_8.rubi1128r165, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1128r165_holdsF_real : Rubi.Section1_1_2_8.rubi1128r165.HoldsF .real :=
  rubi1128r165_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1128r165_holdsF_complex : Rubi.Section1_1_2_8.rubi1128r165.HoldsF .complex :=
  rubi1128r165_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.8 #167: rewriting as another integral. -/
private theorem rubi1128r167_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_8.rubi1128r167.conditions
      Rubi.Section1_1_2_8.rubi1128r167.body Rubi.Section1_1_2_8.rubi1128r167.result
      Rubi.Section1_1_2_8.rubi1128r167.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_8.rubi1128r167, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * t ^ 2) p = W1 at *
  generalize P.pow (c + d * t) n = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp

theorem rubi1128r167_holdsF_real : Rubi.Section1_1_2_8.rubi1128r167.HoldsF .real :=
  rubi1128r167_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1128r167_holdsF_complex : Rubi.Section1_1_2_8.rubi1128r167.HoldsF .complex :=
  rubi1128r167_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.8 #188: rewriting as the same integral. -/
private theorem rubi1128r188_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_8.rubi1128r188.conditions
      Rubi.Section1_1_2_8.rubi1128r188.body Rubi.Section1_1_2_8.rubi1128r188.result
      Rubi.Section1_1_2_8.rubi1128r188.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_1_2_8.rubi1128r188, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1128r188_holdsF_real : Rubi.Section1_1_2_8.rubi1128r188.HoldsF .real :=
  rubi1128r188_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1128r188_holdsF_complex : Rubi.Section1_1_2_8.rubi1128r188.HoldsF .complex :=
  rubi1128r188_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #96: rewriting as the same integral. -/
private theorem rubi1129r96_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_9.rubi1129r96.conditions
      Rubi.Section1_1_2_9.rubi1129r96.body Rubi.Section1_1_2_9.rubi1129r96.result
      Rubi.Section1_1_2_9.rubi1129r96.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_9.rubi1129r96, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1129r96_holdsF_real : Rubi.Section1_1_2_9.rubi1129r96.HoldsF .real :=
  rubi1129r96_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1129r96_holdsF_complex : Rubi.Section1_1_2_9.rubi1129r96.HoldsF .complex :=
  rubi1129r96_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #101: rewriting as the same integral. -/
private theorem rubi1129r101_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_9.rubi1129r101.conditions
      Rubi.Section1_1_2_9.rubi1129r101.body Rubi.Section1_1_2_9.rubi1129r101.result
      Rubi.Section1_1_2_9.rubi1129r101.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_9.rubi1129r101, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1129r101_holdsF_real : Rubi.Section1_1_2_9.rubi1129r101.HoldsF .real :=
  rubi1129r101_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1129r101_holdsF_complex : Rubi.Section1_1_2_9.rubi1129r101.HoldsF .complex :=
  rubi1129r101_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #106: rewriting as the same integral. -/
private theorem rubi1129r106_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_9.rubi1129r106.conditions
      Rubi.Section1_1_2_9.rubi1129r106.body Rubi.Section1_1_2_9.rubi1129r106.result
      Rubi.Section1_1_2_9.rubi1129r106.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_9.rubi1129r106, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1129r106_holdsF_real : Rubi.Section1_1_2_9.rubi1129r106.HoldsF .real :=
  rubi1129r106_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1129r106_holdsF_complex : Rubi.Section1_1_2_9.rubi1129r106.HoldsF .complex :=
  rubi1129r106_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #122: rewriting as another integral. -/
private theorem rubi1129r122_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_9.rubi1129r122.conditions
      Rubi.Section1_1_2_9.rubi1129r122.body Rubi.Section1_1_2_9.rubi1129r122.result
      Rubi.Section1_1_2_9.rubi1129r122.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_9.rubi1129r122, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1, -, -, -, -, -, -⟩ := hcs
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
  field_simp

theorem rubi1129r122_holdsF_real : Rubi.Section1_1_2_9.rubi1129r122.HoldsF .real :=
  rubi1129r122_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1129r122_holdsF_complex : Rubi.Section1_1_2_9.rubi1129r122.HoldsF .complex :=
  rubi1129r122_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.1.2.9 #146: rewriting as the same integral. -/
private theorem rubi1129r146_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_9.rubi1129r146.conditions
      Rubi.Section1_1_2_9.rubi1129r146.body Rubi.Section1_1_2_9.rubi1129r146.result
      Rubi.Section1_1_2_9.rubi1129r146.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_9.rubi1129r146, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1129r146_holdsF_real : Rubi.Section1_1_2_9.rubi1129r146.HoldsF .real :=
  rubi1129r146_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1129r146_holdsF_complex : Rubi.Section1_1_2_9.rubi1129r146.HoldsF .complex :=
  rubi1129r146_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #147: rewriting as another integral. -/
private theorem rubi1129r147_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_9.rubi1129r147.conditions
      Rubi.Section1_1_2_9.rubi1129r147.body Rubi.Section1_1_2_9.rubi1129r147.result
      Rubi.Section1_1_2_9.rubi1129r147.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_9.rubi1129r147, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hi1, ho1, hi2, ho2⟩ := hcs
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
  field_simp

theorem rubi1129r147_holdsF_real : Rubi.Section1_1_2_9.rubi1129r147.HoldsF .real :=
  rubi1129r147_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1129r147_holdsF_complex : Rubi.Section1_1_2_9.rubi1129r147.HoldsF .complex :=
  rubi1129r147_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #177: rewriting as the same integral. -/
private theorem rubi1129r177_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_9.rubi1129r177.conditions
      Rubi.Section1_1_2_9.rubi1129r177.body Rubi.Section1_1_2_9.rubi1129r177.result
      Rubi.Section1_1_2_9.rubi1129r177.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_2_9.rubi1129r177, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1129r177_holdsF_real : Rubi.Section1_1_2_9.rubi1129r177.HoldsF .real :=
  rubi1129r177_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1129r177_holdsF_complex : Rubi.Section1_1_2_9.rubi1129r177.HoldsF .complex :=
  rubi1129r177_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #180: rewriting as the same integral. -/
private theorem rubi1129r180_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_2_9.rubi1129r180.conditions
      Rubi.Section1_1_2_9.rubi1129r180.body Rubi.Section1_1_2_9.rubi1129r180.result
      Rubi.Section1_1_2_9.rubi1129r180.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_1_2_9.rubi1129r180, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi1129r180_holdsF_real : Rubi.Section1_1_2_9.rubi1129r180.HoldsF .real :=
  rubi1129r180_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1129r180_holdsF_complex : Rubi.Section1_1_2_9.rubi1129r180.HoldsF .complex :=
  rubi1129r180_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.1 #6: rewriting as the same integral. -/
private theorem rubi1131r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_1.rubi1131r6.conditions
      Rubi.Section1_1_3_1.rubi1131r6.body Rubi.Section1_1_3_1.rubi1131r6.result
      Rubi.Section1_1_3_1.rubi1131r6.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_1.rubi1131r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1131r6_holdsF_real : Rubi.Section1_1_3_1.rubi1131r6.HoldsF .real :=
  rubi1131r6_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1131r6_holdsF_complex : Rubi.Section1_1_3_1.rubi1131r6.HoldsF .complex :=
  rubi1131r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.1 #41: rewriting as the same integral. -/
private theorem rubi1131r41_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_1.rubi1131r41.conditions
      Rubi.Section1_1_3_1.rubi1131r41.body Rubi.Section1_1_3_1.rubi1131r41.result
      Rubi.Section1_1_3_1.rubi1131r41.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_1.rubi1131r41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1131r41_holdsF_real : Rubi.Section1_1_3_1.rubi1131r41.HoldsF .real :=
  rubi1131r41_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1131r41_holdsF_complex : Rubi.Section1_1_3_1.rubi1131r41.HoldsF .complex :=
  rubi1131r41_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.3.1 #2: rewriting as another integral. -/
private theorem rubi1131r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" Rubi.Section1_1_3_1.rubi1131r2.conditions
      Rubi.Section1_1_3_1.rubi1131r2.body Rubi.Section1_1_3_1.rubi1131r2.result
      Rubi.Section1_1_3_1.rubi1131r2.integrals Rubi.Section1_1_3_1.rubi1131r2.substs := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_1.rubi1131r2, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, hn1, hri1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hrt := PowerAlg.root K al hba.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hba.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * x) p :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hba hbb h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi1131r2_holdsF_real : Rubi.Section1_1_3_1.rubi1131r2.HoldsF .real :=
  rubi1131r2_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rubi1131r2_holdsF_complex : Rubi.Section1_1_3_1.rubi1131r2.HoldsF .complex :=
  rubi1131r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

omit [CharZero 𝕜] in
/-- 1.1.3.2 #12: rewriting as the same integral. -/
private theorem rubi1132r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_2.rubi1132r12.conditions
      Rubi.Section1_1_3_2.rubi1132r12.body Rubi.Section1_1_3_2.rubi1132r12.result
      Rubi.Section1_1_3_2.rubi1132r12.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_2.rubi1132r12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1132r12_holdsF_real : Rubi.Section1_1_3_2.rubi1132r12.HoldsF .real :=
  rubi1132r12_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1132r12_holdsF_complex : Rubi.Section1_1_3_2.rubi1132r12.HoldsF .complex :=
  rubi1132r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.3.2 #35: raising `4⁻¹` by 1. -/
private theorem rubi1132r35_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_2.rubi1132r35.conditions
      Rubi.Section1_1_3_2.rubi1132r35.body Rubi.Section1_1_3_2.rubi1132r35.result
      Rubi.Section1_1_3_2.rubi1132r35.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_2.rubi1132r35, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_4 I, noInt_5_4 I, false_or] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 4) (5 * 4⁻¹) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 4) (5 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 4) (5 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_of_closed_neg_one hbb
    have := (PowerAlg.combo K al (1) (0) (1) (5 * 4⁻¹) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 4) 4⁻¹ = 0 ∨ P.powDefined
    (2 * P.pow (a + b * x ^ 4) (4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_of_closed_neg_one hbb
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_pow 3).fun_mul (((K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 4) hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul
    _).const_add _)).const_mul _).fun_inv (by grind))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 4) (5 * 4⁻¹) = P.pow (a + b * t ^ 4) (4⁻¹) * (a + b * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 4) (5 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 4) (4⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 4 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi1132r35_holdsF_real : Rubi.Section1_1_3_2.rubi1132r35.HoldsF .real :=
  rubi1132r35_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rubi1132r35_holdsF_complex : Rubi.Section1_1_3_2.rubi1132r35.HoldsF .complex :=
  rubi1132r35_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

/-- 1.1.3.2 #37: raising `4⁻¹` by 1. -/
private theorem rubi1132r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_2.rubi1132r37.conditions
      Rubi.Section1_1_3_2.rubi1132r37.body Rubi.Section1_1_3_2.rubi1132r37.result
      Rubi.Section1_1_3_2.rubi1132r37.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_2.rubi1132r37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_4 I, noInt_5_4 I, false_or] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 4) (5 * 4⁻¹) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 4) (5 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 4) (5 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have := (PowerAlg.combo K al (1) (0) (1) (5 * 4⁻¹) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬P.pow (a + b * x ^ 4) 4⁻¹ = 0 ∨ P.powDefined
    (x * P.pow (a + b * x ^ 4) (4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 4)
    hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_inv
    (by grind)).fun_neg).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 4) (5 * 4⁻¹) = P.pow (a + b * t ^ 4) (4⁻¹) * (a + b * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 4) (5 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 4) (4⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 4 = z1 at *
  have hbba_t : t ≠ 0 := by
    rintro rfl
    simp at hbba0
  field_simp
  subst hz1
  grind

theorem rubi1132r37_holdsF_real : Rubi.Section1_1_3_2.rubi1132r37.HoldsF .real :=
  rubi1132r37_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rubi1132r37_holdsF_complex : Rubi.Section1_1_3_2.rubi1132r37.HoldsF .complex :=
  rubi1132r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

/-- 1.1.3.2 #72: lowering `p` by 1. -/
private theorem rubi1132r72_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_2.rubi1132r72.conditions
      Rubi.Section1_1_3_2.rubi1132r72.body Rubi.Section1_1_3_2.rubi1132r72.result
      Rubi.Section1_1_3_2.rubi1132r72.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_2.rubi1132r72, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hn1, -⟩, ho1, hn2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n)
    hbc.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + (-1)) = P.pow (a + b * P.pow t n) p /
    (a + b * P.pow t n) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + (-1)) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow (c * t) (m + 1) = W3 at *
  generalize P.pow (c * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_c : c ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : m + n * p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi1132r72_holdsF_real : Rubi.Section1_1_3_2.rubi1132r72.HoldsF .real :=
  rubi1132r72_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1132r72_holdsF_complex : Rubi.Section1_1_3_2.rubi1132r72.HoldsF .complex :=
  rubi1132r72_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.3 #1: rewriting as the same integral. -/
private theorem rubi1133r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_3.rubi1133r1.conditions
      Rubi.Section1_1_3_3.rubi1133r1.body Rubi.Section1_1_3_3.rubi1133r1.result
      Rubi.Section1_1_3_3.rubi1133r1.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_3.rubi1133r1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1133r1_holdsF_real : Rubi.Section1_1_3_3.rubi1133r1.HoldsF .real :=
  rubi1133r1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1133r1_holdsF_complex : Rubi.Section1_1_3_3.rubi1133r1.HoldsF .complex :=
  rubi1133r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.3.3 #31: splitting into two integrals. -/
private theorem rubi1133r31_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_3.rubi1133r31.conditions
      Rubi.Section1_1_3_3.rubi1133r31.body Rubi.Section1_1_3_3.rubi1133r31.result
      Rubi.Section1_1_3_3.rubi1133r31.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_3.rubi1133r31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  simp only [noInt_3_4 I, noInt_4 I, false_or] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 4) (4⁻¹) :=
    hba.mono fun x h => (PowerAlg.combo K al (-1) (0) (1) (4⁻¹) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 4) (3 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 4) (3 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x ^ 4 = 0 ∨ P.powDefined (c + d * x ^ 4) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow (a + b * t ^ 4) (4⁻¹) = (P.pow (a + b * t ^ 4) (3 * 4⁻¹))⁻¹ * (a + b * t ^ 4) :=
    by
    have h := (PowerAlg.combo K al (-1) (0) (1) (4⁻¹) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 4) (3 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 4) (4⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 4 = z1 at *
  generalize hz4 : c + d * t ^ 4 = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi1133r31_holdsF_real : Rubi.Section1_1_3_3.rubi1133r31.HoldsF .real :=
  rubi1133r31_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rubi1133r31_holdsF_complex : Rubi.Section1_1_3_3.rubi1133r31.HoldsF .complex :=
  rubi1133r31_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

/-- 1.1.3.3 #32: splitting into two integrals. -/
private theorem rubi1133r32_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_3.rubi1133r32.conditions
      Rubi.Section1_1_3_3.rubi1133r32.body Rubi.Section1_1_3_3.rubi1133r32.result
      Rubi.Section1_1_3_3.rubi1133r32.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_3.rubi1133r32, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  simp only [noInt_2_3 I, noInt_3 I, false_or] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, he1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 3) (3⁻¹) :=
    hba.mono fun x h => (PowerAlg.combo K al (-1) (0) (1) (3⁻¹) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 3) (2 * 3⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 3) (2 * 3⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x ^ 3 = 0 ∨ P.powDefined (c + d * x ^ 3) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow (a + b * t ^ 3) (3⁻¹) = (P.pow (a + b * t ^ 3) (2 * 3⁻¹))⁻¹ * (a + b * t ^ 3) :=
    by
    have h := (PowerAlg.combo K al (-1) (0) (1) (3⁻¹) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 3) (2 * 3⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 3) (3⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 3 = z1 at *
  generalize hz4 : c + d * t ^ 3 = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi1133r32_holdsF_real : Rubi.Section1_1_3_3.rubi1133r32.HoldsF .real :=
  rubi1133r32_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rubi1133r32_holdsF_complex : Rubi.Section1_1_3_3.rubi1133r32.HoldsF .complex :=
  rubi1133r32_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

omit [CharZero 𝕜] in
/-- 1.1.3.3 #37: rewriting as the same integral. -/
private theorem rubi1133r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_3.rubi1133r37.conditions
      Rubi.Section1_1_3_3.rubi1133r37.body Rubi.Section1_1_3_3.rubi1133r37.result
      Rubi.Section1_1_3_3.rubi1133r37.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_3.rubi1133r37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1133r37_holdsF_real : Rubi.Section1_1_3_3.rubi1133r37.HoldsF .real :=
  rubi1133r37_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1133r37_holdsF_complex : Rubi.Section1_1_3_3.rubi1133r37.HoldsF .complex :=
  rubi1133r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.3 #50: rewriting as the same integral. -/
private theorem rubi1133r50_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_3.rubi1133r50.conditions
      Rubi.Section1_1_3_3.rubi1133r50.body Rubi.Section1_1_3_3.rubi1133r50.result
      Rubi.Section1_1_3_3.rubi1133r50.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_3.rubi1133r50, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1133r50_holdsF_real : Rubi.Section1_1_3_3.rubi1133r50.HoldsF .real :=
  rubi1133r50_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1133r50_holdsF_complex : Rubi.Section1_1_3_3.rubi1133r50.HoldsF .complex :=
  rubi1133r50_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.4 #13: rewriting as the same integral. -/
private theorem rubi1134r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_4.rubi1134r13.conditions
      Rubi.Section1_1_3_4.rubi1134r13.body Rubi.Section1_1_3_4.rubi1134r13.result
      Rubi.Section1_1_3_4.rubi1134r13.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_4.rubi1134r13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1134r13_holdsF_real : Rubi.Section1_1_3_4.rubi1134r13.HoldsF .real :=
  rubi1134r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1134r13_holdsF_complex : Rubi.Section1_1_3_4.rubi1134r13.HoldsF .complex :=
  rubi1134r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.3.4 #44: splitting into two integrals. -/
private theorem rubi1134r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_4.rubi1134r44.conditions
      Rubi.Section1_1_3_4.rubi1134r44.body Rubi.Section1_1_3_4.rubi1134r44.result
      Rubi.Section1_1_3_4.rubi1134r44.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_4.rubi1134r44, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, ho1, -, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hba.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n)) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * P.pow x (n) = 0 ∨ P.powDefined (a + b * P.pow x n) (-1) := by
    filter_upwards [hba, hbb, hbc, hbi] with x hba hbb hbc hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbi0 := K.ne_zero _ _ hbi
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * P.pow x (n) = 0 ∨ P.powDefined (c + d * P.pow x n) (-1) := by
    filter_upwards [hba, hbb, hbc, hbi] with x hba hbb hbc hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbi0 := K.ne_zero _ _ hbi
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp1 : P.pow (e * t) (m + (-n)) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  simp only [hmp]
  clear hba hbb hbc hbi hd1 h1 h2 hp1
  generalize P.pow (e * t) (m + (-n)) = W1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  generalize P.pow e n = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * W3 = z4 at *
  generalize hz5 : c + d * W3 = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz4 hz5
  grind

theorem rubi1134r44_holdsF_real : Rubi.Section1_1_3_4.rubi1134r44.HoldsF .real :=
  rubi1134r44_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rubi1134r44_holdsF_complex : Rubi.Section1_1_3_4.rubi1134r44.HoldsF .complex :=
  rubi1134r44_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.4 #64: rewriting as the same integral. -/
private theorem rubi1134r64_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_4.rubi1134r64.conditions
      Rubi.Section1_1_3_4.rubi1134r64.body Rubi.Section1_1_3_4.rubi1134r64.result
      Rubi.Section1_1_3_4.rubi1134r64.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_4.rubi1134r64, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi1134r64_holdsF_real : Rubi.Section1_1_3_4.rubi1134r64.HoldsF .real :=
  rubi1134r64_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1134r64_holdsF_complex : Rubi.Section1_1_3_4.rubi1134r64.HoldsF .complex :=
  rubi1134r64_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.5 #1: rewriting as the same integral. -/
private theorem rubi1135r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_5.rubi1135r1.conditions
      Rubi.Section1_1_3_5.rubi1135r1.body Rubi.Section1_1_3_5.rubi1135r1.result
      Rubi.Section1_1_3_5.rubi1135r1.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_5.rubi1135r1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1135r1_holdsF_real : Rubi.Section1_1_3_5.rubi1135r1.HoldsF .real :=
  rubi1135r1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r1_holdsF_complex : Rubi.Section1_1_3_5.rubi1135r1.HoldsF .complex :=
  rubi1135r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.5 #39: rewriting as the same integral. -/
private theorem rubi1135r39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_5.rubi1135r39.conditions
      Rubi.Section1_1_3_5.rubi1135r39.body Rubi.Section1_1_3_5.rubi1135r39.result
      Rubi.Section1_1_3_5.rubi1135r39.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_1_3_5.rubi1135r39, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1135r39_holdsF_real : Rubi.Section1_1_3_5.rubi1135r39.HoldsF .real :=
  rubi1135r39_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r39_holdsF_complex : Rubi.Section1_1_3_5.rubi1135r39.HoldsF .complex :=
  rubi1135r39_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.6 #4: rewriting as the same integral. -/
private theorem rubi1136r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_6.rubi1136r4.conditions
      Rubi.Section1_1_3_6.rubi1136r4.body Rubi.Section1_1_3_6.rubi1136r4.result
      Rubi.Section1_1_3_6.rubi1136r4.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_6.rubi1136r4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1136r4_holdsF_real : Rubi.Section1_1_3_6.rubi1136r4.HoldsF .real :=
  rubi1136r4_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1136r4_holdsF_complex : Rubi.Section1_1_3_6.rubi1136r4.HoldsF .complex :=
  rubi1136r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.6 #16: rewriting as the same integral. -/
private theorem rubi1136r16_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_6.rubi1136r16.conditions
      Rubi.Section1_1_3_6.rubi1136r16.body Rubi.Section1_1_3_6.rubi1136r16.result
      Rubi.Section1_1_3_6.rubi1136r16.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_3_6.rubi1136r16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1136r16_holdsF_real : Rubi.Section1_1_3_6.rubi1136r16.HoldsF .real :=
  rubi1136r16_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1136r16_holdsF_complex : Rubi.Section1_1_3_6.rubi1136r16.HoldsF .complex :=
  rubi1136r16_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.6 #27: rewriting as the same integral. -/
private theorem rubi1136r27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_6.rubi1136r27.conditions
      Rubi.Section1_1_3_6.rubi1136r27.body Rubi.Section1_1_3_6.rubi1136r27.result
      Rubi.Section1_1_3_6.rubi1136r27.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_1_3_6.rubi1136r27, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1136r27_holdsF_real : Rubi.Section1_1_3_6.rubi1136r27.HoldsF .real :=
  rubi1136r27_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1136r27_holdsF_complex : Rubi.Section1_1_3_6.rubi1136r27.HoldsF .complex :=
  rubi1136r27_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.6 #33: rewriting as the same integral. -/
private theorem rubi1136r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_3_6.rubi1136r33.conditions
      Rubi.Section1_1_3_6.rubi1136r33.body Rubi.Section1_1_3_6.rubi1136r33.result
      Rubi.Section1_1_3_6.rubi1136r33.integrals := by
  intro env _ t hF
  simp [Rubi.Section1_1_3_6.rubi1136r33, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi1136r33_holdsF_real : Rubi.Section1_1_3_6.rubi1136r33.HoldsF .real :=
  rubi1136r33_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1136r33_holdsF_complex : Rubi.Section1_1_3_6.rubi1136r33.HoldsF .complex :=
  rubi1136r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.4.1 #4: lowering `p` by 1. -/
private theorem rubi1141r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_4_1.rubi1141r4.conditions
      Rubi.Section1_1_4_1.rubi1141r4.body Rubi.Section1_1_4_1.rubi1141r4.result
      Rubi.Section1_1_4_1.rubi1141r4.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_4_1.rubi1141r4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "j" = j, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, ho1, ho2, ho3, ho4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have ho4n := oc.ne _ _ ho4
  have ho41n := oc.ne _ _ (oc.trans _ _ _ ho4 ho1)
  have ho43n := oc.ne _ _ (oc.trans _ _ _ ho4 ho3)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x j + b * P.pow x n) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬j * p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a * P.pow v j + b * P.pow v n) hbc.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_add ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t j + b * P.pow t n) (p + (-1)) = P.pow
    (a * P.pow t j + b * P.pow t n) p / (a * P.pow t j + b * P.pow t n) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  generalize P.pow (a * P.pow t j + b * P.pow t n) (p + (-1)) = W1 at *
  generalize P.pow (a * P.pow t j + b * P.pow t n) p = W2 at *
  generalize P.pow t j = W3 at *
  generalize P.pow t n = W4 at *
  generalize hz3 : a * W3 + b * W4 = z3 at *
  generalize hw1 : j * p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi1141r4_holdsF_real : Rubi.Section1_1_4_1.rubi1141r4.HoldsF .real :=
  rubi1141r4_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1141r4_holdsF_complex : Rubi.Section1_1_4_1.rubi1141r4.HoldsF .complex :=
  rubi1141r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.4.1 #5: lowering `p` by 1. -/
private theorem rubi1141r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_4_1.rubi1141r5.conditions
      Rubi.Section1_1_4_1.rubi1141r5.body Rubi.Section1_1_4_1.rubi1141r5.result
      Rubi.Section1_1_4_1.rubi1141r5.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_4_1.rubi1141r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "j" = j, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, ho1, ho2, ho3, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x j + b * P.pow x n) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a * P.pow v j + b * P.pow v n) hbc.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_add ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t j + b * P.pow t n) (p + (-1)) = P.pow
    (a * P.pow t j + b * P.pow t n) p / (a * P.pow t j + b * P.pow t n) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  generalize P.pow (a * P.pow t j + b * P.pow t n) (p + (-1)) = W1 at *
  generalize P.pow (a * P.pow t j + b * P.pow t n) p = W2 at *
  generalize P.pow t j = W3 at *
  generalize P.pow t n = W4 at *
  generalize hz3 : a * W3 + b * W4 = z3 at *
  generalize hw1 : n * p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi1141r5_holdsF_real : Rubi.Section1_1_4_1.rubi1141r5.HoldsF .real :=
  rubi1141r5_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1141r5_holdsF_complex : Rubi.Section1_1_4_1.rubi1141r5.HoldsF .complex :=
  rubi1141r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.1.4.1 #8: lowering `p` by 1. -/
private theorem rubi1141r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_1_4_1.rubi1141r8.conditions
      Rubi.Section1_1_4_1.rubi1141r8.body Rubi.Section1_1_4_1.rubi1141r8.result
      Rubi.Section1_1_4_1.rubi1141r8.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_1_4_1.rubi1141r8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "j" = j, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x j + b * P.pow x n) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p = 0 := by grind
  have hg2 : ¬n + -j = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a * P.pow v j + b * P.pow v n) hbc.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_add ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t j + b * P.pow t n) (p + (-1)) = P.pow
    (a * P.pow t j + b * P.pow t n) p / (a * P.pow t j + b * P.pow t n) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  generalize P.pow (a * P.pow t j + b * P.pow t n) (p + (-1)) = W1 at *
  generalize P.pow (a * P.pow t j + b * P.pow t n) p = W2 at *
  generalize P.pow t j = W3 at *
  generalize P.pow t n = W4 at *
  generalize hz3 : a * W3 + b * W4 = z3 at *
  generalize hw1 : n + -j = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi1141r8_holdsF_real : Rubi.Section1_1_4_1.rubi1141r8.HoldsF .real :=
  rubi1141r8_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1141r8_holdsF_complex : Rubi.Section1_1_4_1.rubi1141r8.HoldsF .complex :=
  rubi1141r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.1 #13: rewriting as the same integral. -/
private theorem r1211c13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_1.r1211c13.conditions
      Rubi.Section1_2_1_1.r1211c13.body Rubi.Section1_2_1_1.r1211c13.result
      Rubi.Section1_2_1_1.r1211c13.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_1.r1211c13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem r1211c13_holdsF_real : Rubi.Section1_2_1_1.r1211c13.HoldsF .real :=
  r1211c13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1211c13_holdsF_complex : Rubi.Section1_2_1_1.r1211c13.HoldsF .complex :=
  r1211c13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.1.1 #6: closed form. -/
private theorem rubi1211r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) :
    AntiderivHoldsUnderF I P "x" Rubi.Section1_2_1_1.rubi1211r6.conditions
      Rubi.Section1_2_1_1.rubi1211r6.body Rubi.Section1_2_1_1.rubi1211r6.result := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_1.rubi1211r6, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_3_2 I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hn1 := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬b ^ 2 + -(4 * a * c) = 0 ∧ ¬I.root (a + b * x + c * x ^ 2) 2 = 0 ∨
    P.powDefined ((b ^ 2 + (-(4 * a * c))) * I.root (a + b * x + c * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hbb0 := K.ne_of_closed_neg_one hbb
    have hbc0 := K.ne_of_closed_neg_one hbc
    have hbc1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => hbc0 (by rw [h]; simp)
    exact Or.inl (by grind)
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).fun_mul
    (((chain (f := fun v => a + b * v + c * v ^ 2) (ic.root _ hba.self_of_nhds hbb0)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).const_mul _).fun_inv
    (by grind))).fun_neg).congr_deriv ?_
  clear hba hbb hbc
  generalize I.root (a + b * t + c * t ^ 2) 2 = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  have hbc_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi1211r6_holdsF_real : Rubi.Section1_2_1_1.rubi1211r6.HoldsF .real :=
  rubi1211r6_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real

theorem rubi1211r6_holdsF_complex : Rubi.Section1_2_1_1.rubi1211r6.HoldsF .complex :=
  rubi1211r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex

end OSR.Rubi.Section1StatedLinear
