module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Section1StatedVariantsB
public import OSR.Rubi.Stated.Section1_1_2_6
public import OSR.Rubi.Stated.Section1_1_2_7
public import OSR.Rubi.Stated.Section1_1_2_8
public import OSR.Rubi.Stated.Section1_1_2_9
public import OSR.Rubi.Stated.Section1_1_3_1
public import OSR.Rubi.Stated.Section1_1_3_2
public import OSR.Rubi.Stated.Section1_1_3_3
public import OSR.Rubi.Stated.Section1_2_1_1

@[expose] public section

/-! # Proofs of the rules in `OSR/Rubi/Section1StatedVariantsB.lean`

Proofs under `fractional_powers/1` of strengthened variants of mechanically stated rules. -/

namespace OSR.Rubi.Section1StatedVariantProofsB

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

variable [CharZero 𝕜]

/-- 1.1.2.6 #11: raising `m` by 2. -/
private theorem rubi1126r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1126r11Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1126r11Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1126r11Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1126r11Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1126r11Nondeg, Rubi.Section1_1_2_6.rubi1126r11, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => g * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v ^ 2) hd4.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (q + 1) = P.pow (c + d * t ^ 2) q * (c + d * t ^ 2) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (g * t) (m + 1) = P.pow (g * t) m * (g * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (g * t) (m + 2) = P.pow (g * t) m * (g * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) q = W4 at *
  generalize P.pow (g * t) (m + 1) = W5 at *
  generalize P.pow (g * t) (m + 2) = W6 at *
  generalize P.pow (g * t) m = W7 at *
  have hba_g : g ≠ 0 := by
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

theorem rubi1126r11Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1126r11Nondeg.HoldsF .real
  :=
  rubi1126r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1126r11Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1126r11Nondeg.HoldsF
  .complex :=
  rubi1126r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

/-- 1.1.2.7 #21: raising `n` by 1. -/
private theorem rubi1127r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1127r21Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1127r21Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1127r21Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1127r21Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1127r21Nondeg, Rubi.Section1_1_2_7.rubi1127r21, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hi1, ho1, -, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hba.self_of_nhds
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
  generalize hw1 : n + p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi1127r21Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1127r21Nondeg.HoldsF .real
  :=
  rubi1127r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1127r21Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1127r21Nondeg.HoldsF
  .complex :=
  rubi1127r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.1.2.7 #49: lowering `n` by 1 and raising `p` by 1. -/
private theorem rubi1127r49Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1127r49Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1127r49Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1127r49Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1127r49Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1127r49Nondeg, Rubi.Section1_1_2_7.rubi1127r49, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => c + d * v)
    hba.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_shift hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi1127r49Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1127r49Nondeg.HoldsF .real
  :=
  rubi1127r49Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1127r49Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1127r49Nondeg.HoldsF
  .complex :=
  rubi1127r49Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

/-- 1.1.2.8 #90: raising `m` by 1. -/
private theorem rubi1128r90Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1128r90Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1128r90Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1128r90Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1128r90Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1128r90Nondeg, Rubi.Section1_1_2_8.rubi1128r90, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, ho1, ho2, he1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi1128r90Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1128r90Nondeg.HoldsF .real
  :=
  rubi1128r90Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1128r90Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1128r90Nondeg.HoldsF
  .complex :=
  rubi1128r90Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.1.2.8 #29: lowering `m` by 1 and raising `p` by 1. -/
private theorem rubi1128r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1128r29Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1128r29Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1128r29Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1128r29Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1128r29Nondeg, Rubi.Section1_1_2_8.rubi1128r29, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add
    _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + (-1)) = P.pow (e * t) m / (e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi1128r29Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1128r29Nondeg.HoldsF .real
  :=
  rubi1128r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1128r29Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1128r29Nondeg.HoldsF
  .complex :=
  rubi1128r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

/-- 1.1.2.8 #103: lowering `m` by 1 and raising `p` by 1. -/
private theorem rubi1128r103Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1128r103Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1128r103Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1128r103Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1128r103Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1128r103Nondeg, Rubi.Section1_1_2_8.rubi1128r103, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add
    _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + (-1)) = P.pow (e * t) m / (e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi1128r103Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1128r103Nondeg.HoldsF
  .real :=
  rubi1128r103Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1128r103Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1128r103Nondeg.HoldsF
  .complex :=
  rubi1128r103Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    complex_ord

/-- 1.1.2.8 #106: raising `m` by 1. -/
private theorem rubi1128r106Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1128r106Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1128r106Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1128r106Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1128r106Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1128r106Nondeg, Rubi.Section1_1_2_8.rubi1128r106, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi1128r106Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1128r106Nondeg.HoldsF
  .real :=
  rubi1128r106Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1128r106Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1128r106Nondeg.HoldsF
  .complex :=
  rubi1128r106Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

/-- 1.1.2.8 #122: raising `n` by 1. -/
private theorem rubi1128r122Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1128r122Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1128r122Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1128r122Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1128r122Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1128r122Nondeg, Rubi.Section1_1_2_8.rubi1128r122, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, -, -, -, -, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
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
  generalize hw1 : n + p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi1128r122Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1128r122Nondeg.HoldsF
  .real :=
  rubi1128r122Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1128r122Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1128r122Nondeg.HoldsF
  .complex :=
  rubi1128r122Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.8 #139: raising `n` by 2 and lowering `p` by 1. -/
private theorem rubi1128r139Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1128r139Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1128r139Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1128r139Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1128r139Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1128r139Nondeg, Rubi.Section1_1_2_8.rubi1128r139, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hl1, ho2, -, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hl1 := ord2.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (c + d * t) (n + 2) = P.pow (c + d * t) n * (c + d * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (c + d * t) (n + 2) = W3 at *
  generalize P.pow (a + b * t ^ 2) p = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c ^ 2 + a * d ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi1128r139Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1128r139Nondeg.HoldsF
  .real :=
  rubi1128r139Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ordb

theorem rubi1128r139Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1128r139Nondeg.HoldsF
  .complex :=
  rubi1128r139Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    complex_ordb

/-- 1.1.2.8 #141: lowering `p` by 1. -/
private theorem rubi1128r141Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1128r141Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1128r141Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1128r141Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1128r141Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1128r141Nondeg, Rubi.Section1_1_2_8.rubi1128r141, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, -, -, -, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : n + 2 * p + 1 = w1 at *
  generalize hw2 : n + 2 * p + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1128r141Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1128r141Nondeg.HoldsF
  .real :=
  rubi1128r141Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1128r141Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1128r141Nondeg.HoldsF
  .complex :=
  rubi1128r141Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.1.2.9 #116: rewriting as another integral. -/
private theorem rubi1129r116Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1129r116Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1129r116Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1129r116Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1129r116Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1129r116Nondeg, Rubi.Section1_1_2_9.rubi1129r116, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const
    _)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 2) p = W2 at *
  generalize hz1 : a + c * t ^ 2 = z1 at *
  generalize hw1 : 2 * p + 3 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi1129r116Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1129r116Nondeg.HoldsF
  .real :=
  rubi1129r116Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1129r116Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1129r116Nondeg.HoldsF
  .complex :=
  rubi1129r116Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.1.2.9 #117: lowering `m` by 1 and raising `p` by 1. -/
private theorem rubi1129r117Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1129r117Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1129r117Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1129r117Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1129r117Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1129r117Nondeg, Rubi.Section1_1_2_9.rubi1129r117, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi1129r117Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1129r117Nondeg.HoldsF
  .real :=
  rubi1129r117Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1129r117Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1129r117Nondeg.HoldsF
  .complex :=
  rubi1129r117Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

/-- 1.1.2.9 #119: raising `m` by 2 and lowering `p` by 1. -/
private theorem rubi1129r119Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1129r119Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1129r119Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1129r119Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1129r119Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1129r119Nondeg, Rubi.Section1_1_2_9.rubi1129r119, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hl1, ho2, -, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hl1 := ord2.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬m + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + (-1)) = P.pow (a + c * t ^ 2) p / (a + c * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + c * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (d + e * t) (m + 2) = W3 at *
  generalize P.pow (a + c * t ^ 2) p = W4 at *
  generalize P.pow (d + e * t) m = W5 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  generalize hw3 : m + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi1129r119Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1129r119Nondeg.HoldsF
  .real :=
  rubi1129r119Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ordb

theorem rubi1129r119Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1129r119Nondeg.HoldsF
  .complex :=
  rubi1129r119Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    complex_ordb

/-- 1.1.2.9 #128: raising `m` by 1. -/
private theorem rubi1129r128Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1129r128Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1129r128Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1129r128Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1129r128Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1129r128Nondeg, Rubi.Section1_1_2_9.rubi1129r128, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2⟩ := hcs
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

theorem rubi1129r128Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1129r128Nondeg.HoldsF
  .real :=
  rubi1129r128Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1129r128Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1129r128Nondeg.HoldsF
  .complex :=
  rubi1129r128Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #155: splitting into two integrals. -/
private theorem rubi1129r155Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1129r155Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1129r155Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1129r155Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1129r155Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1129r155Nondeg, Rubi.Section1_1_2_9.rubi1129r155, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (a + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  field_simp
  subst hz1 hz2
  grind

theorem rubi1129r155Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1129r155Nondeg.HoldsF
  .real :=
  rubi1129r155Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1129r155Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1129r155Nondeg.HoldsF
  .complex :=
  rubi1129r155Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.3.2 #13: rewriting as another integral. -/
private theorem rubi1132r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1132r13Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1132r13Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1132r13Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1132r13Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1132r13Nondeg, Rubi.Section1_1_3_2.rubi1132r13, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hn1, -⟩, ⟨hn2, ho1⟩, hn3, hn4⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => v) hd2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n) hd3.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + n) = W4 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz3 : a + b * W6 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi1132r13Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1132r13Nondeg.HoldsF .real
  :=
  rubi1132r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rubi1132r13Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1132r13Nondeg.HoldsF
  .complex :=
  rubi1132r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

/-- 1.1.3.2 #15: raising `p` by 1. -/
private theorem rubi1132r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1132r15Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1132r15Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1132r15Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1132r15Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1132r15Nondeg, Rubi.Section1_1_3_2.rubi1132r15, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hn1, -⟩, ⟨hn2, ho1⟩, hn3, hn4⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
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
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi1132r15Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1132r15Nondeg.HoldsF .real
  :=
  rubi1132r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1132r15Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1132r15Nondeg.HoldsF
  .complex :=
  rubi1132r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.1.3.2 #76: raising `p` by 1. -/
private theorem rubi1132r76Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1132r76Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1132r76Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1132r76Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1132r76Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1132r76Nondeg, Rubi.Section1_1_3_2.rubi1132r76, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hn1, -⟩, hl1, hn2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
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
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi1132r76Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1132r76Nondeg.HoldsF .real
  :=
  rubi1132r76Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1132r76Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1132r76Nondeg.HoldsF
  .complex :=
  rubi1132r76Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 1.1.3.3 #18: rewriting as another integral. -/
private theorem r1133c18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.r1133c18Nondeg.conditions
      Rubi.Section1StatedVariantsB.r1133c18Nondeg.body
        Rubi.Section1StatedVariantsB.r1133c18Nondeg.result
      Rubi.Section1StatedVariantsB.r1133c18Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.r1133c18Nondeg, Rubi.Section1_1_3_3.r1133c18, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * P.pow v n) hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz2 : a + b * W3 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : n * (p + 1) + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem r1133c18Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.r1133c18Nondeg.HoldsF .real :=
  r1133c18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1133c18Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.r1133c18Nondeg.HoldsF .complex
  :=
  r1133c18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.1 #17: raising `p` by 1. -/
private theorem r1211c17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.r1211c17Nondeg.conditions
      Rubi.Section1StatedVariantsB.r1211c17Nondeg.body
        Rubi.Section1StatedVariantsB.r1211c17Nondeg.result
      Rubi.Section1StatedVariantsB.r1211c17Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.r1211c17Nondeg, Rubi.Section1_2_1_1.r1211c17, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hl1, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem r1211c17Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.r1211c17Nondeg.HoldsF .real :=
  r1211c17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem r1211c17Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.r1211c17Nondeg.HoldsF .complex
  :=
  r1211c17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

/-- 1.1.2.7 #18: rewriting as another integral. -/
private theorem rubi1127r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1127r18Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1127r18Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1127r18Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1127r18Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1127r18Nondeg, Rubi.Section1_1_2_7.rubi1127r18, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi1127r18Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1127r18Nondeg.HoldsF .real
  :=
  rubi1127r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1127r18Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1127r18Nondeg.HoldsF
  .complex :=
  rubi1127r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.1.2.7 #20: lowering `n` by 1. -/
private theorem rubi1127r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1127r20Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1127r20Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1127r20Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1127r20Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1127r20Nondeg, Rubi.Section1_1_2_7.rubi1127r20, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_shift hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : n + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi1127r20Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1127r20Nondeg.HoldsF .real
  :=
  rubi1127r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1127r20Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1127r20Nondeg.HoldsF
  .complex :=
  rubi1127r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.8 #94: raising `m` by 1. -/
private theorem rubi1128r94Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1128r94Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1128r94Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1128r94Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1128r94Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1128r94Nondeg, Rubi.Section1_1_2_8.rubi1128r94, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, hl1, ho1, hi2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi1128r94Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1128r94Nondeg.HoldsF .real
  :=
  rubi1128r94Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1128r94Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1128r94Nondeg.HoldsF
  .complex :=
  rubi1128r94Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    complex_ord

/-- 1.1.2.8 #98: raising `m` by 1. -/
private theorem rubi1128r98Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1128r98Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1128r98Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1128r98Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1128r98Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1128r98Nondeg, Rubi.Section1_1_2_8.rubi1128r98, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi1128r98Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1128r98Nondeg.HoldsF .real
  :=
  rubi1128r98Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1128r98Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1128r98Nondeg.HoldsF
  .complex :=
  rubi1128r98Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.8 #104: raising `p` by 1. -/
private theorem rubi1128r104Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1128r104Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1128r104Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1128r104Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1128r104Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1128r104Nondeg, Rubi.Section1_1_2_8.rubi1128r104, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_id' t).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi1128r104Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1128r104Nondeg.HoldsF
  .real :=
  rubi1128r104Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1128r104Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1128r104Nondeg.HoldsF
  .complex :=
  rubi1128r104Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    complex_ord

/-- 1.1.2.8 #130: raising `m` by 1. -/
private theorem rubi1128r130Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1128r130Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1128r130Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1128r130Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1128r130Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1128r130Nondeg, Rubi.Section1_1_2_8.rubi1128r130, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hl1, -, hn1, hn2⟩ := hcs
  have hv2 : p = -n := by linear_combination he2
  subst hv2
  clear he2
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (-n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (-n + 1) = P.pow (a + b * t ^ 2) (-n) * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_shift hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (-n + 1) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) (-n) = W3 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e * t) m = W6 at *
  generalize hz1 : c + d * t = z1 at *
  have hbb_e : e ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_t : t ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz3 : a + b * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi1128r130Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1128r130Nondeg.HoldsF
  .real :=
  rubi1128r130Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_ord

theorem rubi1128r130Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1128r130Nondeg.HoldsF
  .complex :=
  rubi1128r130Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_ord

/-- 1.1.2.8 #138: raising `n` by 1. -/
private theorem rubi1128r138Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1128r138Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1128r138Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1128r138Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1128r138Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1128r138Nondeg, Rubi.Section1_1_2_8.rubi1128r138, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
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
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1128r138Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1128r138Nondeg.HoldsF
  .real :=
  rubi1128r138Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1128r138Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1128r138Nondeg.HoldsF
  .complex :=
  rubi1128r138Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.8 #140: raising `n` by 1 and lowering `p` by 1. -/
private theorem rubi1128r140Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1128r140Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1128r140Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1128r140Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1128r140Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1128r140Nondeg, Rubi.Section1_1_2_8.rubi1128r140, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hl1, -, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : n + 2 * p + 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1128r140Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1128r140Nondeg.HoldsF
  .real :=
  rubi1128r140Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real real_ord

theorem rubi1128r140Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1128r140Nondeg.HoldsF
  .complex :=
  rubi1128r140Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    complex_ord

/-- 1.2.1.3 #31: raising `m` by 1. -/
private theorem rubi1213r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1213r31Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1213r31Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1213r31Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1213r31Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1213r31Nondeg, Rubi.Section1_1_2_9.rubi1213r31, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, -, -, -, -, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hba.self_of_nhds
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
  generalize hw1 : m + p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi1213r31Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1213r31Nondeg.HoldsF .real
  :=
  rubi1213r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r31Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1213r31Nondeg.HoldsF
  .complex :=
  rubi1213r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.9 #40: closed form. -/
private theorem rubi1129r40Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" Rubi.Section1StatedVariantsB.rubi1129r40Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1129r40Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1129r40Nondeg.result := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1129r40Nondeg, Rubi.Section1_1_2_9.rubi1129r40, CondF,
    DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, he2, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : c * d ^ 2 + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1129r40Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1129r40Nondeg.HoldsF .real
  :=
  rubi1129r40Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1129r40Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1129r40Nondeg.HoldsF
  .complex :=
  rubi1129r40Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.9 #118: raising `m` by 1. -/
private theorem rubi1129r118Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1129r118Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1129r118Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1129r118Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1129r118Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1129r118Nondeg, Rubi.Section1_1_2_9.rubi1129r118, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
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
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : c * d ^ 2 + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi1129r118Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1129r118Nondeg.HoldsF
  .real :=
  rubi1129r118Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1129r118Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1129r118Nondeg.HoldsF
  .complex :=
  rubi1129r118Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #126: lowering `m` by 1. -/
private theorem rubi1129r126Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1129r126Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1129r126Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1129r126Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1129r126Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1129r126Nondeg, Rubi.Section1_1_2_9.rubi1129r126, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hn1, -, -, -, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : m + 2 * p + 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi1129r126Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1129r126Nondeg.HoldsF
  .real :=
  rubi1129r126Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1129r126Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1129r126Nondeg.HoldsF
  .complex :=
  rubi1129r126Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.1.2.9 #164: lowering `m` by 3. -/
private theorem rubi1129r164Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1129r164Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1129r164Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1129r164Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1129r164Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1129r164Nondeg, Rubi.Section1_1_2_9.rubi1129r164, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, -, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq (-3) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => f + g * v) (ic.root _ hbb.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => a + c * v ^ 2) (ic.root _ hbc.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (d + e * t) (m + (-3)) = P.pow (d + e * t) m / (d + e * t) ^ 3 := by
    rw [K.pow_shift hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t) (m + (-2)) = W1 at *
  generalize P.pow (d + e * t) (m + (-3)) = W2 at *
  generalize I.root (a + c * t ^ 2) 2 = z1 at *
  generalize I.root (f + g * t) 2 = z2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : 2 * m + -1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi1129r164Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1129r164Nondeg.HoldsF
  .real :=
  rubi1129r164Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi1129r164Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1129r164Nondeg.HoldsF
  .complex :=
  rubi1129r164Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 1.1.3.1 #4: raising `p` by 1. -/
private theorem rubi1131r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section1StatedVariantsB.rubi1131r4Nondeg.conditions
      Rubi.Section1StatedVariantsB.rubi1131r4Nondeg.body
        Rubi.Section1StatedVariantsB.rubi1131r4Nondeg.result
      Rubi.Section1StatedVariantsB.rubi1131r4Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1StatedVariantsB.rubi1131r4Nondeg, Rubi.Section1_1_3_1.rubi1131r4, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hn1, -⟩, ⟨hn2, ho1⟩, hn3, hn4⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz2 : a + b * W3 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi1131r4Nondeg_holdsF_real : Rubi.Section1StatedVariantsB.rubi1131r4Nondeg.HoldsF .real :=
  rubi1131r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rubi1131r4Nondeg_holdsF_complex : Rubi.Section1StatedVariantsB.rubi1131r4Nondeg.HoldsF
  .complex :=
  rubi1131r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end OSR.Rubi.Section1StatedVariantProofsB
