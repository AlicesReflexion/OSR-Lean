module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Section2_3_6StatedVariants
public import OSR.Rubi.Stated.Section2_3
public import OSR.Rubi.Stated.Section6_7_7

@[expose] public section

/-! # Proofs of the rules in `OSR/Rubi/Section2_3_6StatedVariants.lean`

Proofs under `fractional_powers/1` of strengthened variants of mechanically stated rules. -/

namespace OSR.Rubi.Section2_3_6StatedVariantProofs

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem sech_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.fn .cosh u ≠ 0) :
    HasDerivAt (I.fn .sech) (-(I.fn .sinh u * (I.fn .cosh u ^ 2)⁻¹)) u := by
  have e : I.fn .sech = fun v => (I.fn .cosh v)⁻¹ := funext C.sech_eq
  rw [e]
  refine ((C.cosh u).fun_inv h).congr_deriv ?_
  field_simp

private theorem csch_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.fn .sinh u ≠ 0) :
    HasDerivAt (I.fn .csch) (-(I.fn .cosh u * (I.fn .sinh u ^ 2)⁻¹)) u := by
  have e : I.fn .csch = fun v => (I.fn .sinh v)⁻¹ := funext C.csch_eq
  rw [e]
  refine ((C.sinh u).fun_inv h).congr_deriv ?_
  field_simp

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
/-- 2.3 #25: splitting into two integrals. -/
private theorem rubi23r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3_6StatedVariants.rubi23r25Nondeg.conditions
      Rubi.Section2_3_6StatedVariants.rubi23r25Nondeg.body
        Rubi.Section2_3_6StatedVariants.rubi23r25Nondeg.result
      Rubi.Section2_3_6StatedVariants.rubi23r25Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section2_3_6StatedVariants.rubi23r25Nondeg, Rubi.Section2_3.rubi23r25, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_of_closed_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∧ ¬e + f * x = 0 ∨ P.powDefined
    ((c + d * x) * (e + f * x)) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hba0 := K.ne_of_closed_neg_one hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_of_closed_neg_one hbc
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  generalize P.pow F (a + b * (c + d * t)⁻¹) = W1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : d * e + -(c * f) = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi23r25Nondeg_holdsF_real : Rubi.Section2_3_6StatedVariants.rubi23r25Nondeg.HoldsF .real
  :=
  rubi23r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi23r25Nondeg_holdsF_complex : Rubi.Section2_3_6StatedVariants.rubi23r25Nondeg.HoldsF
  .complex :=
  rubi23r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #34: splitting into two integrals. -/
private theorem rubi23r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3_6StatedVariants.rubi23r34Nondeg.conditions
      Rubi.Section2_3_6StatedVariants.rubi23r34Nondeg.body
        Rubi.Section2_3_6StatedVariants.rubi23r34Nondeg.result
      Rubi.Section2_3_6StatedVariants.rubi23r34Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section2_3_6StatedVariants.rubi23r34Nondeg, Rubi.Section2_3.rubi23r34, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_of_closed_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∧ ¬g + h * x = 0 ∨ P.powDefined
    ((c + d * x) * (g + h * x)) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hba0 := K.ne_of_closed_neg_one hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_of_closed_neg_one hbc
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  generalize P.pow F (e + f * (a + b * t) * (c + d * t)⁻¹) = W1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : g + h * t = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : d * g + -(c * h) = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3
  grind

theorem rubi23r34Nondeg_holdsF_real : Rubi.Section2_3_6StatedVariants.rubi23r34Nondeg.HoldsF .real
  :=
  rubi23r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi23r34Nondeg_holdsF_complex : Rubi.Section2_3_6StatedVariants.rubi23r34Nondeg.HoldsF
  .complex :=
  rubi23r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 6.7.7 #8: raising `n` by 2. -/
private theorem rubi677r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3_6StatedVariants.rubi677r8Nondeg.conditions
      Rubi.Section2_3_6StatedVariants.rubi677r8Nondeg.body
        Rubi.Section2_3_6StatedVariants.rubi677r8Nondeg.result
      Rubi.Section2_3_6StatedVariants.rubi677r8Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section2_3_6StatedVariants.rubi677r8Nondeg, Rubi.Section6_7_7.rubi677r8, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d + e * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d + e * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (chain (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (d + e * t)) (n + 2) = P.pow (I.fn Op1.cosh (d + e * t)) n *
    (I.fn Op1.cosh (d + e * t)) ^ 2 :=
    K.pow_shift hbc0 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.cosh (d + e * t)) (n + 1) = P.pow (I.fn Op1.cosh (d + e * t)) n *
    (I.fn Op1.cosh (d + e * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn Op1.cosh (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.fn Op1.cosh (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.fn Op1.cosh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * (n + 2) ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  generalize hw2 : n + 1 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rubi677r8Nondeg_holdsF_real : Rubi.Section2_3_6StatedVariants.rubi677r8Nondeg.HoldsF .real
  :=
  rubi677r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    real_ord

theorem rubi677r8Nondeg_holdsF_complex : Rubi.Section2_3_6StatedVariants.rubi677r8Nondeg.HoldsF
  .complex :=
  rubi677r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 6.7.7 #15: closed form. -/
private theorem rubi677r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" Rubi.Section2_3_6StatedVariants.rubi677r15Nondeg.conditions
      Rubi.Section2_3_6StatedVariants.rubi677r15Nondeg.body
        Rubi.Section2_3_6StatedVariants.rubi677r15Nondeg.result := by
  intro env hcs t hF
  simp [Rubi.Section2_3_6StatedVariants.rubi677r15Nondeg, Rubi.Section6_7_7.rubi677r15, CondF,
    DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sech_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sech (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sech (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sech (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (sech_d fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sech (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (sech_d fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (chain (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sech (d + e * t)) (n + (-2)) = P.pow (I.fn Op1.sech (d + e * t)) n /
    (I.fn Op1.sech (d + e * t)) ^ 2 := by
    rw [K.pow_shift hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn Op1.sech (d + e * t)) (n + (-1)) = P.pow (I.fn Op1.sech (d + e * t)) n /
    (I.fn Op1.sech (d + e * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  simp only [fc.sech_eq] at *
  generalize P.pow ((I.fn Op1.cosh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn Op1.cosh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn Op1.cosh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi677r15Nondeg_holdsF_real : Rubi.Section2_3_6StatedVariants.rubi677r15Nondeg.HoldsF
  .real :=
  rubi677r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rubi677r15Nondeg_holdsF_complex : Rubi.Section2_3_6StatedVariants.rubi677r15Nondeg.HoldsF
  .complex :=
  rubi677r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

/-- 6.7.7 #16: closed form. -/
private theorem rubi677r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" Rubi.Section2_3_6StatedVariants.rubi677r16Nondeg.conditions
      Rubi.Section2_3_6StatedVariants.rubi677r16Nondeg.body
        Rubi.Section2_3_6StatedVariants.rubi677r16Nondeg.result := by
  intro env hcs t hF
  simp [Rubi.Section2_3_6StatedVariants.rubi677r16Nondeg, Rubi.Section6_7_7.rubi677r16, CondF,
    DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csch_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csch (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csch (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csch (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (csch_d fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csch (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (csch_d fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (chain (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.csch (d + e * t)) (n + (-2)) = P.pow (I.fn Op1.csch (d + e * t)) n /
    (I.fn Op1.csch (d + e * t)) ^ 2 := by
    rw [K.pow_shift hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn Op1.csch (d + e * t)) (n + (-1)) = P.pow (I.fn Op1.csch (d + e * t)) n /
    (I.fn Op1.csch (d + e * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  simp only [fc.csch_eq] at *
  generalize P.pow ((I.fn Op1.sinh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn Op1.sinh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn Op1.sinh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi677r16Nondeg_holdsF_real : Rubi.Section2_3_6StatedVariants.rubi677r16Nondeg.HoldsF
  .real :=
  rubi677r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rubi677r16Nondeg_holdsF_complex : Rubi.Section2_3_6StatedVariants.rubi677r16Nondeg.HoldsF
  .complex :=
  rubi677r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

/-- 6.7.7 #17: lowering `n` by 2. -/
private theorem rubi677r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3_6StatedVariants.rubi677r17Nondeg.conditions
      Rubi.Section2_3_6StatedVariants.rubi677r17Nondeg.body
        Rubi.Section2_3_6StatedVariants.rubi677r17Nondeg.result
      Rubi.Section2_3_6StatedVariants.rubi677r17Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section2_3_6StatedVariants.rubi677r17Nondeg, Rubi.Section6_7_7.rubi677r17, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sech_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sech (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sech (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sech (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (sech_d fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sech (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (sech_d fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (chain (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sech (d + e * t)) (n + (-2)) = P.pow (I.fn Op1.sech (d + e * t)) n /
    (I.fn Op1.sech (d + e * t)) ^ 2 := by
    rw [K.pow_shift hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn Op1.sech (d + e * t)) (n + (-1)) = P.pow (I.fn Op1.sech (d + e * t)) n /
    (I.fn Op1.sech (d + e * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.sech_eq] at *
  generalize P.pow ((I.fn Op1.cosh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn Op1.cosh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn Op1.cosh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : e ^ 2 * (n + -2) ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  generalize hw2 : n + -1 = w2 at *
  generalize hw3 : n + -2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rubi677r17Nondeg_holdsF_real : Rubi.Section2_3_6StatedVariants.rubi677r17Nondeg.HoldsF
  .real :=
  rubi677r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    real_ord

theorem rubi677r17Nondeg_holdsF_complex : Rubi.Section2_3_6StatedVariants.rubi677r17Nondeg.HoldsF
  .complex :=
  rubi677r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 6.7.7 #18: lowering `n` by 2. -/
private theorem rubi677r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section2_3_6StatedVariants.rubi677r18Nondeg.conditions
      Rubi.Section2_3_6StatedVariants.rubi677r18Nondeg.body
        Rubi.Section2_3_6StatedVariants.rubi677r18Nondeg.result
      Rubi.Section2_3_6StatedVariants.rubi677r18Nondeg.integrals := by
  intro env hcs t hF
  simp [Rubi.Section2_3_6StatedVariants.rubi677r18Nondeg, Rubi.Section6_7_7.rubi677r18, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csch_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csch (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csch (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csch (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (csch_d fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csch (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (csch_d fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (chain (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.csch (d + e * t)) (n + (-2)) = P.pow (I.fn Op1.csch (d + e * t)) n /
    (I.fn Op1.csch (d + e * t)) ^ 2 := by
    rw [K.pow_shift hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn Op1.csch (d + e * t)) (n + (-1)) = P.pow (I.fn Op1.csch (d + e * t)) n /
    (I.fn Op1.csch (d + e * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.csch_eq] at *
  generalize P.pow ((I.fn Op1.sinh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn Op1.sinh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn Op1.sinh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : e ^ 2 * (n + -2) ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  generalize hw2 : n + -1 = w2 at *
  generalize hw3 : n + -2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rubi677r18Nondeg_holdsF_real : Rubi.Section2_3_6StatedVariants.rubi677r18Nondeg.HoldsF
  .real :=
  rubi677r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    real_ord

theorem rubi677r18Nondeg_holdsF_complex : Rubi.Section2_3_6StatedVariants.rubi677r18Nondeg.HoldsF
  .complex :=
  rubi677r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

end OSR.Rubi.Section2_3_6StatedVariantProofs
