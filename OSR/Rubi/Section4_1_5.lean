module

public import OSR.FractionalPower.Functions
public import OSR.Handoff.Lp40Elementary
public import OSR.Handoff.SineTransfer
public import OSR.Handoff.SourceIsotropic
public import OSR.IntegrationNum1.Sine
public import OSR.IntegrationRec100
public import OSR.IntegrationRec130
public import OSR.IntegrationRec14
public import OSR.IntegrationRec173
public import OSR.IntegrationRec174
public import OSR.IntegrationRec175
public import OSR.IntegrationRec176
public import OSR.IntegrationRec177
public import OSR.IntegrationRec178
public import OSR.IntegrationRec192
public import OSR.IntegrationRec194
public import OSR.IntegrationRec195
public import OSR.IntegrationRec196
public import OSR.IntegrationRec3
public import OSR.IntegrationRec42
public import OSR.IntegrationRec5
public import OSR.IntegrationRec9

@[expose] public section

/-! # RUBI §§4.1.5 to 4.1.13: further sine rules

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. -/

namespace OSR.Rubi.Section4_1_5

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

/-- 4.1.13 #13: lowering `m` by 2. -/
private theorem rubi4113r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4113r13Nondeg.conditions
      IntegrationNum1.rubi4113r13Nondeg.body IntegrationNum1.rubi4113r13Nondeg.result
      IntegrationNum1.rubi4113r13Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4113r13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi4113r13Nondeg_holdsF_real : IntegrationNum1.rubi4113r13Nondeg.HoldsF .real :=
  rubi4113r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi4113r13Nondeg_holdsF_complex : IntegrationNum1.rubi4113r13Nondeg.HoldsF .complex :=
  rubi4113r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.13 #14: lowering `m` by 2. -/
private theorem rubi4113r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4113r14Nondeg.conditions
      IntegrationNum1.rubi4113r14Nondeg.body IntegrationNum1.rubi4113r14Nondeg.result
      IntegrationNum1.rubi4113r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4113r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.sin _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi4113r14Nondeg_holdsF_real : IntegrationNum1.rubi4113r14Nondeg.HoldsF .real :=
  rubi4113r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi4113r14Nondeg_holdsF_complex : IntegrationNum1.rubi4113r14Nondeg.HoldsF .complex :=
  rubi4113r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.13 #19: splitting into two integrals. -/
private theorem rubi4113r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4113r19Nondeg.conditions
      IntegrationNum1.rubi4113r19Nondeg.body IntegrationNum1.rubi4113r19Nondeg.result
      IntegrationNum1.rubi4113r19Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4113r19Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi4113r19Nondeg_holdsF_real : IntegrationNum1.rubi4113r19Nondeg.HoldsF .real :=
  rubi4113r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi4113r19Nondeg_holdsF_complex : IntegrationNum1.rubi4113r19Nondeg.HoldsF .complex :=
  rubi4113r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.13 #20: splitting into two integrals. -/
private theorem rubi4113r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4113r20Nondeg.conditions
      IntegrationNum1.rubi4113r20Nondeg.body IntegrationNum1.rubi4113r20Nondeg.result
      IntegrationNum1.rubi4113r20Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4113r20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.sin _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi4113r20Nondeg_holdsF_real : IntegrationNum1.rubi4113r20Nondeg.HoldsF .real :=
  rubi4113r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi4113r20Nondeg_holdsF_complex : IntegrationNum1.rubi4113r20Nondeg.HoldsF .complex :=
  rubi4113r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.13 #15: raising `m` by 2. -/
private theorem rubi4113r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4113r15Nondeg.conditions
      IntegrationNum1.rubi4113r15Nondeg.body IntegrationNum1.rubi4113r15Nondeg.result
      IntegrationNum1.rubi4113r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4113r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, ⟨hn1, hn2⟩, hn3, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.sin _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi4113r15Nondeg_holdsF_real : IntegrationNum1.rubi4113r15Nondeg.HoldsF .real :=
  rubi4113r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi4113r15Nondeg_holdsF_complex : IntegrationNum1.rubi4113r15Nondeg.HoldsF .complex :=
  rubi4113r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.13 #16: raising `m` by 2. -/
private theorem rubi4113r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4113r16Nondeg.conditions
      IntegrationNum1.rubi4113r16Nondeg.body IntegrationNum1.rubi4113r16Nondeg.result
      IntegrationNum1.rubi4113r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4113r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, ⟨hn1, hn2⟩, hn3, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi4113r16Nondeg_holdsF_real : IntegrationNum1.rubi4113r16Nondeg.HoldsF .real :=
  rubi4113r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi4113r16Nondeg_holdsF_complex : IntegrationNum1.rubi4113r16Nondeg.HoldsF .complex :=
  rubi4113r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

omit [CharZero 𝕜] in
/-- 4.1.13 #21: splitting into two integrals. -/
private theorem rubi4113r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4113r21Nondeg.conditions
      IntegrationNum1.rubi4113r21Nondeg.body IntegrationNum1.rubi4113r21Nondeg.result
      IntegrationNum1.rubi4113r21Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4113r21Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.sin _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi4113r21Nondeg_holdsF_real : IntegrationNum1.rubi4113r21Nondeg.HoldsF .real :=
  rubi4113r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi4113r21Nondeg_holdsF_complex : IntegrationNum1.rubi4113r21Nondeg.HoldsF .complex :=
  rubi4113r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

omit [CharZero 𝕜] in
/-- 4.1.13 #22: splitting into two integrals. -/
private theorem rubi4113r22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4113r22Nondeg.conditions
      IntegrationNum1.rubi4113r22Nondeg.body IntegrationNum1.rubi4113r22Nondeg.result
      IntegrationNum1.rubi4113r22Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4113r22Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi4113r22Nondeg_holdsF_real : IntegrationNum1.rubi4113r22Nondeg.HoldsF .real :=
  rubi4113r22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi4113r22Nondeg_holdsF_complex : IntegrationNum1.rubi4113r22Nondeg.HoldsF .complex :=
  rubi4113r22Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

omit [CharZero 𝕜] in
/-- 4.1.12 #81: closed form. -/
private theorem rubi4112r81Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationRec42.rubi4112r81Nondeg.conditions
      IntegrationRec42.rubi4112r81Nondeg.body IntegrationRec42.rubi4112r81Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec42.rubi4112r81Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + 1) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hp1 hp2
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W2 at *
  have hsc2 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (n + (-1)) = W3 at *
  generalize P.pow t n = W4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp

theorem rubi4112r81Nondeg_holdsF_real : IntegrationRec42.rubi4112r81Nondeg.HoldsF .real :=
  rubi4112r81Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4112r81Nondeg_holdsF_complex : IntegrationRec42.rubi4112r81Nondeg.HoldsF .complex :=
  rubi4112r81Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #82: closed form. -/
private theorem rubi4112r82Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationRec42.rubi4112r82Nondeg.conditions
      IntegrationRec42.rubi4112r82Nondeg.body IntegrationRec42.rubi4112r82Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec42.rubi4112r82Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_neg).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + 1) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hp1 hp2
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W2 at *
  have hsc2 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (n + (-1)) = W3 at *
  generalize P.pow t n = W4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp

theorem rubi4112r82Nondeg_holdsF_real : IntegrationRec42.rubi4112r82Nondeg.HoldsF .real :=
  rubi4112r82Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4112r82Nondeg_holdsF_complex : IntegrationRec42.rubi4112r82Nondeg.HoldsF .complex :=
  rubi4112r82Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.12 #33: rewriting as another integral. -/
private theorem rubi4112r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4112r33Nondeg.conditions
      IntegrationNum1.rubi4112r33Nondeg.body IntegrationNum1.rubi4112r33Nondeg.result
      IntegrationNum1.rubi4112r33Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r33Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n) + 1) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n)) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hme1 : P.powDefined e (n + (-1)) := K.defined_of_eq (-1) hme (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => c + d * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp1 : P.pow (e * t) (m + (-n) + 1) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ * (e * t) := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp2 : P.pow (e * t) (m + (-n)) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow e (n + (-1)) = P.pow e n / e ^ 1 := by
    rw [K.pow_shift hme0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hme0)).symm
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hb1 hb2 hbi hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (e * t) (m + (-n) + 1) = W1 at *
  have hsc1 := fc.sq (c + d * P.pow t n)
  generalize I.sin (c + d * P.pow t n) = sn1 at *
  generalize I.cos (c + d * P.pow t n) = cs1 at *
  generalize P.pow (e * t) (m + (-n)) = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  generalize P.pow e n = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi4112r33Nondeg_holdsF_real : IntegrationNum1.rubi4112r33Nondeg.HoldsF .real :=
  rubi4112r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem rubi4112r33Nondeg_holdsF_complex : IntegrationNum1.rubi4112r33Nondeg.HoldsF .complex :=
  rubi4112r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 4.1.12 #34: rewriting as another integral. -/
private theorem rubi4112r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4112r34Nondeg.conditions
      IntegrationNum1.rubi4112r34Nondeg.body IntegrationNum1.rubi4112r34Nondeg.result
      IntegrationNum1.rubi4112r34Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r34Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n) + 1) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n)) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hme1 : P.powDefined e (n + (-1)) := K.defined_of_eq (-1) hme (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => c + d * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp1 : P.pow (e * t) (m + (-n) + 1) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ * (e * t) := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp2 : P.pow (e * t) (m + (-n)) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow e (n + (-1)) = P.pow e n / e ^ 1 := by
    rw [K.pow_shift hme0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hme0)).symm
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hb1 hb2 hbi hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (e * t) (m + (-n) + 1) = W1 at *
  have hsc1 := fc.sq (c + d * P.pow t n)
  generalize I.sin (c + d * P.pow t n) = sn1 at *
  generalize I.cos (c + d * P.pow t n) = cs1 at *
  generalize P.pow (e * t) (m + (-n)) = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  generalize P.pow e n = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi4112r34Nondeg_holdsF_real : IntegrationNum1.rubi4112r34Nondeg.HoldsF .real :=
  rubi4112r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem rubi4112r34Nondeg_holdsF_complex : IntegrationNum1.rubi4112r34Nondeg.HoldsF .complex :=
  rubi4112r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 4.1.12 #43: lowering `p` by 2. -/
private theorem rubi4112r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4112r43Nondeg.conditions
      IntegrationNum1.rubi4112r43Nondeg.body IntegrationNum1.rubi4112r43Nondeg.result
      IntegrationNum1.rubi4112r43Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r43Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hl1, ⟨⟨hn1, hn2⟩, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n)) hb3.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n))
    hd2.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  field_simp
  grind

theorem rubi4112r43Nondeg_holdsF_real : IntegrationNum1.rubi4112r43Nondeg.HoldsF .real :=
  rubi4112r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    real_ord

theorem rubi4112r43Nondeg_holdsF_complex : IntegrationNum1.rubi4112r43Nondeg.HoldsF .complex :=
  rubi4112r43Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 4.1.12 #44: lowering `p` by 2. -/
private theorem rubi4112r44Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4112r44Nondeg.conditions
      IntegrationNum1.rubi4112r44Nondeg.body IntegrationNum1.rubi4112r44Nondeg.result
      IntegrationNum1.rubi4112r44Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r44Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hl1, ⟨⟨hn1, hn2⟩, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n)) hb3.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_add
    ((((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n))
    hd2.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + (-1)) = P.pow (I.cos (a + b * P.pow t n)) p /
    (I.cos (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.cos (a + b * P.pow t n)) (p + (-2)) = P.pow (I.cos (a + b * P.pow t n)) p /
    (I.cos (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  field_simp
  grind

theorem rubi4112r44Nondeg_holdsF_real : IntegrationNum1.rubi4112r44Nondeg.HoldsF .real :=
  rubi4112r44Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    real_ord

theorem rubi4112r44Nondeg_holdsF_complex : IntegrationNum1.rubi4112r44Nondeg.HoldsF .complex :=
  rubi4112r44Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 4.1.12 #45: splitting into two integrals. -/
private theorem rubi4112r45Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec100.rubi4112r45Nondeg.conditions
      IntegrationRec100.rubi4112r45Nondeg.body IntegrationRec100.rubi4112r45Nondeg.result
      IntegrationRec100.rubi4112r45Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec100.rubi4112r45Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hi1, ho1, hi2, ho2, ⟨⟨hn1, hn2⟩, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n)) hb3.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add (((((K.hasDerivAt_comp' (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul (chain (f := fun v => a + b * P.pow v n)
    (fc.cos _) (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n)) hd5.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W3 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  have hsc4 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  field_simp
  grind

theorem rubi4112r45Nondeg_holdsF_real : IntegrationRec100.rubi4112r45Nondeg.HoldsF .real :=
  rubi4112r45Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real real_ord

theorem rubi4112r45Nondeg_holdsF_complex : IntegrationRec100.rubi4112r45Nondeg.HoldsF .complex :=
  rubi4112r45Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex complex_ord

/-- 4.1.12 #46: splitting into two integrals. -/
private theorem rubi4112r46Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec100.rubi4112r46Nondeg.conditions
      IntegrationRec100.rubi4112r46Nondeg.body IntegrationRec100.rubi4112r46Nondeg.result
      IntegrationRec100.rubi4112r46Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec100.rubi4112r46Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hi1, ho1, hi2, ho2, ⟨⟨hn1, hn2⟩, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n)) hb3.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp' (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul (chain (f := fun v => a + b * P.pow v n)
    (fc.sin _) (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n)) hd5.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + (-1)) = P.pow (I.cos (a + b * P.pow t n)) p /
    (I.cos (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.cos (a + b * P.pow t n)) (p + (-2)) = P.pow (I.cos (a + b * P.pow t n)) p /
    (I.cos (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W3 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  have hsc4 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  field_simp
  grind

theorem rubi4112r46Nondeg_holdsF_real : IntegrationRec100.rubi4112r46Nondeg.HoldsF .real :=
  rubi4112r46Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real real_ord

theorem rubi4112r46Nondeg_holdsF_complex : IntegrationRec100.rubi4112r46Nondeg.HoldsF .complex :=
  rubi4112r46Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex complex_ord

/-- 4.1.12 #53: splitting into two integrals. -/
private theorem rubi4112r53Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec100.rubi4112r53Nondeg.conditions
      IntegrationRec100.rubi4112r53Nondeg.body IntegrationRec100.rubi4112r53Nondeg.result
      IntegrationRec100.rubi4112r53Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec100.rubi4112r53Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hn1, hi1, ho1, hi2, ho2, ⟨⟨hn2, hn3⟩, hn4⟩, ⟨⟨⟨hn5, hn6⟩, hn7⟩, hn8⟩, hn9⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n))
    hd4.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp' (f := fun v => v)
    hd5.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + 1) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.sin (a + b * P.pow t n)) (p + 2) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W3 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  have hsc4 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi4112r53Nondeg_holdsF_real : IntegrationRec100.rubi4112r53Nondeg.HoldsF .real :=
  rubi4112r53Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real real_ord

theorem rubi4112r53Nondeg_holdsF_complex : IntegrationRec100.rubi4112r53Nondeg.HoldsF .complex :=
  rubi4112r53Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex complex_ord

/-- 4.1.12 #54: splitting into two integrals. -/
private theorem rubi4112r54Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec100.rubi4112r54Nondeg.conditions
      IntegrationRec100.rubi4112r54Nondeg.body IntegrationRec100.rubi4112r54Nondeg.result
      IntegrationRec100.rubi4112r54Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec100.rubi4112r54Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hn1, hi1, ho1, hi2, ho2, ⟨⟨hn2, hn3⟩, hn4⟩, ⟨⟨⟨hn5, hn6⟩, hn7⟩, hn8⟩, hn9⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n))
    hd4.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg).fun_add ((((K.hasDerivAt_comp' (f := fun v => v)
    hd5.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + 1) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.cos (a + b * P.pow t n)) (p + 2) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W3 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  have hsc4 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi4112r54Nondeg_holdsF_real : IntegrationRec100.rubi4112r54Nondeg.HoldsF .real :=
  rubi4112r54Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real real_ord

theorem rubi4112r54Nondeg_holdsF_complex : IntegrationRec100.rubi4112r54Nondeg.HoldsF .complex :=
  rubi4112r54Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex complex_ord

/-- 4.1.12 #75: rewriting as another integral. -/
private theorem rubi4112r75Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi4112r75Nondeg.conditions
      IntegrationNum1.rubi4112r75Nondeg.body IntegrationNum1.rubi4112r75Nondeg.result
      IntegrationNum1.rubi4112r75Nondeg.integrals IntegrationNum1.rubi4112r75Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r75Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1, he1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (h * x * f⁻¹) m :=
    (((hasDerivAt_id' (e + f * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (h * (e + f * t) * f⁻¹) m
      have hw := hb1.self_of_nhds
      rw [show g + h * t = h * (e + f * t) * f⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined x n :=
    K.defined_nhds _ _ hb2.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (a + b * I.sin (c + d * P.pow x n)) p :=
    (((chain (f := fun x => c + d * P.pow x n) (fc.sin _)
      (((K.hasDerivAt_comp' (f := fun x => x) hb2.self_of_nhds
      (hasDerivAt_id' (e + f * t))).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => e + f * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : h * (e + f * t) * f⁻¹ = g + h * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  generalize P.pow (a + b * I.sin (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (g + h * t) m = W2 at *
  generalize P.pow (e + f * t) n = W3 at *
  generalize hz1 : g + h * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hz3 : a + b * sn1 = z3 at *
  field_simp

theorem rubi4112r75Nondeg_holdsF_real : IntegrationNum1.rubi4112r75Nondeg.HoldsF .real :=
  rubi4112r75Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi4112r75Nondeg_holdsF_complex : IntegrationNum1.rubi4112r75Nondeg.HoldsF .complex :=
  rubi4112r75Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.1.12 #76: rewriting as another integral. -/
private theorem rubi4112r76Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi4112r76Nondeg.conditions
      IntegrationNum1.rubi4112r76Nondeg.body IntegrationNum1.rubi4112r76Nondeg.result
      IntegrationNum1.rubi4112r76Nondeg.integrals IntegrationNum1.rubi4112r76Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r76Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1, he1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (h * x * f⁻¹) m :=
    (((hasDerivAt_id' (e + f * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (h * (e + f * t) * f⁻¹) m
      have hw := hb1.self_of_nhds
      rw [show g + h * t = h * (e + f * t) * f⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined x n :=
    K.defined_nhds _ _ hb2.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (a + b * I.cos (c + d * P.pow x n)) p :=
    (((chain (f := fun x => c + d * P.pow x n) (fc.cos _)
      (((K.hasDerivAt_comp' (f := fun x => x) hb2.self_of_nhds
      (hasDerivAt_id' (e + f * t))).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => e + f * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : h * (e + f * t) * f⁻¹ = g + h * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  generalize P.pow (a + b * I.cos (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (g + h * t) m = W2 at *
  generalize P.pow (e + f * t) n = W3 at *
  generalize hz1 : g + h * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hz3 : a + b * cs1 = z3 at *
  field_simp

theorem rubi4112r76Nondeg_holdsF_real : IntegrationNum1.rubi4112r76Nondeg.HoldsF .real :=
  rubi4112r76Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi4112r76Nondeg_holdsF_complex : IntegrationNum1.rubi4112r76Nondeg.HoldsF .complex :=
  rubi4112r76Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.1.12 #51: raising `p` by 2. -/
private theorem rubi4112r51Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4112r51Nondeg.conditions
      IntegrationNum1.rubi4112r51Nondeg.body IntegrationNum1.rubi4112r51Nondeg.result
      IntegrationNum1.rubi4112r51Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r51Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n))
    hd2.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp'
    (f := fun v => I.sin (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + 1) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.sin (a + b * P.pow t n)) (p + 2) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi4112r51Nondeg_holdsF_real : IntegrationNum1.rubi4112r51Nondeg.HoldsF .real :=
  rubi4112r51Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    real_ord

theorem rubi4112r51Nondeg_holdsF_complex : IntegrationNum1.rubi4112r51Nondeg.HoldsF .complex :=
  rubi4112r51Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 4.1.12 #52: raising `p` by 2. -/
private theorem rubi4112r52Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4112r52Nondeg.conditions
      IntegrationNum1.rubi4112r52Nondeg.body IntegrationNum1.rubi4112r52Nondeg.result
      IntegrationNum1.rubi4112r52Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r52Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n))
    hd2.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg).fun_add ((((K.hasDerivAt_comp'
    (f := fun v => I.cos (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + 1) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.cos (a + b * P.pow t n)) (p + 2) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi4112r52Nondeg_holdsF_real : IntegrationNum1.rubi4112r52Nondeg.HoldsF .real :=
  rubi4112r52Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    real_ord

theorem rubi4112r52Nondeg_holdsF_complex : IntegrationNum1.rubi4112r52Nondeg.HoldsF .complex :=
  rubi4112r52Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 4.1.12 #11: rewriting as another integral. -/
private theorem rubi4112r11xNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi4112r11xNondeg.conditions
      IntegrationNum1.rubi4112r11xNondeg.body IntegrationNum1.rubi4112r11xNondeg.result
      IntegrationNum1.rubi4112r11xNondeg.integrals IntegrationNum1.rubi4112r11xNondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r11xNondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, ⟨hn1, hri1⟩, hn2, hn3⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hrt := PowerAlg.root K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined (a + b * I.sin (c + d * x)) p :=
    (((chain (f := fun x => c + d * x) (fc.sin _) (((hasDerivAt_id'
      (P.pow (e + f * t) n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb2.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow (e + f * v) n) h1
    (K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hb1 hb2 h1
  generalize P.pow (a + b * I.sin (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (e + f * t) n = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * sn1 = z2 at *
  field_simp

theorem rubi4112r11xNondeg_holdsF_real : IntegrationNum1.rubi4112r11xNondeg.HoldsF .real :=
  rubi4112r11xNondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem rubi4112r11xNondeg_holdsF_complex : IntegrationNum1.rubi4112r11xNondeg.HoldsF .complex :=
  rubi4112r11xNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 4.1.12 #12: rewriting as another integral. -/
private theorem rubi4112r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi4112r12Nondeg.conditions
      IntegrationNum1.rubi4112r12Nondeg.body IntegrationNum1.rubi4112r12Nondeg.result
      IntegrationNum1.rubi4112r12Nondeg.integrals IntegrationNum1.rubi4112r12Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r12Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, ⟨hn1, hri1⟩, hn2, hn3⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hrt := PowerAlg.root K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined (a + b * I.cos (c + d * x)) p :=
    (((chain (f := fun x => c + d * x) (fc.cos _) (((hasDerivAt_id'
      (P.pow (e + f * t) n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb2.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow (e + f * v) n) h1
    (K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hb1 hb2 h1
  generalize P.pow (a + b * I.cos (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (e + f * t) n = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * cs1 = z2 at *
  field_simp

theorem rubi4112r12Nondeg_holdsF_real : IntegrationNum1.rubi4112r12Nondeg.HoldsF .real :=
  rubi4112r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem rubi4112r12Nondeg_holdsF_complex : IntegrationNum1.rubi4112r12Nondeg.HoldsF .complex :=
  rubi4112r12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 4.1.12 #31: rewriting as another integral. -/
private theorem rubi4112r31yNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi4112r31yNondeg.conditions
      IntegrationNum1.rubi4112r31yNondeg.body IntegrationNum1.rubi4112r31yNondeg.result
      IntegrationNum1.rubi4112r31yNondeg.integrals IntegrationNum1.rubi4112r31yNondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r31yNondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (n * 2⁻¹) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v (n * 2⁻¹)) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hd1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hal1 : P.pow t n = P.pow t (n * 2⁻¹) ^ 2 := by
    have h := (al.mul_int t (n * 2⁻¹) 2 hd1.self_of_nhds).2
    have e : n * 2⁻¹ * ((2 : ℤ) : 𝕜) = n := by
      push_cast
      field_simp
    rw [e] at h
    rw [h]
    exact zpow_ofNat _ _
  simp only [hal1]
  have hp1 : P.pow t (n * 2⁻¹) = P.pow t (n * 2⁻¹ + (-1)) * t ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  clear hb1 hb2 hd1 h1
  have hsc0 := fc.sq (a + b * (P.pow t (n * 2⁻¹)) ^ 2)
  generalize I.sin (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = sn1 at *
  generalize I.cos (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = cs1 at *
  generalize P.pow t (n * 2⁻¹ + (-1)) = W1 at *
  generalize P.pow t (n * 2⁻¹) = W2 at *
  simp only [hp1]
  field_simp

theorem rubi4112r31yNondeg_holdsF_real : IntegrationNum1.rubi4112r31yNondeg.HoldsF .real :=
  rubi4112r31yNondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rubi4112r31yNondeg_holdsF_complex : IntegrationNum1.rubi4112r31yNondeg.HoldsF .complex :=
  rubi4112r31yNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

/-- 4.1.12 #32: rewriting as another integral. -/
private theorem rubi4112r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi4112r32Nondeg.conditions
      IntegrationNum1.rubi4112r32Nondeg.body IntegrationNum1.rubi4112r32Nondeg.result
      IntegrationNum1.rubi4112r32Nondeg.integrals IntegrationNum1.rubi4112r32Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4112r32Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (n * 2⁻¹) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v (n * 2⁻¹)) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hd1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hal1 : P.pow t n = P.pow t (n * 2⁻¹) ^ 2 := by
    have h := (al.mul_int t (n * 2⁻¹) 2 hd1.self_of_nhds).2
    have e : n * 2⁻¹ * ((2 : ℤ) : 𝕜) = n := by
      push_cast
      field_simp
    rw [e] at h
    rw [h]
    exact zpow_ofNat _ _
  simp only [hal1]
  have hp1 : P.pow t (n * 2⁻¹) = P.pow t (n * 2⁻¹ + (-1)) * t ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  clear hb1 hb2 hd1 h1
  have hsc0 := fc.sq (a + b * (P.pow t (n * 2⁻¹)) ^ 2)
  generalize I.sin (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = sn1 at *
  generalize I.cos (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = cs1 at *
  generalize P.pow t (n * 2⁻¹ + (-1)) = W1 at *
  generalize P.pow t (n * 2⁻¹) = W2 at *
  simp only [hp1]
  field_simp

theorem rubi4112r32Nondeg_holdsF_real : IntegrationNum1.rubi4112r32Nondeg.HoldsF .real :=
  rubi4112r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rubi4112r32Nondeg_holdsF_complex : IntegrationNum1.rubi4112r32Nondeg.HoldsF .complex :=
  rubi4112r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

omit [CharZero 𝕜] in
/-- 4.1.2.1 #89: splitting into two integrals. -/
private theorem lower_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" SineTransfer.lower.conditions
      SineTransfer.lower.body SineTransfer.lower.result
      SineTransfer.lower.integrals := by
  intro env hcs t hF
  simp [SineTransfer.lower, SineTransfer.wavePair, SineTransfer.wave, SineTransfer.angle,
    AffineTransfer.increment, AffineTransfer.decrement, AffineTransfer.combine,
    AffineTransfer.offset, AffineTransfer.ratio, LinearParts.affine, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hz2 : c + d * sn1 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem lower_holdsF_real : SineTransfer.lower.HoldsF .real :=
  lower_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem lower_holdsF_complex : SineTransfer.lower.HoldsF .complex :=
  lower_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex OrdCalc.complex

/-- 4.1.5 #37: splitting into three integrals. -/
private theorem rubi415r37Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi415r37Nondeg.conditions
      IntegrationNum1.rubi415r37Nondeg.body IntegrationNum1.rubi415r37Nondeg.result
      IntegrationNum1.rubi415r37Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi415r37Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, hl2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 2) :=
    hb2.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).fun_add
    (h3.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 :=
    K.pow_shift hb20 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (I.sin (c + d * t)) (m + 2) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  have hp4 : P.pow (I.sin (c + d * t)) (m + 1) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 h3 hp1 hp2 hp3 hp4
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = W2 at *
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

theorem rubi415r37Nondeg_holdsF_real : IntegrationNum1.rubi415r37Nondeg.HoldsF .real :=
  rubi415r37Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi415r37Nondeg_holdsF_complex : IntegrationNum1.rubi415r37Nondeg.HoldsF .complex :=
  rubi415r37Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.5 #38: splitting into three integrals. -/
private theorem rubi415r38Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi415r38Nondeg.conditions
      IntegrationNum1.rubi415r38Nondeg.body IntegrationNum1.rubi415r38Nondeg.result
      IntegrationNum1.rubi415r38Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi415r38Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, hl2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 2) :=
    hb2.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).fun_add
    (h3.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 :=
    K.pow_shift hb20 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (I.cos (c + d * t)) (m + 2) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  have hp4 : P.pow (I.cos (c + d * t)) (m + 1) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 h3 hp1 hp2 hp3 hp4
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = W2 at *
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

theorem rubi415r38Nondeg_holdsF_real : IntegrationNum1.rubi415r38Nondeg.HoldsF .real :=
  rubi415r38Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi415r38Nondeg_holdsF_complex : IntegrationNum1.rubi415r38Nondeg.HoldsF .complex :=
  rubi415r38Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.5 #6: raising `n` by 2. -/
private theorem rubi415r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi415r6Nondeg.conditions
      IntegrationNum1.rubi415r6Nondeg.body IntegrationNum1.rubi415r6Nondeg.result
      IntegrationNum1.rubi415r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi415r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v)) hd2.self_of_nhds
    (((chain (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_add ((chain (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi415r6Nondeg_holdsF_real : IntegrationNum1.rubi415r6Nondeg.HoldsF .real :=
  rubi415r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi415r6Nondeg_holdsF_complex : IntegrationNum1.rubi415r6Nondeg.HoldsF .complex :=
  rubi415r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.5 #23: splitting into two integrals. -/
private theorem rubi415r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi415r23Nondeg.conditions
      IntegrationNum1.rubi415r23Nondeg.body IntegrationNum1.rubi415r23Nondeg.result
      IntegrationNum1.rubi415r23Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi415r23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v))
    hd1.self_of_nhds (((chain (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).const_mul _).mul_const _).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 := by
    rw [K.pow_shift hb10 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi415r23Nondeg_holdsF_real : IntegrationNum1.rubi415r23Nondeg.HoldsF .real :=
  rubi415r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi415r23Nondeg_holdsF_complex : IntegrationNum1.rubi415r23Nondeg.HoldsF .complex :=
  rubi415r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.5 #24: splitting into two integrals. -/
private theorem rubi415r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi415r24Nondeg.conditions
      IntegrationNum1.rubi415r24Nondeg.body IntegrationNum1.rubi415r24Nondeg.result
      IntegrationNum1.rubi415r24Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi415r24Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v))
    hd1.self_of_nhds (((chain (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).const_mul _).mul_const _).fun_neg).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n /
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 := by
    rw [K.pow_shift hb10 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-1)) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + (-2)) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi415r24Nondeg_holdsF_real : IntegrationNum1.rubi415r24Nondeg.HoldsF .real :=
  rubi415r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi415r24Nondeg_holdsF_complex : IntegrationNum1.rubi415r24Nondeg.HoldsF .complex :=
  rubi415r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.5 #29: splitting into two integrals. -/
private theorem rubi415r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi415r29Nondeg.conditions
      IntegrationNum1.rubi415r29Nondeg.body IntegrationNum1.rubi415r29Nondeg.result
      IntegrationNum1.rubi415r29Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi415r29Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => I.sin (c + d * v)) hd1.self_of_nhds
    (chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).const_mul _).mul_const _).fun_neg).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (c + d * t)) (m + (-1)) = P.pow (I.sin (c + d * t)) m /
    (I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (I.sin (c + d * t)) (m + (-2)) = P.pow (I.sin (c + d * t)) m /
    (I.sin (c + d * t)) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.sin (c + d * t)) (m + (-1)) = W1 at *
  generalize P.pow (I.sin (c + d * t)) (m + (-2)) = W2 at *
  generalize P.pow (I.sin (c + d * t)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi415r29Nondeg_holdsF_real : IntegrationNum1.rubi415r29Nondeg.HoldsF .real :=
  rubi415r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi415r29Nondeg_holdsF_complex : IntegrationNum1.rubi415r29Nondeg.HoldsF .complex :=
  rubi415r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.5 #30: splitting into two integrals. -/
private theorem rubi415r30Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi415r30Nondeg.conditions
      IntegrationNum1.rubi415r30Nondeg.body IntegrationNum1.rubi415r30Nondeg.result
      IntegrationNum1.rubi415r30Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi415r30Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => I.cos (c + d * v)) hd1.self_of_nhds
    (chain (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).const_mul _).mul_const _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv
    ?_
  have hp1 : P.pow (I.cos (c + d * t)) (m + (-1)) = P.pow (I.cos (c + d * t)) m /
    (I.cos (c + d * t)) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (I.cos (c + d * t)) (m + (-2)) = P.pow (I.cos (c + d * t)) m /
    (I.cos (c + d * t)) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.cos (c + d * t)) (m + (-1)) = W1 at *
  generalize P.pow (I.cos (c + d * t)) (m + (-2)) = W2 at *
  generalize P.pow (I.cos (c + d * t)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi415r30Nondeg_holdsF_real : IntegrationNum1.rubi415r30Nondeg.HoldsF .real :=
  rubi415r30Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi415r30Nondeg_holdsF_complex : IntegrationNum1.rubi415r30Nondeg.HoldsF .complex :=
  rubi415r30Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.5 #33: splitting into two integrals. -/
private theorem rubi415r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi415r33Nondeg.conditions
      IntegrationNum1.rubi415r33Nondeg.body IntegrationNum1.rubi415r33Nondeg.result
      IntegrationNum1.rubi415r33Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi415r33Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => I.sin (c + d * v)) hd1.self_of_nhds
    (chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (c + d * t)) (m + 1) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.sin (c + d * t)) (m + 2) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.sin (c + d * t)) (m + 1) = W1 at *
  generalize P.pow (I.sin (c + d * t)) (m + 2) = W2 at *
  generalize P.pow (I.sin (c + d * t)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi415r33Nondeg_holdsF_real : IntegrationNum1.rubi415r33Nondeg.HoldsF .real :=
  rubi415r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi415r33Nondeg_holdsF_complex : IntegrationNum1.rubi415r33Nondeg.HoldsF .complex :=
  rubi415r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.5 #34: splitting into two integrals. -/
private theorem rubi415r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi415r34Nondeg.conditions
      IntegrationNum1.rubi415r34Nondeg.body IntegrationNum1.rubi415r34Nondeg.result
      IntegrationNum1.rubi415r34Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi415r34Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => I.cos (c + d * v)) hd1.self_of_nhds
    (chain (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add ((h1.const_mul _).fun_neg)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (c + d * t)) (m + 1) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.cos (c + d * t)) (m + 2) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.cos (c + d * t)) (m + 1) = W1 at *
  generalize P.pow (I.cos (c + d * t)) (m + 2) = W2 at *
  generalize P.pow (I.cos (c + d * t)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi415r34Nondeg_holdsF_real : IntegrationNum1.rubi415r34Nondeg.HoldsF .real :=
  rubi415r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi415r34Nondeg_holdsF_complex : IntegrationNum1.rubi415r34Nondeg.HoldsF .complex :=
  rubi415r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.5 #35: splitting into two integrals. -/
private theorem rubi415r35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi415r35Nondeg.conditions
      IntegrationNum1.rubi415r35Nondeg.body IntegrationNum1.rubi415r35Nondeg.result
      IntegrationNum1.rubi415r35Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi415r35Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v))
    hd1.self_of_nhds (((chain (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add ((h1.const_mul _).fun_neg)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi415r35Nondeg_holdsF_real : IntegrationNum1.rubi415r35Nondeg.HoldsF .real :=
  rubi415r35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi415r35Nondeg_holdsF_complex : IntegrationNum1.rubi415r35Nondeg.HoldsF .complex :=
  rubi415r35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.5 #36: splitting into two integrals. -/
private theorem rubi415r36Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi415r36Nondeg.conditions
      IntegrationNum1.rubi415r36Nondeg.body IntegrationNum1.rubi415r36Nondeg.result
      IntegrationNum1.rubi415r36Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi415r36Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v))
    hd1.self_of_nhds (((chain (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi415r36Nondeg_holdsF_real : IntegrationNum1.rubi415r36Nondeg.HoldsF .real :=
  rubi415r36Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi415r36Nondeg_holdsF_complex : IntegrationNum1.rubi415r36Nondeg.HoldsF .complex :=
  rubi415r36Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.5 #1: closed form. -/
private theorem rubi415r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" SourceIsotropic.rubi415r1Nondeg.conditions
      SourceIsotropic.rubi415r1Nondeg.body SourceIsotropic.rubi415r1Nondeg.result := by
  intro env hcs t hF
  simp [SourceIsotropic.rubi415r1Nondeg, IntegrationRec173.rubi415r1, CondF, DefinedF, evalF]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp' (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v))
    hb1.self_of_nhds (((chain (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).const_mul _).mul_const _).congr_deriv ?_
  clear hb1
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi415r1Nondeg_holdsF_real : SourceIsotropic.rubi415r1Nondeg.HoldsF .real :=
  rubi415r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi415r1Nondeg_holdsF_complex : SourceIsotropic.rubi415r1Nondeg.HoldsF .complex :=
  rubi415r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.7 #14: raising `p` by 1. -/
private theorem rubi417r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi417r14Nondeg.conditions
      IntegrationNum1.rubi417r14Nondeg.body IntegrationNum1.rubi417r14Nondeg.result
      IntegrationNum1.rubi417r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi417r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * (I.sin (e + f * x)) ^ 2) (p + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * (I.sin (e + f * v)) ^ 2)
    hd1.self_of_nhds ((((chain (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_pow 2).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + 1) = P.pow
    (a + b * (I.sin (e + f * t)) ^ 2) p * (a + b * (I.sin (e + f * t)) ^ 2) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) p = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 ^ 2 = z1 at *
  generalize hw1 : a + b = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi417r14Nondeg_holdsF_real : IntegrationNum1.rubi417r14Nondeg.HoldsF .real :=
  rubi417r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi417r14Nondeg_holdsF_complex : IntegrationNum1.rubi417r14Nondeg.HoldsF .complex :=
  rubi417r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.7 #5: raising `p` by 1. -/
private theorem rubi417r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi417r5Nondeg.conditions
      IntegrationNum1.rubi417r5Nondeg.body IntegrationNum1.rubi417r5Nondeg.result
      IntegrationNum1.rubi417r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi417r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * (I.sin (e + f * x)) ^ 2) (p + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * (I.sin (e + f * v)) ^ 2)
    hd1.self_of_nhds ((((chain (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_pow 2).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + 1) = P.pow
    (a + b * (I.sin (e + f * t)) ^ 2) p * (a + b * (I.sin (e + f * t)) ^ 2) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) p = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 ^ 2 = z1 at *
  generalize hw1 : a + b = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi417r5Nondeg_holdsF_real : IntegrationNum1.rubi417r5Nondeg.HoldsF .real :=
  rubi417r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi417r5Nondeg_holdsF_complex : IntegrationNum1.rubi417r5Nondeg.HoldsF .complex :=
  rubi417r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.7 #2: lowering `p` by 1. -/
private theorem rubi417r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi417r2Nondeg.conditions
      IntegrationNum1.rubi417r2Nondeg.body IntegrationNum1.rubi417r2Nondeg.result
      IntegrationNum1.rubi417r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi417r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * (I.sin (e + f * x)) ^ 2) (p + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * (I.sin (e + f * v)) ^ 2)
    hb1.self_of_nhds ((((chain (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_pow 2).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + (-1)) = P.pow
    (a + b * (I.sin (e + f * t)) ^ 2) p / (a + b * (I.sin (e + f * t)) ^ 2) ^ 1 := by
    rw [K.pow_shift hb10 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) p = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 ^ 2 = z1 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi417r2Nondeg_holdsF_real : IntegrationNum1.rubi417r2Nondeg.HoldsF .real :=
  rubi417r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi417r2Nondeg_holdsF_complex : IntegrationNum1.rubi417r2Nondeg.HoldsF .complex :=
  rubi417r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.1.7 #11: lowering `p` by 2. -/
private theorem rubi417r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi417r11Nondeg.conditions
      IntegrationNum1.rubi417r11Nondeg.body IntegrationNum1.rubi417r11Nondeg.result
      IntegrationNum1.rubi417r11Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi417r11Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * (I.sin (e + f * x)) ^ 2) (p + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * (I.sin (e + f * x)) ^ 2) (p + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * (I.sin (e + f * v)) ^ 2)
    hd2.self_of_nhds ((((chain (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_pow 2).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + (-1)) = P.pow
    (a + b * (I.sin (e + f * t)) ^ 2) p / (a + b * (I.sin (e + f * t)) ^ 2) ^ 1 := by
    rw [K.pow_shift hb10 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + (-2)) = P.pow
    (a + b * (I.sin (e + f * t)) ^ 2) p / (a + b * (I.sin (e + f * t)) ^ 2) ^ 2 := by
    rw [K.pow_shift hb10 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + (-2)) = W2 at *
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) p = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 ^ 2 = z1 at *
  generalize hw1 : a + b = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi417r11Nondeg_holdsF_real : IntegrationNum1.rubi417r11Nondeg.HoldsF .real :=
  rubi417r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi417r11Nondeg_holdsF_complex : IntegrationNum1.rubi417r11Nondeg.HoldsF .complex :=
  rubi417r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

omit [CharZero 𝕜] in
/-- 4.1.10 #1: lowering `m` by 1. -/
private theorem rubi4110r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4110r1Nondeg.conditions
      IntegrationNum1.rubi4110r1Nondeg.body IntegrationNum1.rubi4110r1Nondeg.result
      IntegrationNum1.rubi4110r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4110r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (c + d * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi4110r1Nondeg_holdsF_real : IntegrationNum1.rubi4110r1Nondeg.HoldsF .real :=
  rubi4110r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi4110r1Nondeg_holdsF_complex : IntegrationNum1.rubi4110r1Nondeg.HoldsF .complex :=
  rubi4110r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.10 #2: raising `m` by 1. -/
private theorem rubi4110r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4110r2Nondeg.conditions
      IntegrationNum1.rubi4110r2Nondeg.body IntegrationNum1.rubi4110r2Nondeg.result
      IntegrationNum1.rubi4110r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4110r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + 1) = P.pow (c + d * t) m * (c + d * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (c + d * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi4110r2Nondeg_holdsF_real : IntegrationNum1.rubi4110r2Nondeg.HoldsF .real :=
  rubi4110r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi4110r2Nondeg_holdsF_complex : IntegrationNum1.rubi4110r2Nondeg.HoldsF .complex :=
  rubi4110r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.10 #15: lowering `n` by 2. -/
private theorem rubi4110r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4110r15Nondeg.conditions
      IntegrationNum1.rubi4110r15Nondeg.body IntegrationNum1.rubi4110r15Nondeg.result
      IntegrationNum1.rubi4110r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4110r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v)) hb1.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).mul_const _).fun_add
    ((((((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).fun_mul
    (chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v)) hd2.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + (-1)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + (-2)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_shift hb10 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize P.pow (b * I.sin (e + f * t)) (n + (-1)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + (-2)) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hb1_b : b ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi4110r15Nondeg_holdsF_real : IntegrationNum1.rubi4110r15Nondeg.HoldsF .real :=
  rubi4110r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi4110r15Nondeg_holdsF_complex : IntegrationNum1.rubi4110r15Nondeg.HoldsF .complex :=
  rubi4110r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.10 #16: splitting into two integrals. -/
private theorem rubi4110r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4110r16Nondeg.conditions
      IntegrationNum1.rubi4110r16Nondeg.body IntegrationNum1.rubi4110r16Nondeg.result
      IntegrationNum1.rubi4110r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4110r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hl2, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.1 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-2)) :=
    hb2.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v)) hb2.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((((((K.hasDerivAt_comp' (f := fun v => c + d * v)
    hb1.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v)) hd4.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + (-1)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + (-2)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_shift hb20 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp3 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp4 : P.pow (c + d * t) (m + (-2)) = P.pow (c + d * t) m / (c + d * t) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 hp1 hp2 hp3 hp4
  generalize P.pow (b * I.sin (e + f * t)) (n + (-1)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + (-2)) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  generalize P.pow (c + d * t) (m + (-1)) = W4 at *
  generalize P.pow (c + d * t) (m + (-2)) = W5 at *
  generalize P.pow (c + d * t) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb2_b : b ≠ 0 := by
    rintro rfl
    simp at hb20
  have hb2_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb20
  field_simp
  subst hz1
  grind

theorem rubi4110r16Nondeg_holdsF_real : IntegrationNum1.rubi4110r16Nondeg.HoldsF .real :=
  rubi4110r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi4110r16Nondeg_holdsF_complex : IntegrationNum1.rubi4110r16Nondeg.HoldsF .complex :=
  rubi4110r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.10 #19: splitting into two integrals. -/
private theorem rubi4110r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4110r19Nondeg.conditions
      IntegrationNum1.rubi4110r19Nondeg.body IntegrationNum1.rubi4110r19Nondeg.result
      IntegrationNum1.rubi4110r19Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4110r19Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hl2, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord2.1 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-2)) :=
    hb2.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬m + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v)) hb2.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((((((K.hasDerivAt_comp' (f := fun v => c + d * v)
    hd1.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v)) hd4.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add ((h1.const_mul _).fun_neg)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + (-1)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + (-2)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_shift hb20 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp3 : P.pow (c + d * t) (m + 1) = P.pow (c + d * t) m * (c + d * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (c + d * t) (m + 2) = P.pow (c + d * t) m * (c + d * t) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 hp1 hp2 hp3 hp4
  generalize P.pow (b * I.sin (e + f * t)) (n + (-1)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + (-2)) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  generalize P.pow (c + d * t) (m + 1) = W4 at *
  generalize P.pow (c + d * t) (m + 2) = W5 at *
  generalize P.pow (c + d * t) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb2_b : b ≠ 0 := by
    rintro rfl
    simp at hb20
  have hb2_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb20
  generalize hw1 : m + 1 = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi4110r19Nondeg_holdsF_real : IntegrationNum1.rubi4110r19Nondeg.HoldsF .real :=
  rubi4110r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord real_ordb

theorem rubi4110r19Nondeg_holdsF_complex : IntegrationNum1.rubi4110r19Nondeg.HoldsF .complex :=
  rubi4110r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord complex_ordb

/-- 4.1.10 #20: raising `n` by 2. -/
private theorem rubi4110r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4110r20Nondeg.conditions
      IntegrationNum1.rubi4110r20Nondeg.body IntegrationNum1.rubi4110r20Nondeg.result
      IntegrationNum1.rubi4110r20Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4110r20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬f ^ 2 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v)) hd2.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((((K.hasDerivAt_comp'
    (f := fun v => b * I.sin (e + f * v)) hd1.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + 1) = P.pow (b * I.sin (e + f * t)) n *
    (b * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + 2) = P.pow (b * I.sin (e + f * t)) n *
    (b * I.sin (e + f * t)) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize P.pow (b * I.sin (e + f * t)) (n + 1) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + 2) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hb1_b : b ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : n + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi4110r20Nondeg_holdsF_real : IntegrationNum1.rubi4110r20Nondeg.HoldsF .real :=
  rubi4110r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi4110r20Nondeg_holdsF_complex : IntegrationNum1.rubi4110r20Nondeg.HoldsF .complex :=
  rubi4110r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.10 #21: splitting into two integrals. -/
private theorem rubi4110r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4110r21Nondeg.conditions
      IntegrationNum1.rubi4110r21Nondeg.body IntegrationNum1.rubi4110r21Nondeg.result
      IntegrationNum1.rubi4110r21Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4110r21Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, hl2, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + 2) :=
    hb2.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬f ^ 2 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v)) hd3.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (((((K.hasDerivAt_comp' (f := fun v => c + d * v)
    hd4.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v)) hd1.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + 1) = P.pow (b * I.sin (e + f * t)) n *
    (b * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + 2) = P.pow (b * I.sin (e + f * t)) n *
    (b * I.sin (e + f * t)) ^ 2 :=
    K.pow_shift hb20 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp4 : P.pow (c + d * t) (m + (-2)) = P.pow (c + d * t) m / (c + d * t) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 hp1 hp2 hp3 hp4
  generalize P.pow (b * I.sin (e + f * t)) (n + 1) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + 2) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  generalize P.pow (c + d * t) (m + (-1)) = W4 at *
  generalize P.pow (c + d * t) (m + (-2)) = W5 at *
  generalize P.pow (c + d * t) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb2_b : b ≠ 0 := by
    rintro rfl
    simp at hb20
  have hb2_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb20
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : n + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi4110r21Nondeg_holdsF_real : IntegrationNum1.rubi4110r21Nondeg.HoldsF .real :=
  rubi4110r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi4110r21Nondeg_holdsF_complex : IntegrationNum1.rubi4110r21Nondeg.HoldsF .complex :=
  rubi4110r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.9 #1: a perfect square, with an integer outer exponent. -/
private theorem rubi419r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi419r1Nondeg.conditions
      IntegrationNum1.rubi419r1Nondeg.body IntegrationNum1.rubi419r1Nondeg.result
      IntegrationNum1.rubi419r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi419r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, -⟩, hb2⟩ := hF
  obtain ⟨rfl, he1, ⟨k, hk⟩, ⟨h4, hc⟩, h4p, hcp⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hW (x : 𝕜) (h : P.powDefined (I.sin (d + e * x)) n) : P.pow (I.sin (d + e * x)) (2 * n) =
    P.pow (I.sin (d + e * x)) n ^ 2 := by
    have h := (al.mul_int _ _ 2 h).2
    rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h
    rw [h]
    exact zpow_ofNat _ _
  have hz (x : 𝕜) (h1 : P.powDefined (I.sin (d + e * x)) n)
      (h2 : P.powDefined (a + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin (d + e * x))
        (2 * n)) k) :
      b + 2 * c * P.pow (I.sin (d + e * x)) n ≠ 0 := by
    have h0 := K.ne_zero _ _ h2
    rw [hW x h1] at h0
    have hc0 := K.ne_zero _ _ hc
    intro h
    have h3 : (4 * c) * (a + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin (d + e * x)) n ^ 2)
      = 0 := by
      linear_combination (b + 2 * c * P.pow (I.sin (d + e * x)) n) * h - he1
    exact (mul_ne_zero (mul_ne_zero (K.ne_zero _ _ h4) hc0) h0) h3
  have e2 : (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.sin (d + e * x)) n) (2 * k) :=
    (hb1.and hb2).mono fun x h => e2 ▸ K.int_defined _ _ (hz x h.1 h.2)
  refine ⟨⟨hb1, hd1⟩, fun Φ h1 => ⟨⟨⟨h4, hc⟩, Or.inl ⟨h4p, hcp⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hsq : (b + 2 * c * P.pow (I.sin (d + e * t)) n) ^ 2 =
      4 * c * (a + b * P.pow (I.sin (d + e * t)) n + c * P.pow (I.sin (d + e * t)) n ^ 2) := by
    linear_combination he1
  rw [e2, hW t hb1.self_of_nhds]
  simp only [K.pow_int] at *
  rw [zpow_mul, zpow_ofNat, hsq, mul_zpow, mul_zpow]
  field_simp

theorem rubi419r1Nondeg_holdsF_real : IntegrationNum1.rubi419r1Nondeg.HoldsF .real :=
  rubi419r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rubi419r1Nondeg_holdsF_complex : IntegrationNum1.rubi419r1Nondeg.HoldsF .complex :=
  rubi419r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

/-- 4.1.9 #2: a perfect square, with an integer outer exponent. -/
private theorem rubi419r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi419r2Nondeg.conditions
      IntegrationNum1.rubi419r2Nondeg.body IntegrationNum1.rubi419r2Nondeg.result
      IntegrationNum1.rubi419r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi419r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, -⟩, hb2⟩ := hF
  obtain ⟨rfl, he1, ⟨k, hk⟩, ⟨h4, hc⟩, h4p, hcp⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hW (x : 𝕜) (h : P.powDefined (I.cos (d + e * x)) n) : P.pow (I.cos (d + e * x)) (2 * n) =
    P.pow (I.cos (d + e * x)) n ^ 2 := by
    have h := (al.mul_int _ _ 2 h).2
    rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h
    rw [h]
    exact zpow_ofNat _ _
  have hz (x : 𝕜) (h1 : P.powDefined (I.cos (d + e * x)) n)
      (h2 : P.powDefined (a + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos (d + e * x))
        (2 * n)) k) :
      b + 2 * c * P.pow (I.cos (d + e * x)) n ≠ 0 := by
    have h0 := K.ne_zero _ _ h2
    rw [hW x h1] at h0
    have hc0 := K.ne_zero _ _ hc
    intro h
    have h3 : (4 * c) * (a + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos (d + e * x)) n ^ 2)
      = 0 := by
      linear_combination (b + 2 * c * P.pow (I.cos (d + e * x)) n) * h - he1
    exact (mul_ne_zero (mul_ne_zero (K.ne_zero _ _ h4) hc0) h0) h3
  have e2 : (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.cos (d + e * x)) n) (2 * k) :=
    (hb1.and hb2).mono fun x h => e2 ▸ K.int_defined _ _ (hz x h.1 h.2)
  refine ⟨⟨hb1, hd1⟩, fun Φ h1 => ⟨⟨⟨h4, hc⟩, Or.inl ⟨h4p, hcp⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hsq : (b + 2 * c * P.pow (I.cos (d + e * t)) n) ^ 2 =
      4 * c * (a + b * P.pow (I.cos (d + e * t)) n + c * P.pow (I.cos (d + e * t)) n ^ 2) := by
    linear_combination he1
  rw [e2, hW t hb1.self_of_nhds]
  simp only [K.pow_int] at *
  rw [zpow_mul, zpow_ofNat, hsq, mul_zpow, mul_zpow]
  field_simp

theorem rubi419r2Nondeg_holdsF_real : IntegrationNum1.rubi419r2Nondeg.HoldsF .real :=
  rubi419r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rubi419r2Nondeg_holdsF_complex : IntegrationNum1.rubi419r2Nondeg.HoldsF .complex :=
  rubi419r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

/-- 4.1.9 #5: a perfect square, with an integer outer exponent. -/
private theorem rubi419r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi419r5Nondeg.conditions
      IntegrationNum1.rubi419r5Nondeg.body IntegrationNum1.rubi419r5Nondeg.result
      IntegrationNum1.rubi419r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi419r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hbm, ⟨hb1, -⟩, hb2⟩ := hF
  obtain ⟨rfl, he1, ⟨k, hk⟩, ⟨h4, hc⟩, h4p, hcp⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hW (x : 𝕜) (h : P.powDefined (I.sin (d + e * x)) n) : P.pow (I.sin (d + e * x)) (2 * n) =
    P.pow (I.sin (d + e * x)) n ^ 2 := by
    have h := (al.mul_int _ _ 2 h).2
    rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h
    rw [h]
    exact zpow_ofNat _ _
  have hz (x : 𝕜) (h1 : P.powDefined (I.sin (d + e * x)) n)
      (h2 : P.powDefined (a + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin (d + e * x))
        (2 * n)) k) :
      b + 2 * c * P.pow (I.sin (d + e * x)) n ≠ 0 := by
    have h0 := K.ne_zero _ _ h2
    rw [hW x h1] at h0
    have hc0 := K.ne_zero _ _ hc
    intro h
    have h3 : (4 * c) * (a + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin (d + e * x)) n ^ 2)
      = 0 := by
      linear_combination (b + 2 * c * P.pow (I.sin (d + e * x)) n) * h - he1
    exact (mul_ne_zero (mul_ne_zero (K.ne_zero _ _ h4) hc0) h0) h3
  have e2 : (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.sin (d + e * x)) n) (2 * k) :=
    (hb1.and hb2).mono fun x h => e2 ▸ K.int_defined _ _ (hz x h.1 h.2)
  refine ⟨⟨hbm, hb1, hd1⟩, fun Φ h1 => ⟨⟨⟨h4, hc⟩, Or.inl ⟨h4p, hcp⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hsq : (b + 2 * c * P.pow (I.sin (d + e * t)) n) ^ 2 =
      4 * c * (a + b * P.pow (I.sin (d + e * t)) n + c * P.pow (I.sin (d + e * t)) n ^ 2) := by
    linear_combination he1
  rw [e2, hW t hb1.self_of_nhds]
  simp only [K.pow_int] at *
  rw [zpow_mul, zpow_ofNat, hsq, mul_zpow, mul_zpow]
  field_simp

theorem rubi419r5Nondeg_holdsF_real : IntegrationNum1.rubi419r5Nondeg.HoldsF .real :=
  rubi419r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rubi419r5Nondeg_holdsF_complex : IntegrationNum1.rubi419r5Nondeg.HoldsF .complex :=
  rubi419r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

/-- 4.1.9 #6: a perfect square, with an integer outer exponent. -/
private theorem rubi419r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi419r6Nondeg.conditions
      IntegrationNum1.rubi419r6Nondeg.body IntegrationNum1.rubi419r6Nondeg.result
      IntegrationNum1.rubi419r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi419r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hbm, ⟨hb1, -⟩, hb2⟩ := hF
  obtain ⟨rfl, he1, ⟨k, hk⟩, ⟨h4, hc⟩, h4p, hcp⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hW (x : 𝕜) (h : P.powDefined (I.cos (d + e * x)) n) : P.pow (I.cos (d + e * x)) (2 * n) =
    P.pow (I.cos (d + e * x)) n ^ 2 := by
    have h := (al.mul_int _ _ 2 h).2
    rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h
    rw [h]
    exact zpow_ofNat _ _
  have hz (x : 𝕜) (h1 : P.powDefined (I.cos (d + e * x)) n)
      (h2 : P.powDefined (a + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos (d + e * x))
        (2 * n)) k) :
      b + 2 * c * P.pow (I.cos (d + e * x)) n ≠ 0 := by
    have h0 := K.ne_zero _ _ h2
    rw [hW x h1] at h0
    have hc0 := K.ne_zero _ _ hc
    intro h
    have h3 : (4 * c) * (a + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos (d + e * x)) n ^ 2)
      = 0 := by
      linear_combination (b + 2 * c * P.pow (I.cos (d + e * x)) n) * h - he1
    exact (mul_ne_zero (mul_ne_zero (K.ne_zero _ _ h4) hc0) h0) h3
  have e2 : (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.cos (d + e * x)) n) (2 * k) :=
    (hb1.and hb2).mono fun x h => e2 ▸ K.int_defined _ _ (hz x h.1 h.2)
  refine ⟨⟨hbm, hb1, hd1⟩, fun Φ h1 => ⟨⟨⟨h4, hc⟩, Or.inl ⟨h4p, hcp⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hsq : (b + 2 * c * P.pow (I.cos (d + e * t)) n) ^ 2 =
      4 * c * (a + b * P.pow (I.cos (d + e * t)) n + c * P.pow (I.cos (d + e * t)) n ^ 2) := by
    linear_combination he1
  rw [e2, hW t hb1.self_of_nhds]
  simp only [K.pow_int] at *
  rw [zpow_mul, zpow_ofNat, hsq, mul_zpow, mul_zpow]
  field_simp

theorem rubi419r6Nondeg_holdsF_real : IntegrationNum1.rubi419r6Nondeg.HoldsF .real :=
  rubi419r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rubi419r6Nondeg_holdsF_complex : IntegrationNum1.rubi419r6Nondeg.HoldsF .complex :=
  rubi419r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

omit [CharZero 𝕜] in
/-- 4.1.2.2 #87: splitting into two integrals. -/
private theorem weightedLower_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" SineTransfer.weightedLower.conditions
      SineTransfer.weightedLower.body SineTransfer.weightedLower.result
      SineTransfer.weightedLower.integrals := by
  intro env hcs t hF
  simp [SineTransfer.weightedLower, SineTransfer.wave, SineTransfer.angle, SineTransfer.weighted,
    SineTransfer.cosine, AffineTransfer.increment, AffineTransfer.decrement,
    AffineTransfer.combine, AffineTransfer.offset, AffineTransfer.ratio, LinearParts.affine, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hi1, hn1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_shift hb20 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hb1_g : g ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hz3 : c + d * sn1 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem weightedLower_holdsF_real : SineTransfer.weightedLower.HoldsF .real :=
  weightedLower_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem weightedLower_holdsF_complex : SineTransfer.weightedLower.HoldsF .complex :=
  weightedLower_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.1.6 #14: raising `n` by 1. -/
private theorem rubi416r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi416r14Nondeg.conditions
      IntegrationNum1.rubi416r14Nondeg.body IntegrationNum1.rubi416r14Nondeg.result
      IntegrationNum1.rubi416r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hd1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi416r14Nondeg_holdsF_real : IntegrationNum1.rubi416r14Nondeg.HoldsF .real :=
  rubi416r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi416r14Nondeg_holdsF_complex : IntegrationNum1.rubi416r14Nondeg.HoldsF .complex :=
  rubi416r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.6 #27: rewriting as another integral. -/
private theorem rubi416r27Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi416r27Nondeg.conditions
      IntegrationNum1.rubi416r27Nondeg.body IntegrationNum1.rubi416r27Nondeg.result
      IntegrationNum1.rubi416r27Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r27Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  clear hb1 h1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : (b * B + c * C) * n + a * A * (n + 1) = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi416r27Nondeg_holdsF_real : IntegrationNum1.rubi416r27Nondeg.HoldsF .real :=
  rubi416r27Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi416r27Nondeg_holdsF_complex : IntegrationNum1.rubi416r27Nondeg.HoldsF .complex :=
  rubi416r27Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.6 #28: rewriting as another integral. -/
private theorem rubi416r28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi416r28Nondeg.conditions
      IntegrationNum1.rubi416r28Nondeg.body IntegrationNum1.rubi416r28Nondeg.result
      IntegrationNum1.rubi416r28Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r28Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).add_const _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  clear hb1 h1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : c * C * n + a * A * (n + 1) = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi416r28Nondeg_holdsF_real : IntegrationNum1.rubi416r28Nondeg.HoldsF .real :=
  rubi416r28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi416r28Nondeg_holdsF_complex : IntegrationNum1.rubi416r28Nondeg.HoldsF .complex :=
  rubi416r28Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.6 #29: rewriting as another integral. -/
private theorem rubi416r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi416r29Nondeg.conditions
      IntegrationNum1.rubi416r29Nondeg.body IntegrationNum1.rubi416r29Nondeg.result
      IntegrationNum1.rubi416r29Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r29Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  clear hb1 h1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : b * B * n + a * A * (n + 1) = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi416r29Nondeg_holdsF_real : IntegrationNum1.rubi416r29Nondeg.HoldsF .real :=
  rubi416r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi416r29Nondeg_holdsF_complex : IntegrationNum1.rubi416r29Nondeg.HoldsF .complex :=
  rubi416r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.6 #41: raising `n` by 1. -/
private theorem rubi416r41Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi416r41Nondeg.conditions
      IntegrationNum1.rubi416r41Nondeg.body IntegrationNum1.rubi416r41Nondeg.result
      IntegrationNum1.rubi416r41Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r41Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).fun_add
    ((((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg).add_const _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hd1.self_of_nhds
    ((((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi416r41Nondeg_holdsF_real : IntegrationNum1.rubi416r41Nondeg.HoldsF .real :=
  rubi416r41Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi416r41Nondeg_holdsF_complex : IntegrationNum1.rubi416r41Nondeg.HoldsF .complex :=
  rubi416r41Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.6 #42: raising `n` by 1. -/
private theorem rubi416r42Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi416r42Nondeg.conditions
      IntegrationNum1.rubi416r42Nondeg.body IntegrationNum1.rubi416r42Nondeg.result
      IntegrationNum1.rubi416r42Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r42Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hd1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi416r42Nondeg_holdsF_real : IntegrationNum1.rubi416r42Nondeg.HoldsF .real :=
  rubi416r42Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi416r42Nondeg_holdsF_complex : IntegrationNum1.rubi416r42Nondeg.HoldsF .complex :=
  rubi416r42Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.6 #43: raising `n` by 1. -/
private theorem rubi416r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi416r43Nondeg.conditions
      IntegrationNum1.rubi416r43Nondeg.body IntegrationNum1.rubi416r43Nondeg.result
      IntegrationNum1.rubi416r43Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r43Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).fun_add
    ((((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg).add_const _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hd1.self_of_nhds
    ((((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi416r43Nondeg_holdsF_real : IntegrationNum1.rubi416r43Nondeg.HoldsF .real :=
  rubi416r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi416r43Nondeg_holdsF_complex : IntegrationNum1.rubi416r43Nondeg.HoldsF .complex :=
  rubi416r43Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.6 #30: closed form. -/
private theorem rubi416r30Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi416r30Nondeg.conditions
      IntegrationNum1.rubi416r30Nondeg.body IntegrationNum1.rubi416r30Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r30Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "B" = B, env "C" = C, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, he1, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp' (f := fun v => b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hd1.self_of_nhds (((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).const_mul _).mul_const _).congr_deriv ?_
  have hp1 : P.pow (b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 hp1
  generalize P.pow (b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : b * cs1 + c * sn1 = z1 at *
  generalize hw1 : b ^ 2 + c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi416r30Nondeg_holdsF_real : IntegrationNum1.rubi416r30Nondeg.HoldsF .real :=
  rubi416r30Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi416r30Nondeg_holdsF_complex : IntegrationNum1.rubi416r30Nondeg.HoldsF .complex :=
  rubi416r30Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.6 #24: closed form. -/
private theorem rubi416r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi416r24Nondeg.conditions
      IntegrationNum1.rubi416r24Nondeg.body IntegrationNum1.rubi416r24Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r24Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, he2, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine (((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).congr_deriv ?_
  clear hb1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi416r24Nondeg_holdsF_real : IntegrationNum1.rubi416r24Nondeg.HoldsF .real :=
  rubi416r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi416r24Nondeg_holdsF_complex : IntegrationNum1.rubi416r24Nondeg.HoldsF .complex :=
  rubi416r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.6 #25: closed form. -/
private theorem rubi416r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi416r25Nondeg.conditions
      IntegrationNum1.rubi416r25Nondeg.body IntegrationNum1.rubi416r25Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r25Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, he2, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine ((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).add_const _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).congr_deriv ?_
  clear hb1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi416r25Nondeg_holdsF_real : IntegrationNum1.rubi416r25Nondeg.HoldsF .real :=
  rubi416r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi416r25Nondeg_holdsF_complex : IntegrationNum1.rubi416r25Nondeg.HoldsF .complex :=
  rubi416r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.6 #26: closed form. -/
private theorem rubi416r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi416r26Nondeg.conditions
      IntegrationNum1.rubi416r26Nondeg.body IntegrationNum1.rubi416r26Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r26Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, he2, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).congr_deriv ?_
  clear hb1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi416r26Nondeg_holdsF_real : IntegrationNum1.rubi416r26Nondeg.HoldsF .real :=
  rubi416r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi416r26Nondeg_holdsF_complex : IntegrationNum1.rubi416r26Nondeg.HoldsF .complex :=
  rubi416r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.6 #31: lowering `n` by 1. -/
private theorem rubi416r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi416r31Nondeg.conditions
      IntegrationNum1.rubi416r31Nondeg.body IntegrationNum1.rubi416r31Nondeg.result
      IntegrationNum1.rubi416r31Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r31Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi416r31Nondeg_holdsF_real : IntegrationNum1.rubi416r31Nondeg.HoldsF .real :=
  rubi416r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi416r31Nondeg_holdsF_complex : IntegrationNum1.rubi416r31Nondeg.HoldsF .complex :=
  rubi416r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.1.6 #32: lowering `n` by 1. -/
private theorem rubi416r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi416r32Nondeg.conditions
      IntegrationNum1.rubi416r32Nondeg.body IntegrationNum1.rubi416r32Nondeg.result
      IntegrationNum1.rubi416r32Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r32Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).add_const _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi416r32Nondeg_holdsF_real : IntegrationNum1.rubi416r32Nondeg.HoldsF .real :=
  rubi416r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi416r32Nondeg_holdsF_complex : IntegrationNum1.rubi416r32Nondeg.HoldsF .complex :=
  rubi416r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.1.6 #33: lowering `n` by 1. -/
private theorem rubi416r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi416r33Nondeg.conditions
      IntegrationNum1.rubi416r33Nondeg.body IntegrationNum1.rubi416r33Nondeg.result
      IntegrationNum1.rubi416r33Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r33Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hb1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi416r33Nondeg_holdsF_real : IntegrationNum1.rubi416r33Nondeg.HoldsF .real :=
  rubi416r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi416r33Nondeg_holdsF_complex : IntegrationNum1.rubi416r33Nondeg.HoldsF .complex :=
  rubi416r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.1.6 #5: raising `n` by 1. -/
private theorem rubi416r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi416r5Nondeg.conditions
      IntegrationNum1.rubi416r5Nondeg.body IntegrationNum1.rubi416r5Nondeg.result
      IntegrationNum1.rubi416r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hb1.self_of_nhds
    ((((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : 2 * n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi416r5Nondeg_holdsF_real : IntegrationNum1.rubi416r5Nondeg.HoldsF .real :=
  rubi416r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi416r5Nondeg_holdsF_complex : IntegrationNum1.rubi416r5Nondeg.HoldsF .complex :=
  rubi416r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.6 #9: lowering `n` by 2. -/
private theorem rubi416r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi416r9Nondeg.conditions
      IntegrationNum1.rubi416r9Nondeg.body IntegrationNum1.rubi416r9Nondeg.result
      IntegrationNum1.rubi416r9Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hd2.self_of_nhds
    ((((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-2)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 2 := by
    rw [K.pow_shift hb10 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W3 at *
  have hsc3 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi416r9Nondeg_holdsF_real : IntegrationNum1.rubi416r9Nondeg.HoldsF .real :=
  rubi416r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real real_ord

theorem rubi416r9Nondeg_holdsF_complex : IntegrationNum1.rubi416r9Nondeg.HoldsF .complex :=
  rubi416r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    complex_ord

/-- 4.1.6 #2: lowering `n` by 1. -/
private theorem rubi416r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi416r2Nondeg.conditions
      IntegrationNum1.rubi416r2Nondeg.body IntegrationNum1.rubi416r2Nondeg.result
      IntegrationNum1.rubi416r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi416r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hd1.self_of_nhds
    ((((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi416r2Nondeg_holdsF_real : IntegrationNum1.rubi416r2Nondeg.HoldsF .real :=
  rubi416r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rubi416r2Nondeg_holdsF_complex : IntegrationNum1.rubi416r2Nondeg.HoldsF .complex :=
  rubi416r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #13: raising `p` by 1. -/
private theorem rubi4111r13xNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4111r13xNondeg.conditions
      IntegrationNum1.rubi4111r13xNondeg.body IntegrationNum1.rubi4111r13xNondeg.result
      IntegrationNum1.rubi4111r13xNondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4111r13xNondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, hl1, he1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, n + (-1) = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t (n + (-1)) hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (chain (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow t (n + (-1)) = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi4111r13xNondeg_holdsF_real : IntegrationNum1.rubi4111r13xNondeg.HoldsF .real :=
  rubi4111r13xNondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    real_ord

theorem rubi4111r13xNondeg_holdsF_complex : IntegrationNum1.rubi4111r13xNondeg.HoldsF .complex :=
  rubi4111r13xNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

omit [CharZero 𝕜] in
/-- 4.1.11 #14: raising `p` by 1. -/
private theorem rubi4111r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi4111r14Nondeg.conditions
      IntegrationNum1.rubi4111r14Nondeg.body IntegrationNum1.rubi4111r14Nondeg.result
      IntegrationNum1.rubi4111r14Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi4111r14Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, hl1, he1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, n + (-1) = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t (n + (-1)) hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (chain (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow t (n + (-1)) = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi4111r14Nondeg_holdsF_real : IntegrationNum1.rubi4111r14Nondeg.HoldsF .real :=
  rubi4111r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    real_ord

theorem rubi4111r14Nondeg_holdsF_complex : IntegrationNum1.rubi4111r14Nondeg.HoldsF .complex :=
  rubi4111r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

omit [CharZero 𝕜] in
/-- 4.1.2.1 #92: splitting into two integrals. -/
private theorem releaseLower_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" SineTransfer.releaseLower.conditions
      SineTransfer.releaseLower.body SineTransfer.releaseLower.result
      SineTransfer.releaseLower.integrals := by
  intro env hcs t hF
  simp [SineTransfer.releaseLower, SineTransfer.wavePair, SineTransfer.wave, SineTransfer.angle,
    AffineTransfer.increment, AffineTransfer.decrement, AffineTransfer.combine,
    AffineTransfer.offset, AffineTransfer.ratio, LinearParts.affine, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hz2 : c + d * sn1 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem releaseLower_holdsF_real : SineTransfer.releaseLower.HoldsF .real :=
  releaseLower_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem releaseLower_holdsF_complex : SineTransfer.releaseLower.HoldsF .complex :=
  releaseLower_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.1.10 #14: splitting into two integrals. -/
private theorem r4110c14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Lp40Elementary.r4110c14.conditions
      Lp40Elementary.r4110c14.body Lp40Elementary.r4110c14.result
      Lp40Elementary.r4110c14.integrals := by
  intro env _ t hF
  simp [Lp40Elementary.r4110c14, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hb1 h1 h2
  have hx1 := fc.double (2 * e + f * t) (e + f * t * 2⁻¹) (by field_simp)
  have hsc0 := fc.sq (e + f * t * 2⁻¹)
  generalize I.sin (e + f * t * 2⁻¹) = sn1 at *
  generalize I.cos (e + f * t * 2⁻¹) = cs1 at *
  have hsc2 := fc.sq (2 * e + f * t)
  generalize I.sin (2 * e + f * t) = sn2 at *
  generalize I.cos (2 * e + f * t) = cs2 at *
  generalize P.pow (c + d * t) m = W1 at *
  generalize hz1 : c + d * t = z1 at *
  field_simp
  subst hz1
  grind

theorem r4110c14_holdsF_real : Lp40Elementary.r4110c14.HoldsF .real :=
  r4110c14_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem r4110c14_holdsF_complex : Lp40Elementary.r4110c14.HoldsF .complex :=
  r4110c14_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end OSR.Rubi.Section4_1_5
