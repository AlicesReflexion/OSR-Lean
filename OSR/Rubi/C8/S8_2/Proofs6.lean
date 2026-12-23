module

public import OSR.Rubi.C8.S8_2.Stated
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.HypergeometricIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 8.2: proofs (core v2 layout, docs/core-v2.md)

`FresnelS` and `FresnelC` of `a + b x`: the functions themselves, their squares, and the products with a
power of `x`; over ℂ also their form in `Erf`. -/

namespace OSR.Rubi.S8_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 8.2 #1, in any interpretation with these laws. -/
theorem rule1_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivHoldsUnderF I P "x" rule1.conditions rule1.body rule1.result := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := affine_deriv' (a := a) (b := b) (t := t)
  have hg := hS.comp hu
  have hw := (hu.fun_pow 2).const_mul (I.pi * 2⁻¹)
  have hc := cos_comp C hw
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have hπ := S.pi_ne
  field_simp
  ring

/-- RUBI 8.2 #1, over ℝ. -/
theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads, Heads.fresnelS], fun E hE => rule1_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelS.real (by simp [rule1.heads]) hE)⟩

/-- RUBI 8.2 #1, over ℂ. -/
theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads, Heads.fresnelS], fun E hE => rule1_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelS.complex (by simp [rule1.heads]) hE)⟩

/-- RUBI 8.2 #2, in any interpretation with these laws. -/
theorem rule2_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivHoldsUnderF I P "x" rule2.conditions rule2.body rule2.result := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := affine_deriv' (a := a) (b := b) (t := t)
  have hg := hC.comp hu
  have hw := (hu.fun_pow 2).const_mul (I.pi * 2⁻¹)
  have hs := sin_comp C hw
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have hπ := S.pi_ne
  field_simp
  ring

/-- RUBI 8.2 #2, over ℝ. -/
theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads, Heads.fresnelC], fun E hE => rule2_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelC.real (by simp [rule2.heads]) hE)⟩

/-- RUBI 8.2 #2, over ℂ. -/
theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads, Heads.fresnelC], fun E hE => rule2_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelC.complex (by simp [rule2.heads]) hE)⟩

/-- RUBI 8.2 #3, in any interpretation with these laws. -/
theorem rule3_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := affine_deriv' (a := a) (b := b) (t := t)
  have hg := hS.comp hu
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #3, over ℝ. -/
theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.fresnelS], fun E hE => rule3_holdsF (PowerCalc.realWith E)
    (IsFresnelS.real (by simp [rule3.heads]) hE)⟩

/-- RUBI 8.2 #3, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.fresnelS], fun E hE => rule3_holdsF (PowerCalc.complexWith E)
    (IsFresnelS.complex (by simp [rule3.heads]) hE)⟩

/-- RUBI 8.2 #4, in any interpretation with these laws. -/
theorem rule4_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := affine_deriv' (a := a) (b := b) (t := t)
  have hg := hC.comp hu
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #4, over ℝ. -/
theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.fresnelC], fun E hE => rule4_holdsF (PowerCalc.realWith E)
    (IsFresnelC.real (by simp [rule4.heads]) hE)⟩

/-- RUBI 8.2 #4, over ℂ. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.fresnelC], fun E hE => rule4_holdsF (PowerCalc.complexWith E)
    (IsFresnelC.complex (by simp [rule4.heads]) hE)⟩

/-- RUBI 8.2 #7, in any interpretation with these laws. -/
theorem rule7_holdsF (K : PowerCalc I P)
    (S : SignCalc I) {G0 G1 : 𝕜 → 𝕜} (hE : IsErf I G0) (hS : IsFresnelS I G1) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hconv : ∀ z, G1 z = (1 + ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + ι) * z) +
      (1 + -ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + -ι) * z)) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  intro env hcs t hF
  simp [rule7, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, hS.head, hS.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne]
    at hcs hF ⊢
  generalize env "b" = b at *
  refine ⟨hF, fun Φ H1 H2 => ?_⟩
  deriv_sum
  rw [hconv, show I.root I.pi 2 * 2⁻¹ * (1 + ι) * (b * t) = I.root I.pi 2 * 2⁻¹ * (1 + ι) * b * t by ring,
    show I.root I.pi 2 * 2⁻¹ * (1 + -ι) * (b * t) =
      I.root I.pi 2 * 2⁻¹ * (1 + -ι) * b * t by ring]
  ring

/-- RUBI 8.2 #7, over ℂ. -/
theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads, Heads.imaginaryUnit, Heads.erf, Heads.fresnelS], fun E hE => rule7_holdsF (PowerCalc.complexWith E) (SignCalc.complex E)
    (IsErf.complex (by simp [rule7.heads]) hE) (IsFresnelS.complex (by simp [rule7.heads]) hE) (imaginaryUnit_complex (by simp [rule7.heads]) hE).1 (imaginaryUnit_complex (by simp [rule7.heads]) hE).2 (complexFresnelS_erf _)⟩

/-- RUBI 8.2 #8, in any interpretation with these laws. -/
theorem rule8_holdsF (K : PowerCalc I P)
    (S : SignCalc I) {G0 G1 : 𝕜 → 𝕜} (hE : IsErf I G0) (hC : IsFresnelC I G1) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hconv : ∀ z, G1 z = (1 + -ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + ι) * z) +
      (1 + ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + -ι) * z)) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, hC.head, hC.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne]
    at hcs hF ⊢
  generalize env "b" = b at *
  refine ⟨hF, fun Φ H1 H2 => ?_⟩
  deriv_sum
  rw [hconv, show I.root I.pi 2 * 2⁻¹ * (1 + ι) * (b * t) = I.root I.pi 2 * 2⁻¹ * (1 + ι) * b * t by ring,
    show I.root I.pi 2 * 2⁻¹ * (1 + -ι) * (b * t) =
      I.root I.pi 2 * 2⁻¹ * (1 + -ι) * b * t by ring]
  ring

/-- RUBI 8.2 #8, over ℂ. -/
theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.imaginaryUnit, Heads.erf, Heads.fresnelC], fun E hE => rule8_holdsF (PowerCalc.complexWith E) (SignCalc.complex E)
    (IsErf.complex (by simp [rule8.heads]) hE) (IsFresnelC.complex (by simp [rule8.heads]) hE) (imaginaryUnit_complex (by simp [rule8.heads]) hE).1 (imaginaryUnit_complex (by simp [rule8.heads]) hE).2 (complexFresnelC_erf _)⟩

/-- RUBI 8.2 #9, in any interpretation with these laws. -/
theorem rule9_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  intro env hcs t hF
  simp [rule9, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_scale1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hS.comp (linear_deriv (b := b) (t := t))
  beta_reduce at hg
  rw [show I.pi * 2⁻¹ * (b * t) ^ 2 = I.pi * 2⁻¹ * b ^ 2 * t ^ 2 by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #9, over ℝ. -/
theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads, Heads.fresnelS], fun E hE => rule9_holdsF (PowerCalc.realWith E)
    (IsFresnelS.real (by simp [rule9.heads]) hE)⟩

/-- RUBI 8.2 #9, over ℂ. -/
theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads, Heads.fresnelS], fun E hE => rule9_holdsF (PowerCalc.complexWith E)
    (IsFresnelS.complex (by simp [rule9.heads]) hE)⟩

/-- RUBI 8.2 #10, in any interpretation with these laws. -/
theorem rule10_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  intro env hcs t hF
  simp [rule10, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_scale1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hC.comp (linear_deriv (b := b) (t := t))
  beta_reduce at hg
  rw [show I.pi * 2⁻¹ * (b * t) ^ 2 = I.pi * 2⁻¹ * b ^ 2 * t ^ 2 by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #10, over ℝ. -/
theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads, Heads.fresnelC], fun E hE => rule10_holdsF (PowerCalc.realWith E)
    (IsFresnelC.real (by simp [rule10.heads]) hE)⟩

/-- RUBI 8.2 #10, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads, Heads.fresnelC], fun E hE => rule10_holdsF (PowerCalc.complexWith E)
    (IsFresnelC.complex (by simp [rule10.heads]) hE)⟩

/-- RUBI 8.2 #11, in any interpretation with these laws. -/
theorem rule11_holdsF (K : PowerCalc I P)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne (.inl ‹_›)
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_affine1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hS.comp (affine_deriv' (a := a) (b := b) (t := t))
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #11, over ℝ. -/
theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads, Heads.fresnelS], fun E hE => rule11_holdsF (PowerCalc.realWith E) (SignCalc.real E)
    (IsFresnelS.real (by simp [rule11.heads]) hE)⟩

/-- RUBI 8.2 #11, over ℂ. -/
theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads, Heads.fresnelS], fun E hE => rule11_holdsF (PowerCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelS.complex (by simp [rule11.heads]) hE)⟩

/-- RUBI 8.2 #12, in any interpretation with these laws. -/
theorem rule12_holdsF (K : PowerCalc I P)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne (.inl ‹_›)
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_affine1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hC.comp (affine_deriv' (a := a) (b := b) (t := t))
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #12, over ℝ. -/
theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads, Heads.fresnelC], fun E hE => rule12_holdsF (PowerCalc.realWith E) (SignCalc.real E)
    (IsFresnelC.real (by simp [rule12.heads]) hE)⟩

/-- RUBI 8.2 #12, over ℂ. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads, Heads.fresnelC], fun E hE => rule12_holdsF (PowerCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelC.complex (by simp [rule12.heads]) hE)⟩

/-- RUBI 8.2 #13, in any interpretation with these laws. -/
theorem rule13_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hS.comp (linear_deriv (b := b) (t := t))
  beta_reduce at hg
  rw [show I.pi * 2⁻¹ * (b * t) ^ 2 = I.pi * 2⁻¹ * b ^ 2 * t ^ 2 by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #13, over ℝ. -/
theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads, Heads.fresnelS], fun E hE => rule13_holdsF (PowerCalc.realWith E)
    (IsFresnelS.real (by simp [rule13.heads]) hE)⟩

/-- RUBI 8.2 #13, over ℂ. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads, Heads.fresnelS], fun E hE => rule13_holdsF (PowerCalc.complexWith E)
    (IsFresnelS.complex (by simp [rule13.heads]) hE)⟩

/-- RUBI 8.2 #14, in any interpretation with these laws. -/
theorem rule14_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hC.comp (linear_deriv (b := b) (t := t))
  beta_reduce at hg
  rw [show I.pi * 2⁻¹ * (b * t) ^ 2 = I.pi * 2⁻¹ * b ^ 2 * t ^ 2 by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

/-- RUBI 8.2 #14, over ℝ. -/
theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads, Heads.fresnelC], fun E hE => rule14_holdsF (PowerCalc.realWith E)
    (IsFresnelC.real (by simp [rule14.heads]) hE)⟩

/-- RUBI 8.2 #14, over ℂ. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads, Heads.fresnelC], fun E hE => rule14_holdsF (PowerCalc.complexWith E)
    (IsFresnelC.complex (by simp [rule14.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.2 #15, in any interpretation with these laws. -/
theorem rule15_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivSubstHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals rule15.substs := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  obtain ⟨n, rfl⟩ := ‹∃ n : ℤ, m = n›
  have hb : b ≠ 0 := ‹_›
  have hx := K.ne_zero _ _ hF.self_of_nhds
  have e : b * c + -(a * d) + d * (a + b * t) = b * (c + d * t) := by ring
  have e1 : ((n : 𝕜) + 1) = ((n + 1 : ℤ) : 𝕜) := by push_cast; rfl
  refine ⟨K.defined_affine_nhds (K.int_defined _ _ (e ▸ mul_ne_zero hb hx)), fun Φ H1 =>
    ⟨⟨e1 ▸ K.int_defined _ _ hb, .inl ?_⟩, ?_⟩⟩
  · rw [e1, K.pow_int]; exact zpow_ne_zero _ hb
  have H := (H1.comp t affine_deriv').const_mul (P.pow b (n + 1))⁻¹
  refine H.congr_deriv ?_
  rw [e, e1, K.pow_int, K.pow_int, K.pow_int, mul_zpow, zpow_add_one₀ hb]
  have h3 := zpow_ne_zero n hb
  field_simp

/-- RUBI 8.2 #15, over ℝ. -/
theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads, Heads.fresnelS], fun E hE => rule15_holdsF (PowerCalc.realWith E)
    (IsFresnelS.real (by simp [rule15.heads]) hE)⟩

/-- RUBI 8.2 #15, over ℂ. -/
theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads, Heads.fresnelS], fun E hE => rule15_holdsF (PowerCalc.complexWith E)
    (IsFresnelS.complex (by simp [rule15.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.2 #16, in any interpretation with these laws. -/
theorem rule16_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivSubstHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals rule16.substs := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  obtain ⟨n, rfl⟩ := ‹∃ n : ℤ, m = n›
  have hb : b ≠ 0 := ‹_›
  have hx := K.ne_zero _ _ hF.self_of_nhds
  have e : b * c + -(a * d) + d * (a + b * t) = b * (c + d * t) := by ring
  have e1 : ((n : 𝕜) + 1) = ((n + 1 : ℤ) : 𝕜) := by push_cast; rfl
  refine ⟨K.defined_affine_nhds (K.int_defined _ _ (e ▸ mul_ne_zero hb hx)), fun Φ H1 =>
    ⟨⟨e1 ▸ K.int_defined _ _ hb, .inl ?_⟩, ?_⟩⟩
  · rw [e1, K.pow_int]; exact zpow_ne_zero _ hb
  have H := (H1.comp t affine_deriv').const_mul (P.pow b (n + 1))⁻¹
  refine H.congr_deriv ?_
  rw [e, e1, K.pow_int, K.pow_int, K.pow_int, mul_zpow, zpow_add_one₀ hb]
  have h3 := zpow_ne_zero n hb
  field_simp

/-- RUBI 8.2 #16, over ℝ. -/
theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads, Heads.fresnelC], fun E hE => rule16_holdsF (PowerCalc.realWith E)
    (IsFresnelC.real (by simp [rule16.heads]) hE)⟩

/-- RUBI 8.2 #16, over ℂ. -/
theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads, Heads.fresnelC], fun E hE => rule16_holdsF (PowerCalc.complexWith E)
    (IsFresnelC.complex (by simp [rule16.heads]) hE)⟩

/-- RUBI 8.2 #19, in any interpretation with these laws. -/
theorem rule19_holdsF (K : PowerCalc I P)
    (S : SignCalc I) {G0 G1 : 𝕜 → 𝕜} (hE : IsErf I G0) (hS : IsFresnelS I G1) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hconv : ∀ z, G1 z = (1 + ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + ι) * z) +
      (1 + -ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + -ι) * z)) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, hS.head, hS.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hconv, show I.root I.pi 2 * 2⁻¹ * (1 + ι) * (b * t) = I.root I.pi 2 * 2⁻¹ * (1 + ι) * b * t by ring,
    show I.root I.pi 2 * 2⁻¹ * (1 + -ι) * (b * t) =
      I.root I.pi 2 * 2⁻¹ * (1 + -ι) * b * t by ring]
  ring

/-- RUBI 8.2 #19, over ℂ. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads, Heads.imaginaryUnit, Heads.erf, Heads.fresnelS], fun E hE => rule19_holdsF (PowerCalc.complexWith E) (SignCalc.complex E)
    (IsErf.complex (by simp [rule19.heads]) hE) (IsFresnelS.complex (by simp [rule19.heads]) hE) (imaginaryUnit_complex (by simp [rule19.heads]) hE).1 (imaginaryUnit_complex (by simp [rule19.heads]) hE).2 (complexFresnelS_erf _)⟩

/-- RUBI 8.2 #20, in any interpretation with these laws. -/
theorem rule20_holdsF (K : PowerCalc I P)
    (S : SignCalc I) {G0 G1 : 𝕜 → 𝕜} (hE : IsErf I G0) (hC : IsFresnelC I G1) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hconv : ∀ z, G1 z = (1 + -ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + ι) * z) +
      (1 + ι) * 4⁻¹ * G0 (I.root I.pi 2 * 2⁻¹ * (1 + -ι) * z)) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  intro env hcs t hF
  simp [rule20, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, hC.head, hC.dom, hi, hid, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hconv, show I.root I.pi 2 * 2⁻¹ * (1 + ι) * (b * t) = I.root I.pi 2 * 2⁻¹ * (1 + ι) * b * t by ring,
    show I.root I.pi 2 * 2⁻¹ * (1 + -ι) * (b * t) =
      I.root I.pi 2 * 2⁻¹ * (1 + -ι) * b * t by ring]
  ring

/-- RUBI 8.2 #20, over ℂ. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.imaginaryUnit, Heads.erf, Heads.fresnelC], fun E hE => rule20_holdsF (PowerCalc.complexWith E) (SignCalc.complex E)
    (IsErf.complex (by simp [rule20.heads]) hE) (IsFresnelC.complex (by simp [rule20.heads]) hE) (imaginaryUnit_complex (by simp [rule20.heads]) hE).1 (imaginaryUnit_complex (by simp [rule20.heads]) hE).2 (complexFresnelC_erf _)⟩

end

end OSR.Rubi.S8_2
