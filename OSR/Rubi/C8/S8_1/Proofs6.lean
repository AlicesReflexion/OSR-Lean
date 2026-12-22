module

public import OSR.Rubi.C8.S8_1.Stated
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: proofs (core v2 layout, docs/core-v2.md)

`Erf`, `Erfc`, and `Erfi` of `a + b x`: the functions themselves, their squares, and the products
with a
power of `x`.  The proofs hold in any interpretation with the laws of the elementary functions; the
statements over ℝ and over ℂ are instances. -/

namespace OSR.Rubi.S8_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

omit [CharZero 𝕜] in
/-- RUBI 8.1 #1, in any interpretation with these laws. -/
theorem rule1_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hE : IsErf I G) :
    AntiderivHoldsUnderF I P "x" rule1.conditions rule1.body rule1.result := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hE.head, hE.dom, K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne, C.exp_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := affine_deriv' (a := a) (b := b) (t := t)
  have hg := hE.comp hu
  have he := exp_inv_comp C (hu.fun_pow 2)
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #1, over ℝ. -/
theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads, Heads.erf], fun E hE => rule1_holdsF (PowerCalc.realWith E)
      (FunCalc.realWith E) (SignCalc.real E)
    (IsErf.real (by simp [rule1.heads]) hE)⟩

/-- RUBI 8.1 #1, over ℂ. -/
theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads, Heads.erf], fun E hE => rule1_holdsF (PowerCalc.complexWith E)
      (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErf.complex (by simp [rule1.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #2, in any interpretation with these laws. -/
theorem rule2_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) :
    AntiderivHoldsUnderF I P "x" rule2.conditions rule2.body rule2.result := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hEc.head, hEc.dom, K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne, C.exp_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := affine_deriv' (a := a) (b := b) (t := t)
  have hg := hEc.comp hu
  have he := exp_inv_comp C (hu.fun_pow 2)
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #2, over ℝ. -/
theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads, Heads.erfc], fun E hE => rule2_holdsF (PowerCalc.realWith E)
      (FunCalc.realWith E) (SignCalc.real E)
    (IsErfc.real (by simp [rule2.heads]) hE)⟩

/-- RUBI 8.1 #2, over ℂ. -/
theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads, Heads.erfc], fun E hE => rule2_holdsF (PowerCalc.complexWith E)
      (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErfc.complex (by simp [rule2.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #3, in any interpretation with these laws. -/
theorem rule3_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) :
    AntiderivHoldsUnderF I P "x" rule3.conditions rule3.body rule3.result := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hEi.head, hEi.dom, K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := affine_deriv' (a := a) (b := b) (t := t)
  have hg := hEi.comp hu
  have he := exp_comp C (hu.fun_pow 2)
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #3, over ℝ. -/
theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.erfi], fun E hE => rule3_holdsF (PowerCalc.realWith E)
      (FunCalc.realWith E) (SignCalc.real E)
    (IsErfi.real (by simp [rule3.heads]) hE)⟩

/-- RUBI 8.1 #3, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.erfi], fun E hE => rule3_holdsF (PowerCalc.complexWith E)
      (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErfi.complex (by simp [rule3.heads]) hE)⟩

/-- RUBI 8.1 #4, in any interpretation with these laws. -/
theorem rule4_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hE : IsErf I G) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom,
      K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne, C.exp_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := affine_deriv' (a := a) (b := b) (t := t)
  have hg := hE.comp hu
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #4, over ℝ. -/
theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.erf], fun E hE => rule4_holdsF (PowerCalc.realWith E)
      (FunCalc.realWith E) (SignCalc.real E)
    (IsErf.real (by simp [rule4.heads]) hE)⟩

/-- RUBI 8.1 #4, over ℂ. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.erf], fun E hE => rule4_holdsF (PowerCalc.complexWith E)
      (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErf.complex (by simp [rule4.heads]) hE)⟩

/-- RUBI 8.1 #5, in any interpretation with these laws. -/
theorem rule5_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEc.head, hEc.dom,
      K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne, C.exp_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := affine_deriv' (a := a) (b := b) (t := t)
  have hg := hEc.comp hu
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #5, over ℝ. -/
theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.erfc], fun E hE => rule5_holdsF (PowerCalc.realWith E)
      (FunCalc.realWith E) (SignCalc.real E)
    (IsErfc.real (by simp [rule5.heads]) hE)⟩

/-- RUBI 8.1 #5, over ℂ. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.erfc], fun E hE => rule5_holdsF (PowerCalc.complexWith E)
      (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErfc.complex (by simp [rule5.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #6, in any interpretation with these laws. -/
theorem rule6_holdsF (K : PowerCalc I P)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEi.head, hEi.dom,
      K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := ‹_›
  have hu := affine_deriv' (a := a) (b := b) (t := t)
  have hg := hEi.comp hu
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #6, over ℝ. -/
theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads, Heads.erfi], fun E hE => rule6_holdsF (PowerCalc.realWith E)
      (SignCalc.real E)
    (IsErfi.real (by simp [rule6.heads]) hE)⟩

/-- RUBI 8.1 #6, over ℂ. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.erfi], fun E hE => rule6_holdsF (PowerCalc.complexWith E)
      (SignCalc.complex E)
    (IsErfi.complex (by simp [rule6.heads]) hE)⟩

/-- RUBI 8.1 #13, in any interpretation with these laws. -/
theorem rule13_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hE : IsErf I G) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom,
      I.toInt?_eq,
    K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne, C.exp_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_affine1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hE.comp (affine_deriv' (a := a) (b := b) (t := t))
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #13, over ℝ. -/
theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads, Heads.erf], fun E hE => rule13_holdsF (PowerCalc.realWith E)
      (FunCalc.realWith E) (SignCalc.real E)
    (IsErf.real (by simp [rule13.heads]) hE)⟩

/-- RUBI 8.1 #13, over ℂ. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads, Heads.erf], fun E hE => rule13_holdsF (PowerCalc.complexWith E)
      (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErf.complex (by simp [rule13.heads]) hE)⟩

/-- RUBI 8.1 #14, in any interpretation with these laws. -/
theorem rule14_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEc.head, hEc.dom,
      I.toInt?_eq,
    K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne, C.exp_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_affine1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hEc.comp (affine_deriv' (a := a) (b := b) (t := t))
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #14, over ℝ. -/
theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads, Heads.erfc], fun E hE => rule14_holdsF (PowerCalc.realWith E)
      (FunCalc.realWith E) (SignCalc.real E)
    (IsErfc.real (by simp [rule14.heads]) hE)⟩

/-- RUBI 8.1 #14, over ℂ. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads, Heads.erfc], fun E hE => rule14_holdsF (PowerCalc.complexWith
      E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErfc.complex (by simp [rule14.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #15, in any interpretation with these laws. -/
theorem rule15_holdsF (K : PowerCalc I P)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEi.head, hEi.dom,
      I.toInt?_eq,
    K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := fun e => ‹¬m = -1› (eq_neg_of_add_eq_zero_left e)
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_affine1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hEi.comp (affine_deriv' (a := a) (b := b) (t := t))
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #15, over ℝ. -/
theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads, Heads.erfi], fun E hE => rule15_holdsF (PowerCalc.realWith E)
      (SignCalc.real E)
    (IsErfi.real (by simp [rule15.heads]) hE)⟩

/-- RUBI 8.1 #15, over ℂ. -/
theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads, Heads.erfi], fun E hE => rule15_holdsF (PowerCalc.complexWith
      E) (SignCalc.complex E)
    (IsErfi.complex (by simp [rule15.heads]) hE)⟩

/-- RUBI 8.1 #16, in any interpretation with these laws. -/
theorem rule16_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hE : IsErf I G) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom,
      I.toInt?_eq,
    K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne' ‹I.lt 0 m ∨ I.lt _ 0›
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hE.comp (linear_deriv (b := b) (t := t))
  beta_reduce at hg
  rw [← C.exp_neg, show -(b * t) ^ 2 = -(b ^ 2 * t ^ 2) by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #16, over ℝ. -/
theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads, Heads.erf], fun E hE => rule16_holdsF (PowerCalc.realWith E)
      (FunCalc.realWith E) (SignCalc.real E)
    (IsErf.real (by simp [rule16.heads]) hE)⟩

/-- RUBI 8.1 #16, over ℂ. -/
theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads, Heads.erf], fun E hE => rule16_holdsF (PowerCalc.complexWith E)
      (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErf.complex (by simp [rule16.heads]) hE)⟩

/-- RUBI 8.1 #17, in any interpretation with these laws. -/
theorem rule17_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  intro env hcs t hF
  simp [rule17, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEc.head, hEc.dom,
      I.toInt?_eq,
    K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne' ‹I.lt 0 m ∨ I.lt _ 0›
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hEc.comp (linear_deriv (b := b) (t := t))
  beta_reduce at hg
  rw [← C.exp_neg, show -(b * t) ^ 2 = -(b ^ 2 * t ^ 2) by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #17, over ℝ. -/
theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads, Heads.erfc], fun E hE => rule17_holdsF (PowerCalc.realWith E)
      (FunCalc.realWith E) (SignCalc.real E)
    (IsErfc.real (by simp [rule17.heads]) hE)⟩

/-- RUBI 8.1 #17, over ℂ. -/
theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads, Heads.erfc], fun E hE => rule17_holdsF (PowerCalc.complexWith
      E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErfc.complex (by simp [rule17.heads]) hE)⟩

/-- RUBI 8.1 #18, in any interpretation with these laws. -/
theorem rule18_holdsF (K : PowerCalc I P)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEi.head, hEi.dom,
      I.toInt?_eq,
    K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne' ‹I.lt 0 m ∨ I.lt _ 0›
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hEi.comp (linear_deriv (b := b) (t := t))
  beta_reduce at hg
  rw [show (b * t) ^ 2 = b ^ 2 * t ^ 2 by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

/-- RUBI 8.1 #18, over ℝ. -/
theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads, Heads.erfi], fun E hE => rule18_holdsF (PowerCalc.realWith E)
      (SignCalc.real E)
    (IsErfi.real (by simp [rule18.heads]) hE)⟩

/-- RUBI 8.1 #18, over ℂ. -/
theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads, Heads.erfi], fun E hE => rule18_holdsF (PowerCalc.complexWith
      E) (SignCalc.complex E)
    (IsErfi.complex (by simp [rule18.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #19, in any interpretation with these laws. -/
theorem rule19_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hE : IsErf I G) :
    AntiderivSubstHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals
        rule19.substs := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, hE.head,
      hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two]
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

/-- RUBI 8.1 #19, over ℝ. -/
theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads, Heads.erf], fun E hE => rule19_holdsF (PowerCalc.realWith E)
    (IsErf.real (by simp [rule19.heads]) hE)⟩

/-- RUBI 8.1 #19, over ℂ. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads, Heads.erf], fun E hE => rule19_holdsF (PowerCalc.complexWith E)
    (IsErf.complex (by simp [rule19.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #20, in any interpretation with these laws. -/
theorem rule20_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) :
    AntiderivSubstHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals
        rule20.substs := by
  intro env hcs t hF
  simp [rule20, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, hEc.head,
      hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two]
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

/-- RUBI 8.1 #20, over ℝ. -/
theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.erfc], fun E hE => rule20_holdsF (PowerCalc.realWith E)
    (IsErfc.real (by simp [rule20.heads]) hE)⟩

/-- RUBI 8.1 #20, over ℂ. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.erfc], fun E hE => rule20_holdsF (PowerCalc.complexWith
      E)
    (IsErfc.complex (by simp [rule20.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #21, in any interpretation with these laws. -/
theorem rule21_holdsF (K : PowerCalc I P) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) :
    AntiderivSubstHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals
        rule21.substs := by
  intro env hcs t hF
  simp [rule21, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, hEi.head,
      hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two]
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

/-- RUBI 8.1 #21, over ℝ. -/
theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads, Heads.erfi], fun E hE => rule21_holdsF (PowerCalc.realWith E)
    (IsErfi.real (by simp [rule21.heads]) hE)⟩

/-- RUBI 8.1 #21, over ℂ. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads, Heads.erfi], fun E hE => rule21_holdsF (PowerCalc.complexWith
      E)
    (IsErfi.complex (by simp [rule21.heads]) hE)⟩

end

end OSR.Rubi.S8_1
