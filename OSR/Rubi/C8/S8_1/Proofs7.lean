module

public import OSR.Rubi.C8.S8_1.Stated
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.HypergeometricIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: proofs (core v2 layout, docs/core-v2.md)

Products of `e^(c + d x^2)`, a power of `x`, and `Erf`, `Erfc`, or `Erfi` of `a + b x`, in any
interpretation with the laws of the elementary functions. -/

namespace OSR.Rubi.S8_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 8.1 #25, in any interpretation with these laws. -/
theorem rule25_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hE : IsErf I G) :
    AntiderivSubstHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals rule25.substs := by
  intro env hcs t hF
  simp [rule25, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  subst d
  have hg := hE.comp (linear_deriv (b := b) (t := t))
  refine ⟨defined_nhds K hF.self_of_nhds, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := H1.comp t hg
  simp only [Function.comp_def] at H
  deriv_sum
  rw [exp_of_sub C (show c + -b ^ 2 * t ^ 2 = c - (b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #25, over ℝ. -/
theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads, Heads.erf], fun E hE => rule25_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsErf.real (by simp [rule25.heads]) hE)⟩

/-- RUBI 8.1 #25, over ℂ. -/
theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads, Heads.erf], fun E hE => rule25_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErf.complex (by simp [rule25.heads]) hE)⟩

/-- RUBI 8.1 #26, in any interpretation with these laws. -/
theorem rule26_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) :
    AntiderivSubstHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals rule26.substs := by
  intro env hcs t hF
  simp [rule26, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  subst d
  have hg := hEc.comp (linear_deriv (b := b) (t := t))
  refine ⟨defined_nhds K hF.self_of_nhds, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := H1.comp t hg
  simp only [Function.comp_def] at H
  deriv_sum
  rw [exp_of_sub C (show c + -b ^ 2 * t ^ 2 = c - (b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #26, over ℝ. -/
theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads, Heads.erfc], fun E hE => rule26_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsErfc.real (by simp [rule26.heads]) hE)⟩

/-- RUBI 8.1 #26, over ℂ. -/
theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads, Heads.erfc], fun E hE => rule26_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErfc.complex (by simp [rule26.heads]) hE)⟩

/-- RUBI 8.1 #27, in any interpretation with these laws. -/
theorem rule27_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) :
    AntiderivSubstHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals rule27.substs := by
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  subst d
  have hg := hEi.comp (linear_deriv (b := b) (t := t))
  refine ⟨defined_nhds K hF.self_of_nhds, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := H1.comp t hg
  simp only [Function.comp_def] at H
  deriv_sum
  rw [exp_of_add C (show c + b ^ 2 * t ^ 2 = c + (b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #27, over ℝ. -/
theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads, Heads.erfi], fun E hE => rule27_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsErfi.real (by simp [rule27.heads]) hE)⟩

/-- RUBI 8.1 #27, over ℂ. -/
theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads, Heads.erfi], fun E hE => rule27_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErfi.complex (by simp [rule27.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #29, in any interpretation with these laws. -/
theorem rule29_holdsF (K : PowerCalc I P) {G0 G1 : 𝕜 → 𝕜} (hE : IsErf I G0) (hEc : IsErfc I G1)
    (hs : ∀ z, G1 z = 1 - G0 z) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  intro env hcs t hF
  simp [rule29, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [hs]
  ring

/-- RUBI 8.1 #29, over ℝ. -/
theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads, Heads.erf, Heads.erfc], fun E hE => rule29_holdsF (PowerCalc.realWith E)
    (IsErf.real (by simp [rule29.heads]) hE) (IsErfc.real (by simp [rule29.heads]) hE) (fun _ => rfl)⟩

/-- RUBI 8.1 #29, over ℂ. -/
theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads, Heads.erf, Heads.erfc], fun E hE => rule29_holdsF (PowerCalc.complexWith E)
    (IsErf.complex (by simp [rule29.heads]) hE) (IsErfc.complex (by simp [rule29.heads]) hE) (fun _ => rfl)⟩

/-- RUBI 8.1 #34, in any interpretation with these laws. -/
theorem rule34_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hE : IsErf I G) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  intro env hcs t hF
  simp [rule34, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hg := hE.comp (affine_deriv' (a := a) (b := b) (t := t))
  have he := exp_comp C (square_deriv' (a := c) (b := d) (t := t))
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  rw [exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #34, over ℝ. -/
theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads, Heads.erf], fun E hE => rule34_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsErf.real (by simp [rule34.heads]) hE)⟩

/-- RUBI 8.1 #34, over ℂ. -/
theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads, Heads.erf], fun E hE => rule34_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErf.complex (by simp [rule34.heads]) hE)⟩

/-- RUBI 8.1 #35, in any interpretation with these laws. -/
theorem rule35_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  intro env hcs t hF
  simp [rule35, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hg := hEc.comp (affine_deriv' (a := a) (b := b) (t := t))
  have he := exp_comp C (square_deriv' (a := c) (b := d) (t := t))
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  rw [exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #35, over ℝ. -/
theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads, Heads.erfc], fun E hE => rule35_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsErfc.real (by simp [rule35.heads]) hE)⟩

/-- RUBI 8.1 #35, over ℂ. -/
theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨by simp [Supported, rule35.heads, Heads.erfc], fun E hE => rule35_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErfc.complex (by simp [rule35.heads]) hE)⟩

/-- RUBI 8.1 #36, in any interpretation with these laws. -/
theorem rule36_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  intro env hcs t hF
  simp [rule36, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hg := hEi.comp (affine_deriv' (a := a) (b := b) (t := t))
  have he := exp_comp C (square_deriv' (a := c) (b := d) (t := t))
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  rw [exp_of_add C (show a ^ 2 + c + 2 * a * b * t + (b ^ 2 + d) * t ^ 2 =
    c + d * t ^ 2 + (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #36, over ℝ. -/
theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨by simp [Supported, rule36.heads, Heads.erfi], fun E hE => rule36_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsErfi.real (by simp [rule36.heads]) hE)⟩

/-- RUBI 8.1 #36, over ℂ. -/
theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨by simp [Supported, rule36.heads, Heads.erfi], fun E hE => rule36_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErfi.complex (by simp [rule36.heads]) hE)⟩

/-- RUBI 8.1 #37, in any interpretation with these laws. -/
theorem rule37_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hE : IsErf I G) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  intro env hcs t hF
  simp [rule37, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := defined_near K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := defined_near K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  have hg := hE.comp (affine_deriv' (a := a) (b := b) (t := t))
  have he := exp_comp C (square_deriv' (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #37, over ℝ. -/
theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads, Heads.erf], fun E hE => rule37_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsErf.real (by simp [rule37.heads]) hE)⟩

/-- RUBI 8.1 #37, over ℂ. -/
theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads, Heads.erf], fun E hE => rule37_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErf.complex (by simp [rule37.heads]) hE)⟩

/-- RUBI 8.1 #38, in any interpretation with these laws. -/
theorem rule38_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  intro env hcs t hF
  simp [rule38, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := defined_near K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := defined_near K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  have hg := hEc.comp (affine_deriv' (a := a) (b := b) (t := t))
  have he := exp_comp C (square_deriv' (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #38, over ℝ. -/
theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads, Heads.erfc], fun E hE => rule38_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsErfc.real (by simp [rule38.heads]) hE)⟩

/-- RUBI 8.1 #38, over ℂ. -/
theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads, Heads.erfc], fun E hE => rule38_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErfc.complex (by simp [rule38.heads]) hE)⟩

/-- RUBI 8.1 #39, in any interpretation with these laws. -/
theorem rule39_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals := by
  intro env hcs t hF
  simp [rule39, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := defined_near K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := defined_near K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  have hg := hEi.comp (affine_deriv' (a := a) (b := b) (t := t))
  have he := exp_comp C (square_deriv' (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_add C (show a ^ 2 + c + 2 * a * b * t + (b ^ 2 + d) * t ^ 2 =
    c + d * t ^ 2 + (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #39, over ℝ. -/
theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads, Heads.erfi], fun E hE => rule39_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsErfi.real (by simp [rule39.heads]) hE)⟩

/-- RUBI 8.1 #39, over ℂ. -/
theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨by simp [Supported, rule39.heads, Heads.erfi], fun E hE => rule39_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErfi.complex (by simp [rule39.heads]) hE)⟩

/-- RUBI 8.1 #41, in any interpretation with these laws. -/
theorem rule41_holdsF (K : PowerCalc I P) {G0 G1 : 𝕜 → 𝕜} (hE : IsErf I G0) (hEc : IsErfc I G1)
    (hs : ∀ z, G1 z = 1 - G0 z) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body rule41.result rule41.integrals := by
  intro env hcs t hF
  simp [rule41, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  refine ⟨hF, ?_⟩
  intro Φ H1 H2
  deriv_sum
  rw [hs]
  ring

/-- RUBI 8.1 #41, over ℝ. -/
theorem rule41_v2fractional_real : CRule.HoldsFX rule41.heads rule41 .real :=
  ⟨by simp [Supported, rule41.heads, Heads.erf, Heads.erfc], fun E hE => rule41_holdsF (PowerCalc.realWith E)
    (IsErf.real (by simp [rule41.heads]) hE) (IsErfc.real (by simp [rule41.heads]) hE) (fun _ => rfl)⟩

/-- RUBI 8.1 #41, over ℂ. -/
theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  ⟨by simp [Supported, rule41.heads, Heads.erf, Heads.erfc], fun E hE => rule41_holdsF (PowerCalc.complexWith E)
    (IsErf.complex (by simp [rule41.heads]) hE) (IsErfc.complex (by simp [rule41.heads]) hE) (fun _ => rfl)⟩

/-- RUBI 8.1 #43, in any interpretation with these laws. -/
theorem rule43_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hE : IsErf I G) :
    AntiderivRecHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals := by
  intro env hcs t hF
  simp [rule43, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hE.head, hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne (.inr (.inr (.inl ‹_›)))
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := defined_near K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hg := hE.comp (affine_deriv' (a := a) (b := b) (t := t))
  have he := exp_comp C (square_deriv' (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #43, over ℝ. -/
theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads, Heads.erf], fun E hE => rule43_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsErf.real (by simp [rule43.heads]) hE)⟩

/-- RUBI 8.1 #43, over ℂ. -/
theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads, Heads.erf], fun E hE => rule43_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErf.complex (by simp [rule43.heads]) hE)⟩

/-- RUBI 8.1 #44, in any interpretation with these laws. -/
theorem rule44_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEc : IsErfc I G) :
    AntiderivRecHoldsF I P "x" rule44.conditions rule44.body rule44.result rule44.integrals := by
  intro env hcs t hF
  simp [rule44, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEc.head, hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne (.inr (.inr (.inl ‹_›)))
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := defined_near K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hg := hEc.comp (affine_deriv' (a := a) (b := b) (t := t))
  have he := exp_comp C (square_deriv' (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #44, over ℝ. -/
theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨by simp [Supported, rule44.heads, Heads.erfc], fun E hE => rule44_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsErfc.real (by simp [rule44.heads]) hE)⟩

/-- RUBI 8.1 #44, over ℂ. -/
theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨by simp [Supported, rule44.heads, Heads.erfc], fun E hE => rule44_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErfc.complex (by simp [rule44.heads]) hE)⟩

omit [CharZero 𝕜] in
/-- RUBI 8.1 #45, in any interpretation with these laws. -/
theorem rule45_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hEi : IsErfi I G) :
    AntiderivRecHoldsF I P "x" rule45.conditions rule45.body rule45.result rule45.integrals := by
  intro env hcs t hF
  simp [rule45, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hEi.head, hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hm : m + 1 ≠ 0 := S.add_one_ne (.inr (.inr (.inl ‹_›)))
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := defined_near K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hg := hEi.comp (affine_deriv' (a := a) (b := b) (t := t))
  have he := exp_comp C (square_deriv' (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_add C (show a ^ 2 + c + 2 * a * b * t + (b ^ 2 + d) * t ^ 2 =
    c + d * t ^ 2 + (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

/-- RUBI 8.1 #45, over ℝ. -/
theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨by simp [Supported, rule45.heads, Heads.erfi], fun E hE => rule45_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsErfi.real (by simp [rule45.heads]) hE)⟩

/-- RUBI 8.1 #45, over ℂ. -/
theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  ⟨by simp [Supported, rule45.heads, Heads.erfi], fun E hE => rule45_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsErfi.complex (by simp [rule45.heads]) hE)⟩

end

end OSR.Rubi.S8_1
