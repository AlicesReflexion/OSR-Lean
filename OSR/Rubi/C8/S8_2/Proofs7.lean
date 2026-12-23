module

public import OSR.Rubi.C8.S8_2.Stated
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.HypergeometricIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 8.2: proofs (core v2 layout, docs/core-v2.md)

Products of the sine or the cosine of `c + d x^2`, a power of `x`, and a Fresnel integral of `b x`, for
`d^2 = π^2 b^4/4`, that is `d = ±π b^2/2`. -/

namespace OSR.Rubi.S8_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 8.2 #23, in any interpretation with these laws. -/
theorem rule23_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivSubstHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals rule23.substs := by
  intro env hcs t hF
  simp [rule23, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "d" = d, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  obtain ⟨ε, hε, hpi, hg⟩ := fresnelS_deriv S hS (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using square_deriv' (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨defined_nhds K hF.self_of_nhds, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := H1.comp t hg
  simp only [Function.comp_def] at H
  deriv_sum
  rw [hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #23, over ℝ. -/
theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads, Heads.fresnelS], fun E hE => rule23_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelS.real (by simp [rule23.heads]) hE)⟩

/-- RUBI 8.2 #23, over ℂ. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads, Heads.fresnelS], fun E hE => rule23_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelS.complex (by simp [rule23.heads]) hE)⟩

/-- RUBI 8.2 #24 for `d = π b^2/2`, in any interpretation with these laws. -/
theorem rule24_nondegenerate_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivSubstHoldsF I P "x" rule24_nondegenerate.conditions rule24_nondegenerate.body rule24_nondegenerate.result rule24_nondegenerate.integrals rule24_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule24_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "d" = d, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d = I.pi * 2⁻¹ * b ^ 2 := ‹_›
  have hd0 : d ≠ 0 := ‹_›
  have hg := hC.comp (linear_deriv (b := b) (t := t))
  beta_reduce at hg
  rw [show I.pi * 2⁻¹ * (b * t) ^ 2 = d * t ^ 2 by rw [hd]; ring] at hg
  refine ⟨defined_nhds K hF.self_of_nhds, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := H1.comp t hg
  simp only [Function.comp_def] at H
  have hπ := S.pi_ne
  deriv_sum
  rw [hd]
  field_simp
  ring

/-- RUBI 8.2 #24 for `d = π b^2/2`, over ℝ. -/
theorem rule24_nondegenerate_v2fractional_real : CRule.HoldsFX rule24_nondegenerate.heads rule24_nondegenerate .real :=
  ⟨by simp [Supported, rule24_nondegenerate.heads, rule24.heads, Heads.fresnelC], fun E hE => rule24_nondegenerate_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelC.real (by simp [rule24_nondegenerate.heads, rule24.heads]) hE)⟩

/-- RUBI 8.2 #24 for `d = π b^2/2`, over ℂ. -/
theorem rule24_nondegenerate_v2fractional_complex : CRule.HoldsFX rule24_nondegenerate.heads rule24_nondegenerate .complex :=
  ⟨by simp [Supported, rule24_nondegenerate.heads, rule24.heads, Heads.fresnelC], fun E hE => rule24_nondegenerate_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelC.complex (by simp [rule24_nondegenerate.heads, rule24.heads]) hE)⟩

/-- RUBI 8.2 #25, in any interpretation with these laws. -/
theorem rule25_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  intro env hcs t hF
  simp [rule25, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.sin_add]
  ring

/-- RUBI 8.2 #25, over ℝ. -/
theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads, Heads.fresnelS], fun E hE => rule25_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelS.real (by simp [rule25.heads]) hE)⟩

/-- RUBI 8.2 #25, over ℂ. -/
theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads, Heads.fresnelS], fun E hE => rule25_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelS.complex (by simp [rule25.heads]) hE)⟩

/-- RUBI 8.2 #26, in any interpretation with these laws. -/
theorem rule26_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  intro env hcs t hF
  simp [rule26, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.cos_add]
  ring

/-- RUBI 8.2 #26, over ℝ. -/
theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads, Heads.fresnelC], fun E hE => rule26_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelC.real (by simp [rule26.heads]) hE)⟩

/-- RUBI 8.2 #26, over ℂ. -/
theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads, Heads.fresnelC], fun E hE => rule26_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelC.complex (by simp [rule26.heads]) hE)⟩

/-- RUBI 8.2 #31, in any interpretation with these laws. -/
theorem rule31_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  intro env hcs t hF
  simp [rule31, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.cos_add]
  ring

/-- RUBI 8.2 #31, over ℝ. -/
theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads, Heads.fresnelS], fun E hE => rule31_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelS.real (by simp [rule31.heads]) hE)⟩

/-- RUBI 8.2 #31, over ℂ. -/
theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads, Heads.fresnelS], fun E hE => rule31_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelS.complex (by simp [rule31.heads]) hE)⟩

/-- RUBI 8.2 #32, in any interpretation with these laws. -/
theorem rule32_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  intro env hcs t hF
  simp [rule32, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  intro Φ H1 H2
  deriv_sum
  rw [C.sin_add]
  ring

/-- RUBI 8.2 #32, over ℝ. -/
theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads, Heads.fresnelC], fun E hE => rule32_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelC.real (by simp [rule32.heads]) hE)⟩

/-- RUBI 8.2 #32, over ℂ. -/
theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads, Heads.fresnelC], fun E hE => rule32_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelC.complex (by simp [rule32.heads]) hE)⟩

/-- RUBI 8.2 #35, in any interpretation with these laws. -/
theorem rule35_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  intro env hcs t hF
  simp [rule35, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  obtain ⟨ε, hε, hpi, hg⟩ := fresnelS_deriv S hS (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using square_deriv' (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  rw [show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two, hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #35, over ℝ. -/
theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads, Heads.fresnelS], fun E hE => rule35_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelS.real (by simp [rule35.heads]) hE)⟩

/-- RUBI 8.2 #35, over ℂ. -/
theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨by simp [Supported, rule35.heads, Heads.fresnelS], fun E hE => rule35_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelS.complex (by simp [rule35.heads]) hE)⟩

/-- RUBI 8.2 #36, in any interpretation with these laws. -/
theorem rule36_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  intro env hcs t hF
  simp [rule36, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  obtain ⟨ε, hε, hpi, hg⟩ := fresnelC_deriv S hC (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using square_deriv' (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  rw [show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #36, over ℝ. -/
theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨by simp [Supported, rule36.heads, Heads.fresnelC], fun E hE => rule36_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelC.real (by simp [rule36.heads]) hE)⟩

/-- RUBI 8.2 #36, over ℂ. -/
theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨by simp [Supported, rule36.heads, Heads.fresnelC], fun E hE => rule36_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelC.complex (by simp [rule36.heads]) hE)⟩

/-- RUBI 8.2 #37, in any interpretation with these laws. -/
theorem rule37_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  intro env hcs t hF
  simp [rule37, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := defined_near K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := defined_near K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  obtain ⟨ε, hε, hpi, hg⟩ := fresnelS_deriv S hS (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using square_deriv' (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two, hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #37, over ℝ. -/
theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads, Heads.fresnelS], fun E hE => rule37_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelS.real (by simp [rule37.heads]) hE)⟩

/-- RUBI 8.2 #37, over ℂ. -/
theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads, Heads.fresnelS], fun E hE => rule37_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelS.complex (by simp [rule37.heads]) hE)⟩

/-- RUBI 8.2 #38, in any interpretation with these laws. -/
theorem rule38_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  intro env hcs t hF
  simp [rule38, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := defined_near K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := defined_near K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  obtain ⟨ε, hε, hpi, hg⟩ := fresnelC_deriv S hC (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using square_deriv' (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #38, over ℝ. -/
theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads, Heads.fresnelC], fun E hE => rule38_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelC.real (by simp [rule38.heads]) hE)⟩

/-- RUBI 8.2 #38, over ℂ. -/
theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads, Heads.fresnelC], fun E hE => rule38_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelC.complex (by simp [rule38.heads]) hE)⟩

/-- RUBI 8.2 #39, in any interpretation with these laws. -/
theorem rule39_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals := by
  intro env hcs t hF
  simp [rule39, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := S.add_one_ne (.inr (.inr (.inr ‹_›)))
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := defined_near K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hm2 : m + 2 ≠ 0 := S.add_two_ne ‹_›
  have hp2 := K.hasDerivAt_var1 h2.self_of_nhds
  rw [show m + 2 - 1 = m + 1 by ring, e1] at hp2
  obtain ⟨ε, hε, hpi, hg⟩ := fresnelS_deriv S hS (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using square_deriv' (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.cos_two, hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #39, over ℝ. -/
theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads, Heads.fresnelS], fun E hE => rule39_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelS.real (by simp [rule39.heads]) hE)⟩

/-- RUBI 8.2 #39, over ℂ. -/
theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨by simp [Supported, rule39.heads, Heads.fresnelS], fun E hE => rule39_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelS.complex (by simp [rule39.heads]) hE)⟩

/-- RUBI 8.2 #40, in any interpretation with these laws. -/
theorem rule40_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals := by
  intro env hcs t hF
  simp [rule40, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := S.add_one_ne (.inr (.inr (.inr ‹_›)))
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := defined_near K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hm2 : m + 2 ≠ 0 := S.add_two_ne ‹_›
  have hp2 := K.hasDerivAt_var1 h2.self_of_nhds
  rw [show m + 2 - 1 = m + 1 by ring, e1] at hp2
  obtain ⟨ε, hε, hpi, hg⟩ := fresnelC_deriv S hC (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using square_deriv' (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.cos_two, show I.sin (d * t ^ 2) ^ 2 = 1 - I.cos (d * t ^ 2) ^ 2 from
    eq_sub_of_add_eq h6]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #40, over ℝ. -/
theorem rule40_v2fractional_real : CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨by simp [Supported, rule40.heads, Heads.fresnelC], fun E hE => rule40_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelC.real (by simp [rule40.heads]) hE)⟩

/-- RUBI 8.2 #40, over ℂ. -/
theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨by simp [Supported, rule40.heads, Heads.fresnelC], fun E hE => rule40_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelC.complex (by simp [rule40.heads]) hE)⟩

/-- RUBI 8.2 #43, in any interpretation with these laws. -/
theorem rule43_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivRecHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals := by
  intro env hcs t hF
  simp [rule43, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  obtain ⟨ε, hε, hpi, hg⟩ := fresnelS_deriv S hS (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using square_deriv' (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  rw [hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #43, over ℝ. -/
theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads, Heads.fresnelS], fun E hE => rule43_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelS.real (by simp [rule43.heads]) hE)⟩

/-- RUBI 8.2 #43, over ℂ. -/
theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads, Heads.fresnelS], fun E hE => rule43_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelS.complex (by simp [rule43.heads]) hE)⟩

/-- RUBI 8.2 #44, in any interpretation with these laws. -/
theorem rule44_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivRecHoldsF I P "x" rule44.conditions rule44.body rule44.result rule44.integrals := by
  intro env hcs t hF
  simp [rule44, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  obtain ⟨ε, hε, hpi, hg⟩ := fresnelC_deriv S hC (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using square_deriv' (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  intro Φ H1
  refine ⟨by from_hyps, ?_⟩
  deriv_sum
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #44, over ℝ. -/
theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨by simp [Supported, rule44.heads, Heads.fresnelC], fun E hE => rule44_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelC.real (by simp [rule44.heads]) hE)⟩

/-- RUBI 8.2 #44, over ℂ. -/
theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨by simp [Supported, rule44.heads, Heads.fresnelC], fun E hE => rule44_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelC.complex (by simp [rule44.heads]) hE)⟩

/-- RUBI 8.2 #45, in any interpretation with these laws. -/
theorem rule45_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivRecHoldsF I P "x" rule45.conditions rule45.body rule45.result rule45.integrals := by
  intro env hcs t hF
  simp [rule45, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := defined_near K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := defined_near K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  obtain ⟨ε, hε, hpi, hg⟩ := fresnelS_deriv S hS (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using square_deriv' (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #45, over ℝ. -/
theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨by simp [Supported, rule45.heads, Heads.fresnelS], fun E hE => rule45_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelS.real (by simp [rule45.heads]) hE)⟩

/-- RUBI 8.2 #45, over ℂ. -/
theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  ⟨by simp [Supported, rule45.heads, Heads.fresnelS], fun E hE => rule45_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelS.complex (by simp [rule45.heads]) hE)⟩

/-- RUBI 8.2 #46, in any interpretation with these laws. -/
theorem rule46_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals := by
  intro env hcs t hF
  simp [rule46, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := defined_near K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := defined_near K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  obtain ⟨ε, hε, hpi, hg⟩ := fresnelC_deriv S hC (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using square_deriv' (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #46, over ℝ. -/
theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads, Heads.fresnelC], fun E hE => rule46_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelC.real (by simp [rule46.heads]) hE)⟩

/-- RUBI 8.2 #46, over ℂ. -/
theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨by simp [Supported, rule46.heads, Heads.fresnelC], fun E hE => rule46_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelC.complex (by simp [rule46.heads]) hE)⟩

/-- RUBI 8.2 #47, in any interpretation with these laws. -/
theorem rule47_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hS : IsFresnelS I G) :
    AntiderivRecHoldsF I P "x" rule47.conditions rule47.body rule47.result rule47.integrals := by
  intro env hcs t hF
  simp [rule47, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hS.head, hS.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := S.add_one_ne (.inr (.inr (.inl ‹_›)))
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := defined_near K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  obtain ⟨ε, hε, hpi, hg⟩ := fresnelS_deriv S hS (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using square_deriv' (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two, hpi]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #47, over ℝ. -/
theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads, Heads.fresnelS], fun E hE => rule47_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelS.real (by simp [rule47.heads]) hE)⟩

/-- RUBI 8.2 #47, over ℂ. -/
theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  ⟨by simp [Supported, rule47.heads, Heads.fresnelS], fun E hE => rule47_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelS.complex (by simp [rule47.heads]) hE)⟩

/-- RUBI 8.2 #48, in any interpretation with these laws. -/
theorem rule48_holdsF (K : PowerCalc I P) (C : FunCalc I)
    (S : SignCalc I) {G : 𝕜 → 𝕜} (hC : IsFresnelC I G) :
    AntiderivRecHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals := by
  intro env hcs t hF
  simp [rule48, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, hC.head, hC.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two, powCalc_four K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := S.add_one_ne (.inr (.inr (.inl ‹_›)))
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := defined_near K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := defined_near K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_var1 h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  obtain ⟨ε, hε, hpi, hg⟩ := fresnelC_deriv S hC (t := t) ‹d ^ 2 = _› hb
  have h4 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hu : HasDerivAt (fun v => d * v ^ 2) (d * (2 * t)) t := by
    simpa using square_deriv' (a := 0) (b := d) (t := t)
  have hs := sin_comp C hu
  have hc := cos_comp C hu
  have h6 := C.sq (d * t ^ 2)
  have hπ := S.pi_ne
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, show 2 * d * t ^ 2 = 2 * (d * t ^ 2) by ring, C.sin_two]
  rcases hε with rfl | rfl <;> field_simp <;> ring

/-- RUBI 8.2 #48, over ℝ. -/
theorem rule48_v2fractional_real : CRule.HoldsFX rule48.heads rule48 .real :=
  ⟨by simp [Supported, rule48.heads, Heads.fresnelC], fun E hE => rule48_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (SignCalc.real E)
    (IsFresnelC.real (by simp [rule48.heads]) hE)⟩

/-- RUBI 8.2 #48, over ℂ. -/
theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex :=
  ⟨by simp [Supported, rule48.heads, Heads.fresnelC], fun E hE => rule48_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (SignCalc.complex E)
    (IsFresnelC.complex (by simp [rule48.heads]) hE)⟩

end

end OSR.Rubi.S8_2
