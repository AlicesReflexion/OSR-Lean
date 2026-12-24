module

public import OSR.Rubi.C8.S8_8.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLogArcs
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.ReadsDerivative

@[expose] public section
noncomputable section

/-! # Rubi section 8.8: proofs (core v2 layout, docs/core-v2.md)

`Li_n(v)` for a function `v` of `x`. -/

namespace OSR.Rubi.S8_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 8.8 #25, in any interpretation with these laws. -/
theorem rule27_holdsF (K : PowerCalc I P) (pl : PolyLogCalc I Lis DLis)
    (hD : ReadsDerivative I) :
    AntiderivHoldsUnderF I P "x" rule27.conditions rule27.body rule27.result := by
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalBodies, pl.head, pl.dom,
    K.pow_neg_one, hD.val, hD.dom, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere] at hcs hF ⊢
  generalize env "q" = q, env "n" = n at *
  obtain ⟨⟨⟨-, hd1, hv⟩, -, h1⟩, -, hL⟩ := hF
  have H := pl.comp (s := n) (w := fun x => I.ext.fn "v" [x])
    (ρ := deriv (fun v => I.ext.fn "v" [v]) t * (I.ext.fn "v" [t])⁻¹) hL.self_of_nhds
    (h1.self_of_nhds.elim id (K.ne_zero _ _))
    (hv.self_of_nhds.hasDerivAt.congr_deriv (by
      have := h1.self_of_nhds.elim id (K.ne_zero _ _)
      field_simp))
  exact ⟨⟨hd1, hL⟩, (H.const_mul q).congr_deriv (by ring)⟩

/-- RUBI 8.8 #25, over ℝ. -/
theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads, Heads.polyLog, Heads.derivative],
    fun E hE => rule27_holdsF (PowerCalc.realWith E) (PolyLogCalc.real (hE.single (by simp [rule27.heads])))
      (readsDerivative_real (by simp [rule27.heads]) hE)⟩

/-- RUBI 8.8 #25, over ℂ. -/
theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads, Heads.polyLog, Heads.derivative],
    fun E hE => rule27_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex (hE.single (by simp [rule27.heads])))
      (readsDerivative_complex (by simp [rule27.heads]) hE)⟩

/-- RUBI 8.8 #26, in any interpretation with these laws. -/
theorem rule28_holdsF [CharZero 𝕜] (K : PowerCalc I P) (pl : PolyLogCalc I Lis DLis)
    (hD : ReadsDerivative I) (hd : ReadsDifferentiable I)
    (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ 1 - z ∈ DLis ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalBodies, recEnv, pl.head, pl.dom,
    K.pow_neg_one, hd _, hD.val, hD.dom, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere] at hcs hF ⊢
  generalize env "q" = q, env "n" = n at *
  obtain ⟨-, -, hdu⟩ := hcs
  obtain ⟨⟨⟨⟨-, hd1, hv⟩, -, h1⟩, hu, hlu⟩, -, hL⟩ := hF
  have H := pl.comp (s := n) (w := fun x => I.ext.fn "v" [x])
    (ρ := deriv (fun v => I.ext.fn "v" [v]) t * (I.ext.fn "v" [t])⁻¹) hL.self_of_nhds
    (h1.self_of_nhds.elim id (K.ne_zero _ _))
    (hv.self_of_nhds.hasDerivAt.congr_deriv (by
      have := h1.self_of_nhds.elim id (K.ne_zero _ _)
      field_simp))
  have hu' : ∀ᶠ x in 𝓝 t, DifferentiableAt 𝕜 (fun v => I.ext.fn "w" [v]) x :=
    hu.eventually_nhds.mono fun x h => hdu x h
  have hu0 : ∀ᶠ x in 𝓝 t, ¬I.ext.fn "w" [x] = 0 ∨ P.powDefined (I.ext.fn "w" [x]) (-1) :=
    hlu.mono fun x h => .inl (hln _ h).1
  have hu1 : ∃ x, I.ext.fnDefined "w" [x] := ⟨t, hu.self_of_nhds⟩
  have HU := (hln _ hlu.self_of_nhds).2.2.comp t hu'.self_of_nhds.hasDerivAt
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((HU.const_mul q).fun_mul H |>.fun_add H1.fun_neg).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- RUBI 8.8 #26, over ℝ. -/
theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads, Heads.polyLog, Heads.derivative, Heads.differentiable],
    fun E hE => rule28_holdsF (PowerCalc.realWith E) (PolyLogCalc.real (hE.single (by simp [rule28.heads])))
      (readsDerivative_real (by simp [rule28.heads]) hE)
      (readsDifferentiable_real (by simp [rule28.heads]) hE)
      (fun z hz => ⟨(show 0 < z from hz).ne', show 1 - z < 1 from by linarith [show 0 < z from hz],
        Real.hasDerivAt_log (show 0 < z from hz).ne'⟩)⟩

end

end OSR.Rubi.S8_8
