module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Rubi.C3.S3_1_3.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.BranchCutPolyLog
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: proofs (core v2 layout, docs/core-v2.md)

The logarithm integrand is the derivative of a dilogarithm (`PolyLogCalc`, in
`OSR.Toolkit.PolyLog`).  Over ℂ the integrand is also defined where the argument of its logarithm is on the branch cut of
`ln`, and there `PolyLog` is not defined; so the proof is over ℝ only. -/

namespace OSR.Rubi.S3_1_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule5_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D)
    (G : LogCalc I) (hlD : ∀ z, I.lnDefined z → 1 - z ∈ D) :
    AntiderivHoldsUnderF I P "x" rule5.conditions rule5.body
      rule5.result := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e at *
  obtain rfl : e = -(c * d) := by linear_combination hcs.1
  obtain ⟨hl, hE⟩ := hF
  have hD : ∀ᶠ x in 𝓝 t, 1 + -(c * x) ∈ D := hl.mono fun x hx => by
    simpa [sub_eq_add_neg] using hlD _ hx
  have hv := K.ne_of_closed_neg_one hE.self_of_nhds
  have hu : 1 + -(c * t) ≠ 0 := fun h => hv (by linear_combination d * h)
  have hd : d ≠ 0 := fun h => hv (by rw [h]; ring)
  have hct := G.ln_ne _ hl.self_of_nhds
  have hc := left_ne_zero_of_mul hct
  refine ⟨⟨Or.inl (neg_ne_zero.2 (mul_ne_zero hc hd)), hD⟩, ?_⟩
  have hf : HasDerivAt (fun v => 1 + -(c * v)) (-c) t := by
    simpa using (((hasDerivAt_id t).const_mul c).fun_neg).const_add 1
  have hL := lc.hasDerivAt_mul (g := fun v => 1 + -(c * v)) (c := 1) (s := 1)
    (by simpa using hD.self_of_nhds) hu hf
  simp only [one_mul] at hL
  rw [one_add_one_eq_two, lc.one _ hD.self_of_nhds,
    show 1 - (1 + -(c * t)) = c * t by ring] at hL
  refine ((hL.const_mul (-(c * d))⁻¹).fun_neg).congr_deriv ?_
  have hv' : d + -(c * d) * t = d * (1 + -(c * t)) := by ring
  rw [hv']
  field_simp

theorem rule5_v2fractional_real :
    CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨polyLog_supported_real, fun E hE => rule5_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE) (LogCalc.realWith E)
    (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule5` over ℂ, off the branch cuts. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  holdsFX_offCut (by decide) polyLog_supported_complex
    (fun E _ => cutThin_within (x := "x") (by decide) fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have hc := ne_of_condF hcs "c" (by simp [rule5])
      exact ((Varies.var t).const_mul hc).congr fun v => by simp [evalF, PowerExt.complexWith])
    fun E hE => rule5_holdsF (Laws.offLog E).pow (PolyLogCalc.offLog hE) (LogCalc.offLog E)
      one_sub_mem_polyLogPlane

end

end OSR.Rubi.S3_1_3
