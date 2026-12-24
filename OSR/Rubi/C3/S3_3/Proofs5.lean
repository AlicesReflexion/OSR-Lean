module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Rubi.C3.S3_3.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.BranchCutPolyLog
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md)

The logarithm integrand is the derivative of a dilogarithm (`PolyLogCalc`, in
`OSR.Toolkit.PolyLog`).  Over ℂ the integrand is also defined where the argument of its logarithm is on the branch cut of
`ln`, and there `PolyLog` is not defined; so the proof is over ℝ only. -/

namespace OSR.Rubi.S3_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule3_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D)
    (A : PowerAlg I P) (hlD : ∀ z, I.lnDefined z → 1 - z ∈ D) :
    AntiderivHoldsUnderF I P "x" rule3.conditions rule3.body
      rule3.result := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨hcd, -, -, -, hn⟩ := hcs
  obtain ⟨⟨hp, hl⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  have hD : ∀ᶠ x in 𝓝 t, -(c * e * P.pow x n) ∈ D := hl.mono fun x hx => by
    have := hlD _ hx
    rwa [show 1 - c * (d + e * P.pow x n) = -(c * e * P.pow x n) by linear_combination -hcd]
      at this
  refine ⟨⟨⟨hp, hD⟩, Or.inl hn⟩, ?_⟩
  have hL := lc.hasDerivAt_pow (e := -(c * e)) (s := 1) K hp.self_of_nhds
    (by simpa using hD.self_of_nhds) (A.ne_zero _ _ hp.self_of_nhds)
  simp only [neg_mul] at hL
  rw [one_add_one_eq_two, lc.one _ hD.self_of_nhds,
    show 1 - -(c * e * P.pow t n) = c * (d + e * P.pow t n) by linear_combination -hcd] at hL
  refine ((hL.mul_const n⁻¹).fun_neg).congr_deriv ?_
  field_simp

theorem rule3_v2fractional_real :
    CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨polyLog_supported_real, fun E hE => rule3_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E) (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule3` over ℂ, off the branch cuts. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_offCut (by decide) polyLog_supported_complex
    (fun E _ => cutThin_within (x := "x") (by decide) fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have hc := ne_of_condF hcs "c" (by simp [rule3])
      have he' := ne_of_condF hcs "e" (by simp [rule3])
      have hn := ne_of_condF hcs "n" (by simp [rule3])
      exact ((((((Varies.var t).pow hn (by simpa [evalF] using (powDefined_of_definedF (n := "n") (.var "x") (by decide) (hF _ (by decide))))).const_mul
        he').const_add (env "d")).const_mul hc).congr fun v => by simp [evalF, PowerExt.complexWith]))
    fun E hE => rule3_holdsF (Laws.offLog E).pow (PolyLogCalc.offLog hE) (Laws.offLog E).alg one_sub_mem_polyLogPlane

end

end OSR.Rubi.S3_3
