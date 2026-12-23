module

public import OSR.Toolkit.BranchCuts
public import OSR.Rubi.C3.S3_1_1.Stated2
public import OSR.Toolkit.LogIntegral
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_1_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule4_holdsF (K : PowerCalc I P) (lc : LogIntegralCalc I G D)
    (hln : ∀ z, I.lnDefined z → I.ln z ≠ 0 → z ∈ D) :
    AntiderivHoldsUnderF I P "x" rule4.conditions rule4.body rule4.result := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c at *
  obtain ⟨hl, h0⟩ := hF
  have hD : ∀ᶠ v in 𝓝 t, c * v ∈ D := (hl.and h0).mono fun v hv =>
    hln _ hv.1 (K.ne_of_closed_neg_one hv.2)
  have hc : c ≠ 0 := left_ne_zero_of_mul (lc.ln _ hD.self_of_nhds).2.2.2
  refine ⟨by simp [hD, hc], ?_⟩
  refine (((lc.deriv _ hD.self_of_nhds).comp t ((hasDerivAt_id' t).const_mul c)).mul_const
    c⁻¹).congr_deriv ?_
  field_simp

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨logIntegral_supported_real, fun E hE => rule4_holdsF (PowerCalc.realWith E)
    (LogIntegralCalc.real hE) fun z hz h0 => ⟨hz, fun h1 => h0 (by rw [h1]; exact Real.log_one)⟩⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule4` over ℂ, off the branch cuts. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex := by
  refine ⟨logIntegral_supported_complex, fun E hE => ⟨?_, ?_⟩⟩
  · change CutThin _ _ "x" rule4.conditions rule4.body _
    refine CutThin.cons (cutThin_within (x := "x") (by decide) fun env hcs t hF e he => ?_)
      (cutThin_of_varies fun env hcs t hF e he => ?_)
    · obtain rfl := List.mem_singleton.1 he
      exact ((Varies.var t).const_mul (ne_of_condF hcs "c" (by simp [rule4]))).congr fun v => by
        simp [evalF]
    · obtain rfl := List.mem_singleton.1 he
      have h1 := hF.mono fun v hv => (definedF_cutAway_complex _ _).1 hv
      have h2 : ∀ᶠ v in 𝓝 t, env "c" * v ∈ Complex.slitPlane := h1.mono fun v hv => by
        simpa [evalF] using (hv.2 _ (List.mem_singleton.2 rfl)).2
      refine ⟨h2.mono fun v hv => ⟨⟨trivial, trivial⟩, ?_⟩, ?_⟩
      · simpa [evalF, Interp.withExt, Interp.complex] using Complex.slitPlane_ne_zero hv
      · refine (((Varies.var t).const_mul (ne_of_condF hcs "c" (by simp [rule4]))).comp
          (g := Complex.log) (g' := fun z => z⁻¹) (h2.mono fun v hv =>
            ⟨Complex.hasDerivAt_log hv, inv_ne_zero (Complex.slitPlane_ne_zero hv)⟩)).congr
          fun v => by simp [evalF, Interp.withExt, Interp.complex]
  · change AntiderivHoldsUnderF _ _ "x" rule4.conditions (cutAway rule4.body _) rule4.result
    refine antiderivHoldsUnderF_cutAway half_complex fun env hcs t hF => ?_
    have lc := LogIntegralCalc.complex hE
    have hc := ne_of_condF hcs "c" (by simp [rule4])
    have hD : ∀ᶠ v in 𝓝 t, env "c" * v ∈ {z | z ∈ Complex.slitPlane ∧
        Complex.log z ∈ Complex.slitPlane} := hF.mono fun v hv => by
      have h1 := hv.2 (.app1 .ln (.app2 .mul (.var "c") (.var "x"))) (by simp [rule4])
      have h2 := hv.2 (.app2 .mul (.var "c") (.var "x")) (by simp [rule4])
      exact ⟨by simpa [evalF] using h2.2, by
        simpa [evalF, Interp.withExt, Interp.complex] using h1.2⟩
    refine ⟨hD.mono fun v hv => ?_, ?_⟩
    · simpa [rule4, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.dom, hc] using hv
    · refine (((lc.deriv _ hD.self_of_nhds).comp t ((hasDerivAt_id' t).const_mul
        (env "c"))).mul_const (env "c")⁻¹).congr_deriv ?_ |>.congr_of_eventuallyEq
          (.of_forall fun v => ?_)
      · simp [rule4, evalF, PowerExt.complexWith, Complex.cpow_neg_one, mul_assoc, hc]
      · simp [rule4, evalF, evalArgsF, lc.head, PowerExt.complexWith, Complex.cpow_neg_one]

end

end OSR.Rubi.S3_1_1
