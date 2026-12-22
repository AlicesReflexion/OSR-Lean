module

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

end OSR.Rubi.S3_1_1
