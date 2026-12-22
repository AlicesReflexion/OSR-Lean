module

public import OSR.Rubi.C4.S4_1_12.Stated5
public import OSR.Rubi.C8.S8_4.Lemmas
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md)

`∫ sin(d xⁿ)/x dx = Si(d xⁿ)/n`. -/

namespace OSR.Rubi.S4_1_12

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule25_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "SinIntegral"⟩ G I.sin D)
    (hD : ∀ u, u ∈ D) :
    AntiderivHoldsUnderF I P "x" rule25.conditions rule25.body rule25.result := by
  intro env hcs t hF
  simp [rule25, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ic.head, ic.dom, hD,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "n" = n at *
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined v n := by tauto
  have ht := K.ne_zero _ _ hp.self_of_nhds
  refine ⟨by tauto, ?_⟩
  obtain ⟨G', hG, hf⟩ := ic.deriv (d * P.pow t n) (hD _)
  have H := (hG.comp t ((K.hasDerivAt_var hp.self_of_nhds).const_mul d)).mul_const n⁻¹
  refine H.congr_deriv ?_
  rw [← hf]
  have hn : n ≠ 0 := by tauto
  field_simp

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨S8_4.sinIntegral_supported_real, fun E hE => rule25_holdsF (PowerCalc.realWith E)
    (S8_4.sinIntegralCalc_real hE) (fun _ => trivial)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨S8_4.sinIntegral_supported_complex, fun E hE => rule25_holdsF (PowerCalc.complexWith E)
    (S8_4.sinIntegralCalc_complex hE) (fun _ => trivial)⟩

end

end OSR.Rubi.S4_1_12
