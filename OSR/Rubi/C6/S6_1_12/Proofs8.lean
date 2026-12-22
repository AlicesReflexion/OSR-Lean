module

public import OSR.Rubi.C6.S6_1_12.Stated4
public import OSR.Rubi.C8.S8_5.Lemmas
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md)

`∫ sinh(d xⁿ)/x dx = Shi(d xⁿ)/n`. -/

namespace OSR.Rubi.S6_1_12

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule19_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D)
    (hD : ∀ u, u ∈ D) (fd : ∀ u, I.fnDefined .sinh u) :
    AntiderivHoldsUnderF I P "x" rule19.conditions rule19.body rule19.result := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ic.head, ic.dom, hD,
    K.pow_neg_one, fd] at hcs hF ⊢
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

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨S8_5.sinhIntegral_supported_real, fun E hE => rule19_holdsF (PowerCalc.realWith E)
    (S8_5.sinhIntegralCalc_real hE) (fun _ => trivial) (fun _ => trivial)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨S8_5.sinhIntegral_supported_complex, fun E hE => rule19_holdsF (PowerCalc.complexWith E)
    (S8_5.sinhIntegralCalc_complex hE) (fun _ => trivial) (fun _ => trivial)⟩

end

end OSR.Rubi.S6_1_12
