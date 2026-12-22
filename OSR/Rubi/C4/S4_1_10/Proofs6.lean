module

public import OSR.Rubi.C4.S4_1_10.Stated3
public import OSR.Rubi.C8.S8_4.Lemmas
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md)

`∫ sin(e + f x)/(c + d x) dx = Si(e + f x)/d` for `d e = c f`. -/

namespace OSR.Rubi.S4_1_10

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule4_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "SinIntegral"⟩ G I.sin D)
    (hD : ∀ u, u ∈ D) :
    AntiderivHoldsUnderF I P "x" rule4.conditions rule4.body rule4.result := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ic.head, ic.dom, hD,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h, hf, hd⟩ := hcs
  have hu : c + d * t ≠ 0 := K.ne_of_closed_neg_one hF.self_of_nhds
  have e1 : (c + d * t) * f = d * (e + f * t) := by linear_combination -h
  have hw : e + f * t ≠ 0 := right_ne_zero_of_mul (e1 ▸ mul_ne_zero hu hf)
  refine ⟨by tauto, ((ic.affine (hD _) hw).mul_const d⁻¹).congr_deriv ?_⟩
  have e2 : (e + f * t)⁻¹ * f * d⁻¹ = (c + d * t)⁻¹ := eq_inv_of_mul_eq_one_left (by
    field_simp
    linear_combination e1)
  rw [← e2]
  ring

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨S8_4.sinIntegral_supported_real, fun E hE => rule4_holdsF (PowerCalc.realWith E)
    (S8_4.sinIntegralCalc_real hE) fun _ => trivial⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨S8_4.sinIntegral_supported_complex, fun E hE => rule4_holdsF (PowerCalc.complexWith E)
    (S8_4.sinIntegralCalc_complex hE) fun _ => trivial⟩

end

end OSR.Rubi.S4_1_10
