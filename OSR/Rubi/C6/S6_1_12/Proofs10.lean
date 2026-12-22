module

public import OSR.Rubi.C6.S6_1_12.Stated4
public import OSR.Rubi.C8.S8_5.Lemmas
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md)

`CoshIntegral[d x^n]`. -/

namespace OSR.Rubi.S6_1_12

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Chi : 𝕜 → 𝕜} {DC : Set 𝕜}

/-- RUBI 6.1.12 #18 with the added condition, in any interpretation with these laws. -/
theorem rule20_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (T : PosPow I P) (chi :
    IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDC : ∀ z, I.lt 0 z → z ∈ DC) :
    AntiderivHoldsUnderF I P "x" rule20_nondegenerate.conditions rule20_nondegenerate.body
        rule20_nondegenerate.result := by
  intro env hcs t hF
  simp [rule20_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, chi.head,
    chi.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "n" = n at *
  casesm* _ ∧ _
  have hn : n ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have ht := K.ne_zero _ _ hp.self_of_nhds
  have hw : ∀ᶠ x in 𝓝 t, I.lt 0 (d * P.pow x n) :=
    hp.mono fun x h => T.mul _ _ ‹_› (T.even _ _ ‹_› h)
  have hD : ∀ᶠ x in 𝓝 t, d * P.pow x n ∈ DC := hw.mono fun x h => hDC _ h
  refine ⟨by from_hyps, ?_⟩
  obtain ⟨G', hG, hG'⟩ := chi.deriv _ hD.self_of_nhds
  refine ((hG.comp t ((K.hasDerivAt_var hp.self_of_nhds).const_mul d)).mul_const n⁻¹).congr_deriv ?_
  rw [← hG']
  field_simp

/-- RUBI 6.1.12 #18 with the added condition, over ℝ. -/
theorem rule20_nondegenerate_v2fractional_real : CRule.HoldsFX rule20_nondegenerate.heads
    rule20_nondegenerate .real :=
  ⟨by simp [Supported, rule20_nondegenerate.heads, rule20.heads, Heads.coshIntegral],
    fun E hE => rule20_nondegenerate_holdsF (PowerCalc.realWith E) (PosPow.real E)
      (S8_5.coshIntegralCalc_real (hE.single (by simp [rule20_nondegenerate.heads, rule20.heads])))
      (fun _ h => h)⟩

end

end OSR.Rubi.S6_1_12
