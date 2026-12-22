module

public import OSR.Rubi.C8.S8_6.Lemmas
public import OSR.Heads.IncompleteGamma
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.6: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
incomplete gamma function (`IncompleteGammaCalc`); the statements over ℝ and
over ℂ are its instances. -/

namespace OSR.Rubi.S8_6

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

variable {Γ : 𝕜 → 𝕜 → 𝕜} {Dₐ : 𝕜 → Set 𝕜}

theorem rule4_holdsF (K : PowerCalc I P) (gc : IncompleteGammaCalc I Γ Dₐ) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body
      rule4.result rule4.integrals := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "b" = b at *
  obtain ⟨hD, hx⟩ := hF
  have ht : t ≠ 0 := K.ne_of_closed_neg_one hx.self_of_nhds
  have hD1 := gc.sub_one n hcs.1 hcs.2.1
  refine ⟨by simp [hD1, hx], fun Φ hΦ => ⟨by simp [hD1], ?_⟩⟩
  obtain ⟨g', hg, hs⟩ := gc.step _ _ (hD1 (b * t))
  have H := (hg.comp t ((hasDerivAt_id' t).const_mul b)).fun_neg.fun_add (hΦ.const_mul (n + -1))
  refine H.congr_deriv ?_
  rw [neg_add_cancel_right] at hs
  rw [hs]
  field_simp
  ring

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨incompleteGamma_supported_real, fun E hE => rule4_holdsF (PowerCalc.realWith E) (IncompleteGammaCalc.real hE)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨incompleteGamma_supported_complex, fun E hE => rule4_holdsF (PowerCalc.complexWith E) (IncompleteGammaCalc.complex hE)⟩

theorem rule5_holdsF (K : PowerCalc I P) (gc : IncompleteGammaCalc I Γ Dₐ) (oc : ∀ a b, I.lt a b → a ≠ b) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body
      rule5.result rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "b" = b at *
  obtain ⟨hD, hx⟩ := hF
  have ht : t ≠ 0 := K.ne_of_closed_neg_one hx.self_of_nhds
  have hn : n ≠ 0 := oc _ _ hcs.2.1
  have hD1 : ∀ᶠ v in 𝓝 t, b * v ∈ Dₐ (n + 1) := hD.mono fun v => gc.add_one n _
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  obtain ⟨g', hg, hs⟩ := gc.step _ _ hD.self_of_nhds
  have H := ((hg.comp t ((hasDerivAt_id' t).const_mul b)).mul_const n⁻¹).fun_add
    (hΦ.const_mul n⁻¹)
  refine H.congr_deriv ?_
  rw [hs]
  field_simp
  ring

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨incompleteGamma_supported_real, fun E hE => rule5_holdsF (PowerCalc.realWith E) (IncompleteGammaCalc.real hE)
    OrdCalc.real.ne⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨incompleteGamma_supported_complex, fun E hE => rule5_holdsF (PowerCalc.complexWith E) (IncompleteGammaCalc.complex hE)
    OrdCalc.complex.ne⟩

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads, Heads.incompleteGamma], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads, Heads.incompleteGamma], fun _ _ => antiderivRecHoldsF_self (by decide)⟩


end

end OSR.Rubi.S8_6
