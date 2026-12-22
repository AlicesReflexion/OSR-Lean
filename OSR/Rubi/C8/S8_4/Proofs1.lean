module

public import OSR.Rubi.C8.S8_4.Lemmas
public import OSR.Heads.SinIntegral
public import OSR.Heads.CosIntegral
public import OSR.Toolkit.IntegralFunctions
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.4: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
integral function (`IntegralCalc`, in `OSR.Toolkit.IntegralFunctions`); the statements over ℝ and
over ℂ are its instances. -/

namespace OSR.Rubi.S8_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule9_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "SinIntegral"⟩ G I.sin D)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body
      rule9.result rule9.integrals := by
  intro env hcs t hF
  simp [rule9, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm := h1 m hcs.2.1
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.parts_sq K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨sinIntegral_supported_real, fun E hE => rule9_holdsF (PowerCalc.realWith E) (sinIntegralCalc_real hE)
    (fun _ => lt_zero_add_one_ne_real)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨sinIntegral_supported_complex, fun E hE => rule9_holdsF (PowerCalc.complexWith E) (sinIntegralCalc_complex hE)
    (fun _ => lt_zero_add_one_ne_complex)⟩

theorem rule10_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body
      rule10.result rule10.integrals := by
  intro env hcs t hF
  simp [rule10, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm := h1 m hcs.2.1
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.parts_sq K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨cosIntegral_supported_real, fun E hE => rule10_holdsF (PowerCalc.realWith E) (cosIntegralCalc_real hE)
    (fun _ => lt_zero_add_one_ne_real)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨cosIntegral_supported_complex, fun E hE => rule10_holdsF (PowerCalc.complexWith E) (cosIntegralCalc_complex hE)
    (fun _ => lt_zero_add_one_ne_complex)⟩

theorem rule28_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CosIntegral"⟩ G I.cos D)
    (Lc : LogCalc I) (h0 : ∀ u ∈ D, u ≠ 0) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body
      rule28.result rule28.integrals := by
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨hp, hl⟩, hD⟩ := hF
  have hx := K.ne_zero _ _ hp.self_of_nhds
  have hi : ∀ᶠ v in 𝓝 t, (¬d = 0 ∧ ¬a + b * I.ln (c * P.pow v n) = 0) ∨
      P.powDefined (d * (a + b * I.ln (c * P.pow v n))) (-1) := hD.mono fun v hv => by
    exact Or.inr (K.defined_neg_one (h0 _ hv))
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hu := h0 _ hD.self_of_nhds
  have hG := ic.log_arg K Lc hp.self_of_nhds hl.self_of_nhds hD.self_of_nhds hu
  have H := ((hasDerivAt_id' t).fun_mul hG).fun_add (hΦ.const_mul (b * d * n)).fun_neg
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  have hd := left_ne_zero_of_mul hu
  have hr := right_ne_zero_of_mul hu
  field_simp
  ring_nf

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨cosIntegral_supported_real, fun E hE => rule28_holdsF (PowerCalc.realWith E) (cosIntegralCalc_real hE)
    (LogCalc.realWith E) (fun _ h => ne_of_gt h)⟩

end

end OSR.Rubi.S8_4
