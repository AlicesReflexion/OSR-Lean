module

public import OSR.Toolkit.BranchCutPoints
public import OSR.Rubi.C8.S8_6.Lemmas
public import OSR.Heads.IncompleteGamma
public import OSR.Toolkit.ExcludedArguments
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Rubi.C8.S8_6.Stated
public import OSR.Toolkit.LawsWithHeads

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


/-- By parts, with `x` as the integral of `1`. -/
theorem rule21_holdsShapeF (K : PowerCalc I P) (A : FunCalc I) (Lc : LogCalc I)
    (gc : IncompleteGammaCalc I Γ Dₐ)
    (hg : ∀ p, ∀ z ∈ Dₐ p, z ≠ 0 → P.powDefined z (p + -1) ∧
      HasDerivAt (Γ p) (-(P.pow z (p + -1) * I.exp (-z))) z)
    (he : ∀ u w, I.lnDefined u → P.powDefined u w ∧ P.pow u w = I.exp (I.ln u * w)) :
    rule21.HoldsShapeF I P := by
  constructor
  · intro env hcs t hF e he
    obtain rfl := List.mem_singleton.1 he
    simp [rule21, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
    obtain ⟨hd, hb, hc, hn⟩ := hcs
    obtain ⟨⟨hp, hl⟩, -⟩ := hF
    exact ⟨⟨hp.filter_mono nhdsWithin_le_nhds, hl.filter_mono nhdsWithin_le_nhds⟩,
      eventually_ne_zero_log K Lc hb hn hp.self_of_nhds hl.self_of_nhds⟩
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule21, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨hd, hb, hc, hn⟩ := hcs
  obtain ⟨⟨⟨hp, hl⟩, hD⟩, -, hr⟩ := hF
  have h1 : ∀ᶠ v in 𝓝 t, P.powDefined (d * (a + b * I.ln (c * P.pow v n))) (p + -1) :=
    (hD.and hr).mono fun v h => (hg _ _ h.1 (mul_ne_zero hd h.2)).1
  have h2 : ∀ᶠ v in 𝓝 t, P.powDefined (c * P.pow v n) (b * d) := hl.mono fun v h => (he _ _ h).1
  have h3 : ∀ᶠ v in 𝓝 t, P.pow (c * P.pow v n) (b * d) ≠ 0 := hl.mono fun v h => by
    rw [(he _ _ h).2]; exact A.exp_ne _
  have h4 : ∀ᶠ v in 𝓝 t, ¬P.pow (c * P.pow v n) (b * d) = 0 ∨
      P.powDefined (P.pow (c * P.pow v n) (b * d)) (-1) := h3.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hz := hasDerivAt_log_arg K Lc (a := a) (b := b) (d := d) hp.self_of_nhds hl.self_of_nhds
  have hG := (hg _ _ hD.self_of_nhds (mul_ne_zero hd hr.self_of_nhds)).2.comp t hz
  have hx := K.ne_zero _ _ hp.self_of_nhds
  have H := ((hasDerivAt_id' t).fun_mul hG).fun_add (hΦ.const_mul (b * d * n * I.exp (-(a * d))))
  refine H.congr_deriv ?_
  have h5 : I.exp (-(d * (a + b * I.ln (c * P.pow t n)))) =
      I.exp (-(a * d)) * (P.pow (c * P.pow t n) (b * d))⁻¹ := by
    rw [(he _ _ hl.self_of_nhds).2, ← A.exp_neg, ← A.exp_add]
    congr 1
    ring
  have h6 := h3.self_of_nhds
  simp only [Function.comp, h5]
  field_simp
  ring

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨incompleteGamma_supported_real, fun E hE => rule21_holdsShapeF (PowerCalc.realWith E)
    (FunCalc.realWith E) (LogCalc.realWith E) (IncompleteGammaCalc.real hE)
    (fun p z hz h0 => by
      refine ⟨?_, sub_eq_add_neg p 1 ▸ hasDerivAt_realIncompleteGamma hz⟩
      rcases hz with hz | ⟨n, rfl⟩
      · exact Or.inl hz
      · exact Or.inr ⟨h0, n, by push_cast; ring⟩)
    fun u w hu => ⟨Or.inl hu, Real.rpow_def_of_pos hu w⟩⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule21` over ℂ, off the branch cut and the excluded points. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  holdsFX_offCut_away (by decide) incompleteGamma_supported_complex
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule21]) (by simp [rule21])
      (by decide) (by decide))
    fun E hE => let H := IncompleteGammaCalc.complex hE
      rule21_holdsShapeF (Laws.offLog E).pow (Laws.offLog E).fn (LogCalc.offLog E)
        ⟨H.head, H.dom, H.add_one, H.sub_one, H.step⟩
        (fun p z hz h0 => by
          refine ⟨?_, sub_eq_add_neg p 1 ▸ hasDerivAt_complexIncompleteGamma hz⟩
          rcases hz with hz | ⟨n, rfl⟩
          · exact Or.inl hz
          · exact Or.inr ⟨h0, n, by push_cast; ring⟩)
        fun u w hu => ⟨Or.inl hu, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hu) w⟩

end

end OSR.Rubi.S8_6
