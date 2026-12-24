module

public import OSR.Rubi.C3.S3_5.Stated
public import OSR.Rubi.C3.S3_5.Stated6
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.ReductionDerivative

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: a rearranged integral, and two rules over ℝ -/

namespace OSR.Rubi.S3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.5 #15: the factors in another order. -/
theorem rule22_holdsF {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  intro env hcs t hF
  simp [rule22, DefinedF, evalF, recEnv, -eventually_and] at hF ⊢
  exact ⟨hF.mono fun v w => by tauto, fun Φ hΦ => hΦ.congr_deriv (by ring)⟩

/-- RUBI 3.5 #15, over ℝ. -/
theorem rule22_fractional_real : rule22.HoldsF .real := rule22_holdsF

/-- RUBI 3.5 #15, over ℂ. -/
theorem rule22_fractional_complex : rule22.HoldsF .complex := rule22_holdsF

/-- RUBI 3.5 #26, with `ln |·|` over ℝ. -/
theorem rule33_real_form_v2fractional_real : rule33_real_form.HoldsFX rule33_real_form.heads .real :=
  ⟨by simp [Supported, rule33_real_form.heads, Heads.derivative, Heads.differentiable], fun E hE env hc t hF => by
    have rd := readsDerivative_real (by simp [rule33_real_form.heads]) hE
    have dd := readsDifferentiable_real (by simp [rule33_real_form.heads]) hE
    have K := PowerCalc.realWith E
    have lc := LogCalc.realWith E
    simp [rule33_real_form, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, evalBodies, eval, evalArgs, Defined,
      DefinedArgs, DefinedSomewhere, recEnv, dd _, K.pow_neg_one] at hc hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    obtain ⟨⟨eu, du⟩, hb⟩ := hc
    obtain ⟨⟨hu, lu⟩, h0⟩ := hF
    have la := h0.mono fun v h => K.ne_of_closed_neg_one h
    have hd := (eventually_eventually_nhds.2 hu).mono fun v h => (rd.at h (du v h)).1.2
    have u0 := lu.mono fun _ h => lc.ln_ne _ h
    refine ⟨⟨⟨⟨.of_forall fun _ => trivial, la⟩, eu, hd⟩, hu, u0.mono fun _ h => .inl h⟩, fun Φ hΦ =>
      ⟨⟨⟨⟨.of_forall fun _ => trivial, la⟩, hu, lu⟩, .inl hb⟩, ?_⟩⟩
    have H2 := chain (f := fun v => (Interp.real.withExt E).ext.fn "u" [v]) (lc.ln _ lu.self_of_nhds)
      (rd.at hu (du t hu)).2
    have H3 := chain (f := fun v => env "a" + env "b" * v) (Real.hasDerivAt_log la.self_of_nhds)
      (((hasDerivAt_id' t).const_mul (env "b")).const_add _)
    refine (((H3.fun_mul H2).mul_const (env "b")⁻¹).fun_add ((hΦ.const_mul (env "b")⁻¹).fun_neg)).congr_deriv ?_
    have h1 := mul_inv_cancel₀ hb
    linear_combination (Interp.real.withExt E).ln ((Interp.real.withExt E).ext.fn "u" [t]) * (env "a" + env "b" * t)⁻¹ * h1⟩

/-- RUBI 3.5 #31, over ℝ, where `v` is positive. -/
theorem rule44_positive_v2fractional_real : rule44_positive.HoldsFX rule44_positive.heads .real :=
  ⟨by simp [Supported, rule44_positive.heads, Heads.gamma, Heads.logGamma, Heads.above], fun E hE env hc t hF => by
    have h1 := hE Heads.gamma (by simp [rule44_positive.heads]) _ rfl
    have h2 := hE Heads.logGamma (by simp [rule44_positive.heads]) _ rfl
    have h3 := hE Heads.above (by simp [rule44_positive.heads]) _ rfl
    have g1 : ∀ z, E.head ⟨"hypergeo0", "gamma"⟩ [z] = Real.Gamma z := fun z => (h1 [z]).1
    have g2 : ∀ z, E.headDefined ⟨"hypergeo0", "gamma"⟩ [z] ↔ ∀ n : ℕ, z ≠ -n := fun z => (h1 [z]).2
    have g3 : ∀ z, E.head ⟨"rubi1", "LogGamma"⟩ [z] = Heads.realLogGamma z := fun z => (h2 [z]).1
    have g4 : ∀ z, E.headDefined ⟨"rubi1", "LogGamma"⟩ [z] ↔ 0 < z := fun z => (h2 [z]).2
    simp [rule44_positive, rule44, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, Interp.withExt, g1, g2, g3, g4,
      -eventually_and] at hF ⊢
    have hp := hc _ (List.mem_cons_self)
    simp only [CondF, evalFns, evalBodies, Interp.withExt] at hp
    have hp := (h3 _ _).1 hp.2.2
    simp [Heads.aboveMeaning, eval, evalArgs, Defined, DefinedArgs] at hp
    have hv := hF.mono fun v w => hp v w.2.1.1
    have e : ∀ v, 0 < E.fn "v" [v] → Interp.real.ln (Real.Gamma (E.fn "v" [v])) = Heads.realLogGamma (E.fn "v" [v]) :=
      fun v h => (Heads.realLogGamma_eq h).symm
    refine ⟨⟨hF.mono fun v w => w.1, (hF.and hv).mono fun v w => ⟨w.1.1, w.1.2.1.1, w.2⟩⟩, fun Φ _ H2 =>
      ⟨(hF.and hv).mono fun v w => ⟨w.1.2, w.1.2.1.1, w.2⟩, ?_⟩⟩
    rw [e t hv.self_of_nhds]
    exact H2.congr_of_eventuallyEq (hv.mono fun v h => by beta_reduce; rw [e v h]; ring)⟩

end OSR.Rubi.S3_5
