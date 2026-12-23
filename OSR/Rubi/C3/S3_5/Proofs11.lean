module

public import OSR.Rubi.C3.S3_5.Stated4
public import OSR.Heads.LogGamma
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.BranchCutBody

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: `u ln(Γ(v))` over ℂ, off the branch cuts (core v2 layout, docs/core-v2.md)

`ln(Γ(v)) - LogGamma[v]` is a multiple of `2 π i` that does not change where both are off their
cuts. -/

namespace OSR.Rubi.S3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The gamma function is not constant near any point: its reciprocal is entire, 0 at 0, and 1 at 1.
-/
theorem not_eventually_Gamma_eq (z c : ℂ) : ∀ᶠ w in 𝓝[≠] z, Complex.Gamma w ≠ c := by
  have hd : AnalyticOnNhd ℂ (fun s => (Complex.Gamma s)⁻¹) Set.univ :=
    Complex.differentiable_one_div_Gamma.differentiableOn.analyticOnNhd isOpen_univ
  rcases (hd z trivial).eventually_eq_or_eventually_ne (analyticAt_const (v := c⁻¹)) with h | h
  · have h := hd.eq_of_eventuallyEq analyticOnNhd_const h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Complex.Gamma_zero, Complex.Gamma_one, inv_zero, inv_one] at h0 h1
    exact absurd (h0.trans h1.symm) zero_ne_one
  · exact h.mono fun w hw h => hw (by rw [h])

/-- `Γ(v)` varies where a differentiable `v` is not constant. -/
theorem varies_Gamma {v : ℂ → ℂ} {t : ℂ} (hd : ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ v s)
    (hn : ¬∀ᶠ s in 𝓝 t, v s = v t) (h0 : ∀ᶠ s in 𝓝 t, ∀ n : ℕ, v s ≠ -n) :
    Varies t fun s => Complex.Gamma (v s) := by
  refine .of_nonconstant ((hd.and h0).mono fun s h =>
    (Complex.differentiableAt_Gamma _ h.2).comp s h.1) fun hc => ?_
  have h1 : Tendsto v (𝓝[≠] t) (𝓝[≠] v t) := tendsto_nhdsWithin_iff.2
    ⟨hd.self_of_nhds.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_ne_of_nonconstant hd hn (v t)⟩
  obtain ⟨s, h2, h3⟩ := ((h1.eventually (not_eventually_Gamma_eq (v t) (Complex.Gamma (v t)))).and
    (nhdsWithin_le_nhds hc)).exists
  exact h2 h3

/-- `ln(Γ(w)) - LogGamma[w]` has derivative 0 where both are off their cuts. -/
theorem hasDerivAt_log_Gamma_sub {w : ℂ} (h : w ∈ Complex.slitPlane)
    (hG : Complex.Gamma w ∈ Complex.slitPlane) :
    HasDerivAt (fun w => Complex.log (Complex.Gamma w) + -Heads.complexLogGamma w) 0 w := by
  have h1 := Heads.hasDerivAt_complexLogGamma h
  have h2 : HasDerivAt Complex.Gamma (Complex.Gamma w * complexPolyGamma 0 w) w := by
    have h3 := h1.cexp
    rw [Heads.exp_complexLogGamma h] at h3
    exact h3.congr_of_eventuallyEq (by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds h] with s h
      exact (Heads.exp_complexLogGamma h).symm)
  refine ((h2.clog hG).fun_add h1.fun_neg).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ (Complex.slitPlane_ne_zero hG), add_neg_cancel]

/-- `rule44` over ℂ, off the branch cuts, where `v` is differentiable and not constant. -/
def rule44_nonconstant : CRule := {rule44 with
  id := rule44.id ++ "_nonconstant"
  conditions := rule44.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩,
      Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.head ⟨"hypergeo0", "gamma"⟩ (.args [.fn "v" (.args
        [.var "x"])])))]
  offCutComplex := [(.head ⟨"hypergeo0", "gamma"⟩ (.args [.fn "v" (.args [.var "x"])])),
    (.fn "v" (.args [.var "x"]))]}

/-- The heads `rule44_nonconstant` uses, with their registered meanings. -/
noncomputable def rule44_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.gamma,
    OSR.Heads.logGamma,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem gamma_reads {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule44_nonconstant.heads) :
    (∀ z, E.head ⟨"hypergeo0", "gamma"⟩ [z] = Complex.Gamma z) ∧
      (∀ z, E.headDefined ⟨"hypergeo0", "gamma"⟩ [z] ↔ ∀ n : ℕ, z ≠ -n) ∧
      (∀ z, E.head ⟨"rubi1", "LogGamma"⟩ [z] = Heads.complexLogGamma z) ∧
      ∀ z, E.headDefined ⟨"rubi1", "LogGamma"⟩ [z] ↔ z ∈ Complex.slitPlane := by
  have h1 := hE Heads.gamma (by simp [rule44_nonconstant.heads]) _ rfl
  have h2 := hE Heads.logGamma (by simp [rule44_nonconstant.heads]) _ rfl
  simp only [Ext.Gives, Heads.gamma, Heads.logGamma] at h1 h2
  exact ⟨fun z => (h1 [z]).1, fun z => (h1 [z]).2, fun z => (h2 [z]).1, fun z => (h2 [z]).2⟩

/-- What the conditions on `v` say near a point near which the integrand is defined. -/
theorem rule44_nonconstant_v {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule44_nonconstant.heads)
    {env : String → ℂ} {t : ℂ}
    (hc : ∀ c ∈ rule44_nonconstant.conditions, CondF (Interp.complex.withExt E)
      (PowerExt.complexWith E) env c)
    (hv : ∀ᶠ s in 𝓝 t, E.fnDefined "v" [s] ∧ ∀ n : ℕ, E.fn "v" [s] ≠ -n) :
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℂ (fun s => E.fn "v" [s]) s) ∧
      ¬∀ᶠ s in 𝓝 t, E.fn "v" [s] = E.fn "v" [t] := by
  obtain ⟨g1, g2, -, -⟩ := gamma_reads hE
  simp [rule44_nonconstant, rule44, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF,
    evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, Interp.withExt, g1, g2] at hc
  obtain ⟨⟨-, du⟩, -, nu⟩ := hc
  have du := (readsDifferentiable_complex (by simp [rule44_nonconstant.heads]) hE _).1 du
  have nu := (readsNonconstant_complex (by simp [rule44_nonconstant.heads]) hE _).1 nu
  exact ⟨(eventually_eventually_nhds.2 hv).mono fun s h => du s h, nu t hv⟩

/-- RUBI 3.5 #31 over ℂ, off the branch cuts of `ln(Γ(v))` and `LogGamma[v]`. -/
theorem rule44_nonconstant_v2fractional_complex : CRule.HoldsFX rule44_nonconstant.heads
    rule44_nonconstant .complex := by
  refine holdsFX_offCut_body (by decide) (by simp [Supported, rule44_nonconstant.heads, Heads.gamma,
    Heads.logGamma, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => cutThin_of_varies (x := "x") fun env hc t ht e he => ?_)
    fun E hE => show AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule44_nonconstant.conditions
      (cutAway rule44.body rule44_nonconstant.offCutComplex) rule44.result rule44.integrals from
      antiderivRecHoldsF_cutAway half_offLog fun env hc t ht => ?_
  · obtain ⟨g1, g2, -, -⟩ := gamma_reads hE
    simp [rule44_nonconstant, rule44, DefinedF, DefinedArgsF, evalF, evalArgsF, Interp.withExt, g1,
      g2] at ht
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := ht
    obtain ⟨hd, hn⟩ := rule44_nonconstant_v hE hc (h1.and h2)
    rcases List.mem_pair.1 he with rfl | rfl
    · refine ⟨?_, (varies_Gamma hd hn h2).congr fun v => ?_⟩
      · simpa [rule44_nonconstant, rule44, DefinedF, DefinedArgsF, evalF, evalArgsF, Interp.withExt,
          g2] using ⟨h1, h2⟩
      · simp only [evalF, evalArgsF, Interp.withExt, Function.update_self, g1]
    · refine ⟨?_, (Varies.of_nonconstant hd hn).congr fun v => ?_⟩
      · simpa [rule44_nonconstant, rule44, DefinedF, DefinedArgsF, evalF, evalArgsF,
          Interp.withExt] using h1
      · simp only [evalF, evalArgsF, Interp.withExt, Function.update_self]
  · obtain ⟨g1, g2, g3, g4⟩ := gamma_reads hE
    have ht1 := ht.mono fun _ h => h.1
    have hcut := ht.mono fun _ h => h.2
    simp [rule44_nonconstant, rule44, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, offLog,
      Interp.withExt, g1, g2, g3, g4] at ht1 hcut ⊢
    simp [rule44_nonconstant, rule44, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF,
      evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, offLog, Interp.withExt, g1,
      g2] at hc
    obtain ⟨⟨-, du⟩, -⟩ := hc
    have du := (readsDifferentiable_complex (by simp [rule44_nonconstant.heads]) hE _).1 du
    obtain ⟨hu, -, -⟩ := ht1
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcut
    refine ⟨⟨hu, h4⟩, fun Φ H1 H2 => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩⟩
    have hv : DifferentiableAt ℂ (fun s => E.fn "v" [s]) t := du t (h1.and h2)
    have H := (hasDerivAt_log_Gamma_sub h4.2.self_of_nhds h3.self_of_nhds).comp t hv.hasDerivAt
    refine ((H.fun_mul H1).fun_add H2).congr_deriv ?_
    simp only [Function.comp]
    change 0 * _ * _ + (Complex.log _ + -_) * _ + _ = _ * Complex.log _
    ring

end OSR.Rubi.S3_5
