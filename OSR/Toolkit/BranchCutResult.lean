module

public import OSR.Toolkit.BranchCutLogarithm

@[expose] public section

/-!
# Rules that leave out a branch cut of the result only

`holdsFX_offCut` gives the proof in `offLog` only that the integrand is defined, so the listed cuts have to
follow from it. Here the proof may also use that every listed expression is off its cut, which a result
with a logarithm that the integrand does not have needs.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `holdsFX_offCut` for a rule without residual integrals whose result has further branch cuts. -/
theorem holdsFX_offCut_result {hs : List HeadSem} {r : CRule}
    (hr : (decide (r.shape = .antideriv) && offCutReady r) = true) (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, CondF (offLog E) (offLogPower E) env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E) (Function.update env r.x v) r.body) →
      (∀ᶠ v in 𝓝 t, ∀ e ∈ r.offCutComplex,
        evalF (offLog E) (offLogPower E) (Function.update env r.x v) e ∈ Complex.slitPlane) →
      (∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E) (Function.update env r.x v) r.result) ∧
        HasDerivAt (fun v => evalF (offLog E) (offLogPower E) (Function.update env r.x v) r.result)
          (evalF (offLog E) (offLogPower E) (Function.update env r.x t) r.body) t) :
    r.HoldsFX hs .complex := by
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  have h2 := h E hE
  simp only [offCutReady, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Bool.not_eq_true', List.all_eq_true] at hr
  obtain ⟨hs, ⟨⟨⟨⟨⟨⟨-, hex⟩, hne⟩, hF⟩, hG⟩, -⟩, hl⟩, hcs⟩ := hr
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · simp [hes] at hne
  rw [hes] at h1 h2 hl
  refine ⟨h1, ?_⟩
  simp only [CRule.HoldsShapeF, CRule.offCut, hex, CRule.HoldsShapeOfF, hs]
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedF_cutAway_complex r.body (e :: es)).1 hv
  obtain ⟨h3, h4⟩ := h2 env (fun c hm => condF_offLog (hcs c hm) (hc c hm)) t
    (ht'.mono fun v hv => (definedF_offLog_and (fun e he => (hv.2 e he).2) _).1 hF hl hv.1)
    (ht'.mono fun v hv e he => by rw [evalF_offLog]; exact (hv.2 e he).2)
  refine ⟨h3.mono fun v => (definedF_of_offLog_and _).1 hG, ?_⟩
  simp only [evalF_offLog] at h4
  simpa only [evalF_cutAway] using h4

end OSR.Toolkit
