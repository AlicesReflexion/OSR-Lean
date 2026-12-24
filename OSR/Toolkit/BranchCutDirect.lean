module

public import OSR.Toolkit.BranchCutLogarithm

@[expose] public section

/-!
# Rules with a branch cut where the integrand has other logarithms

`holdsFX_offCut_result_rec` proves a rule in `offLog`, where every logarithm of the integrand must be off its cut.
Here only the listed expressions are: the other logarithms may be anywhere on their domain, as long as the proof
does not differentiate them.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A rule with residual integrals over ℂ, off the listed cuts. -/
theorem holdsFX_offCut_rec {hs : List HeadSem} {r : CRule}
    (hr : r.shape = .antiderivRec ∧ r.excluded = [] ∧ r.offCutComplex ≠ []) (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env r.x v) r.body ∧
        ∀ e ∈ r.offCutComplex,
          DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env r.x v) e ∧
          evalF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env r.x v) e ∈ Complex.slitPlane) →
      (∀ i ∈ r.integrals, ∀ᶠ v in 𝓝 t,
        DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env r.x v) i.2) ∧
      ∀ Φ : String → ℂ → ℂ,
        (∀ i ∈ r.integrals, HasDerivAt (Φ i.1)
          (evalF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env r.x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
            (recEnv env (r.integrals.map (·.1)) Φ r.x v) r.result) ∧
            HasDerivAt (fun v => evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
              (recEnv env (r.integrals.map (·.1)) Φ r.x v) r.result)
              (evalF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env r.x t) r.body) t) :
    r.HoldsFX hs .complex := by
  obtain ⟨hs', hex, hne⟩ := hr
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  have h2 := h E hE
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · exact absurd hes hne
  rw [hes] at h1 h2
  refine ⟨h1, ?_⟩
  simp only [CRule.HoldsShapeF, CRule.offCut, hex, CRule.HoldsShapeOfF, hs']
  intro env hc t ht
  simp only [evalF_cutAway]
  exact h2 env hc t (ht.mono fun v hv => (definedF_cutAway_complex r.body (e :: es)).1 hv)

end OSR.Toolkit
