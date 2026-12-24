module

public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.BranchCutDirect

@[expose] public section

/-! # Results that are a sum of integrals with locally constant factors

`∫ F dx = φ₁(x) ∫ H₁ dx + … + φₖ(x) ∫ Hₖ dx` with `φᵢ' = 0`, over ℂ off the branch cuts. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem hasDerivAt_sum_locally_constant {𝕜 : Type} [NontriviallyNormedField 𝕜] {φ Φ : String → 𝕜 → 𝕜} {w : Expr → 𝕜} {t : 𝕜} :
    ∀ l : List (String × Expr), (∀ i ∈ l, HasDerivAt (φ i.1) 0 t ∧ HasDerivAt (Φ i.1) (w i.2) t) →
      HasDerivAt (fun v => (l.map fun i => φ i.1 v * Φ i.1 v).sum) (l.map fun i => φ i.1 t * w i.2).sum t
  | [], _ => by simpa using hasDerivAt_const t (0 : 𝕜)
  | i :: l, h => by
    have h1 := hasDerivAt_sum_locally_constant l fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨h2, h3⟩ := h i List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    exact ((h2.fun_mul h3).congr_deriv (by ring)).fun_add h1

/-- A rule whose result is a sum of its integrals with locally constant factors, off its branch cuts. -/
theorem holdsFX_offCut_sum {hs : List HeadSem} {r : CRule}
    (hr : r.shape = .antiderivRec ∧ r.excluded = [] ∧ r.offCutComplex ≠ []) (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → ∀ env : String → ℂ,
      Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env r.conditions → ∀ t : ℂ,
      Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env r.x t) r.body →
      (∀ e ∈ r.offCutComplex,
        val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env r.x t) e ∈ Complex.slitPlane) →
      ∃ φ : String → ℂ → ℂ,
        (∀ (Φ : String → ℂ → ℂ) v, val (Interp.complex.withExt E) (PowerExt.complexWith E)
          (recEnv env (r.integrals.map (·.1)) Φ r.x v) r.result = (r.integrals.map fun i => φ i.1 v * Φ i.1 v).sum) ∧
        (∀ i ∈ r.integrals, HasDerivAt (φ i.1) 0 t ∧
          Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env r.x t) i.2) ∧
        (∀ Φ : String → ℂ → ℂ, Dom (Interp.complex.withExt E) (PowerExt.complexWith E)
          (recEnv env (r.integrals.map (·.1)) Φ r.x t) r.result) ∧
        (r.integrals.map fun i => φ i.1 t *
          val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env r.x t) i.2).sum =
            val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env r.x t) r.body) :
    r.HoldsFX hs .complex :=
  holdsFX_offCut_rec hr hsup hthin fun E hE env hc t hF => by
    have L := Laws.complexWith E
    have h1 := hF.mono fun v hv => h E hE env (L.conds hc) v ((L.read _ _).2.1 hv.1) fun e he => (L.read _ e).1 ▸ (hv.2 e he).2
    refine ⟨fun i hi => h1.mono fun v ⟨_, _, h2, _⟩ => (L.read _ _).2.2 (h2 i hi).2, fun Φ hΦ =>
      ⟨h1.mono fun v ⟨_, _, _, h2, _⟩ => (L.read _ _).2.2 (h2 Φ), ?_⟩⟩
    obtain ⟨φ, e, h2, -, h3⟩ := h1.self_of_nhds
    simp only [(L.read _ _).1, e]
    rw [← h3]
    exact hasDerivAt_sum_locally_constant (w := fun H => val (Interp.complex.withExt E) (PowerExt.complexWith E)
      (Function.update env r.x t) H) _ fun i hi => ⟨(h2 i hi).1, (L.read _ _).1 ▸ hΦ i hi⟩

end OSR.Toolkit
