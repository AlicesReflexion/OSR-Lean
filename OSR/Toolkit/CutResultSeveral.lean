module

public import OSR.Toolkit.BranchCutDirect
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.CutResultLaws

@[expose] public section

/-!
# Rules over ℂ with several integrals in the result, off branch cuts

The result is `A(x) + Σ kᵢ ∫ Hᵢ dx` with constants `kᵢ`.  `holdsFX_offCut_several` reads the rule with logarithms that have a value
only off their cut, and `holdsFX_offCut_values` reads it with the values of core v2, for results whose logarithms jump only inside
the integrals.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_integral_sum {Φ : String → 𝕜 → 𝕜} {k : String → 𝕜} {d : String × Expr → 𝕜} {t : 𝕜} :
    ∀ {Is : List (String × Expr)}, (∀ i ∈ Is, HasDerivAt (Φ i.1) (d i) t) →
      HasDerivAt (fun v => (Is.map fun i => k i.1 * Φ i.1 v).sum) (Is.map fun i => k i.1 * d i).sum t
  | [], _ => by simpa using hasDerivAt_const t (0 : 𝕜)
  | i :: Is, h => by
    simp only [List.map_cons, List.sum_cons]
    exact ((h i (by simp)).const_mul (k i.1)).fun_add (hasDerivAt_integral_sum fun j hj => h j (by simp [hj]))

/-- `G = A + Σ kᵢ Iᵢ` and `F = A' + Σ kᵢ Hᵢ` at one point, and all of them have a value there. -/
def SeveralAt (I : Interp 𝕜) (P : PowerExt I) (x : String) (Is : List (String × Expr)) (F G : Expr) (env : String → 𝕜) (t : 𝕜) : Prop :=
  ∃ (A : 𝕜 → 𝕜) (k : String → 𝕜) (A' : 𝕜),
    (∀ (v : 𝕜) (z : String → 𝕜), val I P (Function.update (fun n => if n ∈ Is.map (·.1) then z n else env n) x v) G =
      A v + (Is.map fun i => k i.1 * z i.1).sum) ∧
    HasDerivAt A A' t ∧ (∀ i ∈ Is, Dom I P (Function.update env x t) i.2) ∧
    (∀ z : String → 𝕜, Dom I P (Function.update (fun n => if n ∈ Is.map (·.1) then z n else env n) x t) G) ∧
    A' + (Is.map fun i => k i.1 * val I P (Function.update env x t) i.2).sum = val I P (Function.update env x t) F

theorem Laws.rec_several_at {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {x : String} {Is : List (String × Expr)}
    {F G : Expr} {env : String → 𝕜} {t : 𝕜} (h : ∀ᶠ t in 𝓝 t, SeveralAt I P x Is F G env t) :
    (∀ i ∈ Is, ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ Is, HasDerivAt (Φ i.1) (evalF I P (Function.update env x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedF I P (recEnv env (Is.map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => evalF I P (recEnv env (Is.map (·.1)) Φ x v) G) (evalF I P (Function.update env x t) F) t := by
  refine ⟨fun i hi => h.mono fun v ⟨_, _, _, _, _, h1, _⟩ => (L.read _ _).2.2 (h1 i hi), fun Φ hΦ => ⟨h.mono fun v hv => ?_, ?_⟩⟩
  · obtain ⟨_, _, _, _, _, _, hG, _⟩ := hv
    exact (L.read _ _).2.2 (hG fun n => Φ n v)
  · obtain ⟨A, k, A', e, hA, -, -, hv⟩ := h.self_of_nhds
    rw [(L.read _ F).1, ← hv]
    refine (hA.fun_add (hasDerivAt_integral_sum (k := k) hΦ)).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
    · simp only [(L.read _ _).1]
    · exact (L.read _ _).1.trans (e v fun n => Φ n v)

end

variable {hs : List HeadSem} {r : CRule}

/-- A rule with several integrals in its result, off the cuts of the functions in the integrand and in the result. -/
theorem holdsFX_offCut_several (hr : (decide (r.shape = .antiderivRec) && offCutReady r) = true)
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → ∀ env : String → ℂ,
      Conds (offLog E) (offLogPower E) env r.conditions → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, Dom (offLog E) (offLogPower E) (Function.update env r.x v) r.body ∧
        ∀ e ∈ r.offCutComplex, val (offLog E) (offLogPower E) (Function.update env r.x v) e ∈ Complex.slitPlane) →
      SeveralAt (offLog E) (offLogPower E) r.x r.integrals r.body r.result env t) :
    r.HoldsFX hs .complex :=
  holdsFX_offCut_result_rec hr hsup hthin fun E hE env hc t hF hcut => by
    have L := Laws.offLog E
    refine L.rec_several_at ?_
    filter_upwards [hF.eventually_nhds, hcut.eventually_nhds] with s h1 h2
    refine h E hE env (L.conds hc) s ?_
    filter_upwards [h1, h2] with v h3 h4
    exact ⟨(L.read _ _).2.1 h3, fun e he => (L.read _ _).1 ▸ h4 e he⟩

/-- The same with the values of core v2: the cuts are used only where the proof needs them. -/
theorem holdsFX_offCut_values (hr : r.shape = .antiderivRec ∧ r.excluded = [] ∧ r.offCutComplex ≠ [])
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → ∀ env : String → ℂ,
      Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env r.conditions → ∀ t : ℂ,
      Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env r.x t) r.body →
      (∀ e ∈ r.offCutComplex, val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env r.x t) e ∈
        Complex.slitPlane) →
      SeveralAt (Interp.complex.withExt E) (PowerExt.complexWith E) r.x r.integrals r.body r.result env t) :
    r.HoldsFX hs .complex :=
  holdsFX_offCut_rec hr hsup hthin fun E hE env hc t hF => by
    have L := Laws.complexWith E
    refine L.rec_several_at (hF.mono fun s hs => ?_)
    exact h E hE env (L.conds hc) s ((L.read _ _).2.1 hs.1) fun e he => (L.read _ _).1 ▸ (hs.2 e he).2

/-- A rule that rewrites the integrand, where the two integrands are equal off the cuts. -/
theorem holdsFX_offCut_rewrite {n : String} {H : Expr} (hr : r.shape = .antiderivRec ∧ r.excluded = [] ∧ r.offCutComplex ≠ [])
    (hi : r.integrals = [(n, H)] ∧ r.result = .var n ∧ n ≠ r.x) (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → ∀ env : String → ℂ, Dom (Interp.complex.withExt E) (PowerExt.complexWith E) env r.body →
      (∀ e ∈ r.offCutComplex, val (Interp.complex.withExt E) (PowerExt.complexWith E) env e ∈ Complex.slitPlane) →
      Dom (Interp.complex.withExt E) (PowerExt.complexWith E) env H ∧
        val (Interp.complex.withExt E) (PowerExt.complexWith E) env H = val (Interp.complex.withExt E) (PowerExt.complexWith E) env r.body) :
    r.HoldsFX hs .complex :=
  holdsFX_offCut_values hr hsup hthin fun E hE env _ t hF hcut => by
    obtain ⟨h1, h2⟩ := h E hE _ hF hcut
    rw [hi.1, hi.2.1]
    refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => ?_, hasDerivAt_const _ _, fun i hi => ?_, fun z => trivial, ?_⟩
    · simp [val, Function.update_of_ne hi.2.2]
    · obtain rfl := List.mem_singleton.1 hi
      exact h1
    · simpa using h2

end OSR.Toolkit
