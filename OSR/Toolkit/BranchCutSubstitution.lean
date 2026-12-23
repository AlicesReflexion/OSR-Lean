module

public import OSR.Toolkit.BranchCutLogarithm

@[expose] public section

/-!
# Substitution rules off their branch cuts

`holdsFX_offCut` for the shape `antiderivSubst`, whose result has antiderivatives at the values of
other expressions.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {E : Ext ℂ}

theorem substAtF_offLog (env : String → ℂ) (subs : List (String × Expr)) (x h : String) (v : ℂ) :
    substAtF (offLog E) (offLogPower E) env subs x h v =
      substAtF (Interp.complex.withExt E) (PowerExt.complexWith E) env subs x h v := by
  simp only [substAtF, evalF_offLog]

theorem substEnvF_offLog (env : String → ℂ) (holes : List String) (subs : List (String × Expr))
    (Φ : String → ℂ → ℂ) (x : String) (v : ℂ) :
    substEnvF (offLog E) (offLogPower E) env holes subs Φ x v =
      substEnvF (Interp.complex.withExt E) (PowerExt.complexWith E) env holes subs Φ x v := by
  simp only [substEnvF, substAtF_offLog]

variable {x : String} {cs : List Cond} {F G : Expr} {es : List Expr}
  {ints subs : List (String × Expr)}

/-- `antiderivRecHoldsF_offCut` for a rule with substitutions. -/
theorem antiderivSubstHoldsF_offCut (hF : plainBodies F = true) (hG : plainBodies G = true)
    (hi : ∀ i ∈ ints, plainBodies i.2 = true)
    (hs : ∀ i ∈ ints, ∀ g, subs.lookup i.1 = some g → plainBodies g = true)
    (hl : Listed es F = true) (hcs : ∀ c ∈ cs, plainCond c = true)
    (h : AntiderivSubstHoldsF (offLog E) (offLogPower E) x cs F G ints subs) :
    AntiderivSubstHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) x cs
      (cutAway F es) G ints subs := by
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedF_cutAway_complex F es).1 hv
  obtain ⟨h1, h2⟩ := h env (fun c hm => condF_offLog (hcs c hm) (hc c hm)) t
    (ht'.mono fun v hv => (definedF_offLog_and (fun e he => (hv.2 e he).2) F).1 hF hl hv.1)
  simp only [substAtF_offLog, substEnvF_offLog, evalF_offLog] at h1 h2
  refine ⟨fun i him => ⟨(h1 i him).1.mono fun v hv g hg =>
      (definedF_of_offLog_and g).1 (hs i him g hg) (hv g hg),
    (h1 i him).2.mono fun v => (definedF_of_offLog_and i.2).1 (hi i him)⟩, fun Φ hΦ => ?_⟩
  obtain ⟨h3, h4⟩ := h2 Φ hΦ
  refine ⟨h3.mono fun v => (definedF_of_offLog_and G).1 hG, ?_⟩
  simpa only [evalF_cutAway] using h4

/-- What `holdsFX_offCut_subst` asks of a rule besides its proof; `by decide` shows it. -/
def offCutSubstReady (r : CRule) : Bool :=
  decide (r.shape = .antiderivSubst) && r.excluded.isEmpty && !r.offCutComplex.isEmpty &&
    plainBodies r.body && plainBodies r.result && r.integrals.all (plainBodies ·.2) &&
    r.integrals.all (fun i => (r.substs.lookup i.1).all plainBodies) &&
    Listed r.offCutComplex r.body && r.conditions.all plainCond

/-- **A substitution rule off its branch cuts over ℂ**, from a proof in `offLog`. -/
theorem holdsFX_offCut_subst {hs : List HeadSem} {r : CRule} (hr : offCutSubstReady r = true)
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs →
      r.HoldsShapeF (offLog E) (offLogPower E)) : r.HoldsFX hs .complex := by
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  have h2 := h E hE
  simp only [offCutSubstReady, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Bool.not_eq_true', List.all_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hshape, hex⟩, hne⟩, hF⟩, hG⟩, hi⟩, hg⟩, hl⟩, hcs⟩ := hr
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · simp [hes] at hne
  · rw [hes] at h1 hl
    refine ⟨h1, ?_⟩
    simp only [CRule.HoldsShapeF, CRule.offCut, hex, CRule.HoldsShapeOfF, hshape] at h2 ⊢
    exact antiderivSubstHoldsF_offCut hF hG hi
      (fun i him g hig => by simpa [hig] using hg i him) hl hcs h2

end OSR.Toolkit
