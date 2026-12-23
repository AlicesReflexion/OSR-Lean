module

public import OSR.Toolkit.RealRule

@[expose] public section

/-!
# Rules without heads, over ℝ with an open part

`CRule.HoldsFX` reads a rule in `Interp.real.withExt E` for every `E`. If no part of the rule
contains a head or a function metavariable, that is the same as reading it in `Interp.real`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- `e` contains no head, no function metavariable, and no binder. -/
def headFree : Expr → Bool
  | .var _ | .int _ | .const _ => true
  | .app1 _ a => headFree a
  | .app2 _ a b => headFree a && headFree b
  | .pow a b => headFree a && headFree b
  | .nil | .cons _ _ | .head _ _ | .fn _ _ | .bind _ _ _ _ => false

/-- `headFree` for a condition. -/
def headFreeCond : Cond → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b => headFree a && headFree b
  | .int a | .nint a | .rat a | .nrat a | .defined a => headFree a
  | .or c d => headFreeCond c && headFreeCond d
  | .pred _ _ _ _ => false

variable (E : Ext ℝ)

theorem evalF_withExt (A : String → ℝ) : ∀ {e : Expr}, headFree e = true →
    evalF (Interp.real.withExt E) (PowerExt.realWith E) A e = evalF Interp.real PowerExt.real A e
  | .var _, _ | .int _, _ | .const .pi, _ => rfl
  | .app1 o a, h => by
    have := evalF_withExt A (e := a) h
    cases o <;> simp only [evalF, this] <;> rfl
  | .app2 o a b, h => by
    simp only [headFree, Bool.and_eq_true] at h
    have h₁ := evalF_withExt A h.1
    have h₂ := evalF_withExt A h.2
    cases o <;> simp only [evalF, h₁, h₂] <;> rfl
  | .pow a b, h => by
    simp only [headFree, Bool.and_eq_true] at h
    have h₁ := evalF_withExt A h.1
    have h₂ := evalF_withExt A h.2
    simp only [evalF, h₁, h₂]
    rfl

theorem definedF_withExt (A : String → ℝ) : ∀ {e : Expr}, headFree e = true →
    (DefinedF (Interp.real.withExt E) (PowerExt.realWith E) A e ↔
      DefinedF Interp.real PowerExt.real A e)
  | .var _, _ | .int _, _ | .const _, _ => Iff.rfl
  | .app1 o a, h => by
    have h₁ := definedF_withExt A (e := a) h
    have h₂ := evalF_withExt E A (e := a) h
    cases o <;> simp only [DefinedF, h₁, h₂] <;> rfl
  | .app2 o a b, h => by
    simp only [headFree, Bool.and_eq_true] at h
    have h₁ := definedF_withExt A h.1
    have h₂ := definedF_withExt A h.2
    have h₃ := evalF_withExt E A h.1
    have h₄ := evalF_withExt E A h.2
    cases o <;> simp only [DefinedF, h₁, h₂, h₃, h₄] <;> rfl
  | .pow a b, h => by
    simp only [headFree, Bool.and_eq_true] at h
    have h₁ := definedF_withExt A h.1
    have h₂ := definedF_withExt A h.2
    have h₃ := evalF_withExt E A h.1
    have h₄ := evalF_withExt E A h.2
    simp only [DefinedF, h₁, h₂, h₃, h₄]
    rfl

theorem condF_withExt (A : String → ℝ) : ∀ {c : Cond}, headFreeCond c = true →
    CondF (Interp.real.withExt E) (PowerExt.realWith E) A c → CondF Interp.real PowerExt.real A c
  | .or c d, h, h' => by
    simp only [headFreeCond, Bool.and_eq_true] at h
    exact h'.imp (condF_withExt A h.1) (condF_withExt A h.2)
  | .ne a b, h, h' | .gt a b, h, h' | .eq a b, h, h' | .ge a b, h, h' => by
    simp only [headFreeCond, Bool.and_eq_true] at h
    have h₁ := definedF_withExt E A h.1
    have h₂ := definedF_withExt E A h.2
    have h₃ := evalF_withExt E A h.1
    have h₄ := evalF_withExt E A h.2
    simp only [CondF, h₁, h₂, h₃, h₄] at h'
    exact h'
  | .defined a, h, h' => (definedF_withExt E A h).1 h'
  | .int a, h, h' | .nint a, h, h' | .rat a, h, h' | .nrat a, h, h' => by
    have h₁ := definedF_withExt E A (e := a) h
    have h₃ := evalF_withExt E A (e := a) h
    simp only [CondF, h₁, h₃] at h'
    exact h'

variable {x N : String} {cs : List Cond} {F H g κe e : Expr}

theorem headFree_away : ∀ {es : List Expr}, headFree F = true → es.all headFree = true →
    headFree (away F es) = true
  | [], h, _ => h
  | e :: es, h, h' => by
    simp only [List.all_cons, Bool.and_eq_true] at h'
    simp only [away, headFree, headFree_away h h'.2, h'.1, Bool.and_self]

/-- A substitution rule without heads holds over ℝ with every open part if it holds over ℝ. -/
theorem antiderivSubstHoldsF_withExt (hc : cs.all headFreeCond = true) (hF : headFree F = true)
    (hH : headFree H = true) (hg : headFree g = true) (hκ : headFree κe = true)
    (h : AntiderivSubstHoldsF Interp.real PowerExt.real x cs F (.app2 .mul κe (.var N)) [(N, H)]
      [(N, g)]) :
    AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) x cs F
      (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  intro env hcs t hF'
  have hG : headFree (.app2 .mul κe (.var N)) = true := by simp only [headFree, hκ, Bool.and_self]
  have hs : ∀ m v, substAtF (Interp.real.withExt E) (PowerExt.realWith E) env [(N, g)] x m v =
      substAtF Interp.real PowerExt.real env [(N, g)] x m v := fun m v => by
    unfold substAtF
    by_cases hm : m = N
    · simp only [hm, List.lookup, beq_self_eq_true]
      exact evalF_withExt E _ hg
    · simp only [List.lookup, beq_false_of_ne hm]
  have hS : ∀ Φ v, substEnvF (Interp.real.withExt E) (PowerExt.realWith E) env [N] [(N, g)] Φ x v =
      substEnvF Interp.real PowerExt.real env [N] [(N, g)] Φ x v := fun Φ v => by
    simp only [substEnvF, hs]
  obtain ⟨h₁, h₂⟩ := h env (fun c hc' => condF_withExt E _ (List.all_eq_true.1 hc c hc') (hcs c hc')) t
    (hF'.mono fun v => (definedF_withExt E _ hF).1)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain ⟨h₃, h₄⟩ := h₁ i hi
    obtain rfl := List.mem_singleton.1 hi
    refine ⟨h₃.mono fun v hv g' hg' => ?_, ?_⟩
    · obtain rfl : g = g' := by simpa using hg'
      exact (definedF_withExt E _ hg).2 (hv _ hg')
    · rw [hs]
      exact h₄.mono fun v => (definedF_withExt E _ hH).2
  · obtain ⟨h₃, h₄⟩ := h₂ Φ fun i hi => by
      have := hΦ i hi
      obtain rfl := List.mem_singleton.1 hi
      rwa [hs, evalF_withExt E _ hH] at this
    have hG' : ∀ v, evalF (Interp.real.withExt E) (PowerExt.realWith E)
        (substEnvF (Interp.real.withExt E) (PowerExt.realWith E) env [N] [(N, g)] Φ x v)
        (.app2 .mul κe (.var N)) = evalF Interp.real PowerExt.real
          (substEnvF Interp.real PowerExt.real env [N] [(N, g)] Φ x v)
          (.app2 .mul κe (.var N)) := fun v => by rw [hS, evalF_withExt E _ hG]
    constructor
    · filter_upwards [h₃] with v hv
      change DefinedF _ _ (substEnvF _ _ env [N] _ Φ x v) _
      rw [hS]
      exact (definedF_withExt E _ hG).2 hv
    · rw [evalF_withExt E _ hF]
      exact h₄.congr_of_eventuallyEq (.of_forall hG')

/-- The same for a rule that leaves out the zeros of `e`. -/
theorem away_withExt (hc : cs.all headFreeCond = true) (hF : headFree F = true)
    (hH : headFree H = true) (hg : headFree g = true) (hκ : headFree κe = true)
    (he : headFree e = true)
    (h : ExcludedIsolatedF Interp.real PowerExt.real x cs F [e] ∧
      AntiderivSubstHoldsF Interp.real PowerExt.real x cs (away F [e]) (.app2 .mul κe (.var N))
        [(N, H)] [(N, g)]) :
    ExcludedIsolatedF (Interp.real.withExt E) (PowerExt.realWith E) x cs F [e] ∧
      AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) x cs (away F [e])
        (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  refine ⟨fun env hcs t hF' e' he' => ?_, antiderivSubstHoldsF_withExt E hc
    (headFree_away hF (by simp [he])) hH hg hκ h.2⟩
  obtain rfl := List.mem_singleton.1 he'
  simp only [definedF_withExt E _ he, evalF_withExt E _ he]
  exact h.1 env (fun c hc' => condF_withExt E _ (List.all_eq_true.1 hc c hc') (hcs c hc')) t
    (hF'.mono fun v => (definedF_withExt E _ hF).1) _ he'

end OSR.FractionalPower
