module

public import OSR.Toolkit.Nonconstant
public import OSRTest.Readings

@[expose] public section

/-!
# `osr1#nonconstant`: worked and must-fail tests

The condition rejects a function that is constant, everywhere or on a part of the line only.  The last
two tests say so for the condition of a rule, in every interpretation that gives the head its meaning.
-/

namespace OSRTest.Nonconstant

open OSR OSR.Heads OSR.Calculus OSR.FractionalPower OSR.Toolkit OSRTest.Readings Filter Topology

/-- The identity satisfies it. -/
theorem nonconstant_id : Says nonconstantMeaning [total fun x => x] := by
  intro t _ h
  have h1 : (fun v : ℝ => v) =ᶠ[𝓝 t] fun _ => t := h
  exact one_ne_zero ((hasDerivAt_id' t).unique ((hasDerivAt_const t t).congr_of_eventuallyEq h1))

/-- `max(0, x) - 1` is `-1` near `-1`. -/
theorem max_eventually : ∀ᶠ v : ℝ in 𝓝 (-1), max 0 v - 1 = max 0 (-1) - 1 := by
  filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with v hv
  rw [max_eq_left hv.le, max_eq_left (by norm_num)]

/-- Must fail: a constant. -/
theorem not_nonconstant_const : ¬ Says nonconstantMeaning [total fun _ => -1] := fun h =>
  h 0 (.of_forall fun _ => trivial) (.of_forall fun _ => rfl)

/-- Must fail: `max(0, x) - 1`, constant for `x < 0` only. -/
theorem not_nonconstant_max : ¬ Says nonconstantMeaning [total fun x => max 0 x - 1] := fun h =>
  h (-1) (.of_forall fun _ => trivial) max_eventually

/-- The condition on `u(x)` in a rule. -/
def onU : Cond := .pred nonconstantSymbol "x" (.args [.fn "u" (.args [.var "x"])]) (.args [])

/-- Must fail: over ℂ, `u = -1`, on the branch cut of `ln(u)` everywhere. -/
theorem not_condition_const {E : Ext ℂ} (hE : E.Admits HeadSem.complex [nonconstant])
    (hu : ∀ v, E.fn "u" [v] = -1) (hd : ∀ v, E.fnDefined "u" [v]) (env : String → ℂ) :
    ¬ CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env onU := fun h => by
  have h2 := (readsNonconstant_complex List.mem_cons_self hE _).1 h.2.2 0
    (.of_forall fun v => by simpa [Defined, DefinedArgs, eval, evalArgs, Interp.withExt] using hd v)
  exact h2 (.of_forall fun v => (by simp [eval, evalArgs, Interp.withExt, hu]))

/-- Must fail: over ℝ, `u = max(0, x) - 1` for `ln(u)`, constant for `x < 0` only. -/
theorem not_condition_max {E : Ext ℝ} (hE : E.Admits HeadSem.real [nonconstant])
    (hu : ∀ v, E.fn "u" [v] = max 0 v - 1) (hd : ∀ v, E.fnDefined "u" [v]) (env : String → ℝ) :
    ¬ CondF (Interp.real.withExt E) (PowerExt.realWith E) env onU := fun h => by
  have h2 := (readsNonconstant_real List.mem_cons_self hE _).1 h.2.2 (-1)
    (.of_forall fun v => by simpa [Defined, DefinedArgs, eval, evalArgs, Interp.withExt] using hd v)
  exact h2 (max_eventually.mono fun v hv => by simpa [eval, evalArgs, Interp.withExt, hu] using hv)

end OSRTest.Nonconstant
