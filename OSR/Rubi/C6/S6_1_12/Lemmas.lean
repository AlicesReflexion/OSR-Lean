module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_1_12

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

def sample (p : ℝ) (s : String) : ℝ :=
  if s = "b" then 0 else if s = "m" then 3 else if s = "p" then p else 1

/-- Choose a linear function through each residual's required slope at 1. -/
theorem badOutput (r : CRule) (shape : r.shape = .antiderivRec) (env : String → ℝ)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds Interp.real env)
    (source : ∀ᶠ w in 𝓝 (1 : ℝ), Defined Interp.real (Function.update env r.x w) r.body)
    (bad : ∀ Φ, ¬ Defined Interp.real (recEnv env (r.integrals.map Prod.fst) Φ r.x 1) r.result) :
    ¬ r.Holds .real := by
  simp only [CRule.Holds, shape]
  let slope (h : String) :=
    ((r.integrals.lookup h).map (eval Interp.real (Function.update env r.x 1))).getD 0
  let Φ (h : String) (w : ℝ) := w * slope h
  apply not_antiderivRecHolds_result env 1 guards source Φ _ (bad Φ)
  intro i hi
  have eqSlope : slope i.1 = eval Interp.real (Function.update env r.x 1) i.2 := by
    simp [slope, lookup i hi]
  rw [← eqSlope]
  simpa only [one_mul] using (hasDerivAt_id' (1:ℝ)).mul_const (slope i.1)

end

end OSR.Rubi.S6_1_12
