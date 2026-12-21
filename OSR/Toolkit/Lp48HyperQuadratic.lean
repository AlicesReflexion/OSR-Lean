module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Toolkit.LocalSimp.Lp48HyperQuadratic
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp48HyperQuadratic_iN _root_.OSR.Toolkit.lp48HyperQuadratic_i2
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp48HyperQuadratic_downpow (x:ℝ) (q:ℤ) (hq:0<q) : x^q=x^(q-1)*x := by
  by_cases z:x=0
  · simp [z,zero_zpow _ hq.ne']
  · rw [← zpow_add_one₀ z];congr 1;ring

end

end OSR.Toolkit
