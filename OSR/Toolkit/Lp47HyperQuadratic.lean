module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Toolkit.LocalSimp.Lp47HyperQuadratic
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp47HyperQuadratic_iN _root_.OSR.Toolkit.i3 _root_.OSR.Toolkit.lp47HyperQuadratic_i2
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp47HyperQuadratic_downpow (x:ℝ) (q:ℤ) (hq:0<q) : x^q=x^(q-1)*x := by
  by_cases z:x=0
  · simp [z,zero_zpow _ hq.ne']
  · rw [← zpow_add_one₀ z];congr 1;ring

end

end OSR.Toolkit
