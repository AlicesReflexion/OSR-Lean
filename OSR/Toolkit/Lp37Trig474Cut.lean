module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Toolkit.LocalSimp.Lp37Trig474Cut
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp37Trig474Cut_two _root_.OSR.Toolkit.negOne
open OSR OSR.Calculus Filter Topology

noncomputable def witness : ℝ := Real.pi / 4 + Real.pi

theorem sinTwo : Real.sin (2 * witness) = 1 := by
  rw [show 2*witness = Real.pi / 2 + 2 * Real.pi by unfold witness; ring,
    Real.sin_add_two_pi, Real.sin_pi_div_two]

end

end OSR.Toolkit
