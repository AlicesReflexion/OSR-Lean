module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 500000

theorem lp37TrigRepairs_readTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem lp37TrigRepairs_readNegOne : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
