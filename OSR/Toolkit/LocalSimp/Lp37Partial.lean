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

theorem lp37Partial_intAtN1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem lp37Partial_intAtP2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
