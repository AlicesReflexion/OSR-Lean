module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import OSR.Handoff.CalculusLogCut
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem lp37AlgebraCosh_m1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)

theorem lp37AlgebraCosh_z2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)

end

end OSR.Toolkit
