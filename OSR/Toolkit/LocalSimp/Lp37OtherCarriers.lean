module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Handoff.CalculusLogCut
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem lp37OtherCarriers_readTwo : intValue? (2:ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)

theorem lp37OtherCarriers_readNegOne : intValue? (-1:ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
