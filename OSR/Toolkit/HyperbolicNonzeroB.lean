module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.Handoff.HyperbolicRepairSolve
public import OSR.IntegrationFindings
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- Preserve the published recurrence and add its nonzero parameter guard. -/
def withNonzeroB (r : CRule) : CRule :=
  { r with conditions := .ne (.var "b") (.int 0) :: r.conditions }

end

end OSR.Toolkit
