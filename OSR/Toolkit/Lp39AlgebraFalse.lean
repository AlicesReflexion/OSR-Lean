module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import OSR.Calculus
public import OSR.Handoff.CalculusLogCut
public import OSR.IntegrationFindings
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def lp39AlgebraFalse_env0 {K : Type} [Zero K] [One K] (s : String) : K := if s = "b" ∨ s = "m" ∨ s = "p" then 0 else 1

end

end OSR.Toolkit
