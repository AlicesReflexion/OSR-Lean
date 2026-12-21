module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import OSR.Handoff.CalculusLogCut
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.LocalSimp.Lp37AlgebraCosh
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp37AlgebraCosh_z2 _root_.OSR.Toolkit.lp37AlgebraCosh_m1
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

noncomputable def argument (w : ℂ) := Complex.cosh ((Real.pi:ℂ)*Complex.I + w^2)

end

end OSR.Toolkit
