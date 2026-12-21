module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import OSR.Expr
public import OSR.Handoff.CalculusLogCut
public import OSR.IntegrationFindings
public import OSR.Toolkit.LocalSimp.SourceLogProjection
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.sourceLogProjection_readTwo _root_.OSR.Toolkit.sourceLogProjection_readNegOne
open OSR OSR.Calculus Filter Topology

abbrev _root_.OSR.Handoff.SourceLogProjection.Helpers.v (s : String) : Expr := .var s

abbrev _root_.OSR.Handoff.SourceLogProjection.Helpers.mul (a b : Expr) : Expr := .app2 .mul a b

abbrev _root_.OSR.Handoff.SourceLogProjection.Helpers.add (a b : Expr) : Expr := .app2 .add a b

end

end OSR.Toolkit
