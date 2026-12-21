module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Expr
public import OSR.Handoff.Lp47AlgebraWeighted

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

abbrev lp49LogSwap_v := Expr.var

abbrev expo (s : String) := Expr.app2 .mul (lp49LogSwap_v "a") (.app1 .ln (lp49LogSwap_v s))

abbrev power (s t : String) := Expr.pow (lp49LogSwap_v s) (expo t)

end

end OSR.Toolkit.Statements
