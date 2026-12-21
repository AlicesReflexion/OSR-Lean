module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus

abbrev lp50HyperRules_tan := Expr.app1 .tan

abbrev lp50HyperRules_cot := Expr.app1 .cot

abbrev lp50HyperRules_tanh := Expr.app1 .tanh

abbrev lp50HyperRules_coth := Expr.app1 .coth

end

end OSR.Toolkit
