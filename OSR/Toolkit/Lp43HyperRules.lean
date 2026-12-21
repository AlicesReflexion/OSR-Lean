module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus

abbrev lp43HyperRules_tan := Expr.app1 .tan

abbrev lp43HyperRules_cot := Expr.app1 .cot

abbrev lp43HyperRules_sec := Expr.app1 .sec

abbrev lp43HyperRules_sech := Expr.app1 .sech

def lp43HyperRules_positiveIntegerFinding := "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x."

end

end OSR.Toolkit
