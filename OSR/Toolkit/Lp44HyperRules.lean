module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus

abbrev lp44HyperRules_root := Expr.app2 .root

abbrev lp44HyperRules_ln := Expr.app1 .ln

abbrev lp44HyperRules_exp := Expr.app1 .exp

abbrev lp44HyperRules_tan := Expr.app1 .tan

abbrev lp44HyperRules_cot := Expr.app1 .cot

abbrev lp44HyperRules_sec := Expr.app1 .sec

def lp44HyperRules_positiveIntegerFinding := "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x."

end

end OSR.Toolkit
