module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus

abbrev lp46HyperRules_ln := Expr.app1 .ln

abbrev lp46HyperRules_exp := Expr.app1 .exp

abbrev lp46HyperRules_tan := Expr.app1 .tan

abbrev lp46HyperRules_cot := Expr.app1 .cot

abbrev lp46HyperRules_sec := Expr.app1 .sec

abbrev lp46HyperRules_sech := Expr.app1 .sech

abbrev lp46HyperRules_tanh := Expr.app1 .tanh

abbrev lp46HyperRules_coth := Expr.app1 .coth

def lp46HyperRules_positiveIntegerFinding := "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x."

end

end OSR.Toolkit
