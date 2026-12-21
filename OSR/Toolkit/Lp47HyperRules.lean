module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus

abbrev lp47HyperRules_root := Expr.app2 .root

abbrev lp47HyperRules_exp := Expr.app1 .exp

abbrev lp47HyperRules_tan := Expr.app1 .tan

abbrev lp47HyperRules_cot := Expr.app1 .cot

abbrev lp47HyperRules_sec := Expr.app1 .sec

abbrev sinh := Expr.app1 .sinh

abbrev cosh := Expr.app1 .cosh

abbrev asinh := Expr.app1 .arcsinh

abbrev acosh := Expr.app1 .arccosh

abbrev sin := Expr.app1 .sin

abbrev cos := Expr.app1 .cos

abbrev asin := Expr.app1 .arcsin

abbrev acos := Expr.app1 .arccos

abbrev lp47HyperRules_sech := Expr.app1 .sech

abbrev lp47HyperRules_tanh := Expr.app1 .tanh

abbrev lp47HyperRules_coth := Expr.app1 .coth

def lp47HyperRules_positiveIntegerFinding := "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x."

end

end OSR.Toolkit
