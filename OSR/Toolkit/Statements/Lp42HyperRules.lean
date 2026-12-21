module

public import OSR.Calculus
public import OSR.Expr

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus

abbrev lp42HyperRules_add := Expr.app2 .add

abbrev lp42HyperRules_mul := Expr.app2 .mul

abbrev lp42HyperRules_pow := Expr.pow

abbrev lp42HyperRules_atan := Expr.app1 .arctan

abbrev lp42HyperRules_atanh := Expr.app1 .arctanh

abbrev lp42HyperRules_root := Expr.app2 .root

abbrev lp42HyperRules_ln := Expr.app1 .ln

def lp42HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

end

end OSR.Toolkit.Statements
