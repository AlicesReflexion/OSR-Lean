module

public import OSR.Calculus
public import OSR.Expr

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus

abbrev lp52HyperRules_add := Expr.app2 .add

abbrev lp52HyperRules_mul := Expr.app2 .mul

abbrev lp52HyperRules_pow := Expr.pow

abbrev lp52HyperRules_root := Expr.app2 .root

def lp52HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

end

end OSR.Toolkit.Statements
