module

public import OSR.Expr
public import OSR.IntegrationFindings

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus Filter Topology

abbrev a : Expr := .var "a"

abbrev x : Expr := .var "x"

abbrev n : Expr := .var "n"

abbrev lp39HyperRules_add := Expr.app2 .add

abbrev lp39HyperRules_mul := Expr.app2 .mul

abbrev one : Expr := .int 1

abbrev mone : Expr := .int (-1)

abbrev two : Expr := .int 2

abbrev inv (v : Expr) := Expr.pow v mone

abbrev y := lp39HyperRules_mul a x

abbrev oddHalf := lp39HyperRules_mul (lp39HyperRules_add n (lp39HyperRules_mul mone one)) (inv two)

abbrev plusHalf := lp39HyperRules_mul (lp39HyperRules_add n one) (inv two)

abbrev src := Expr.app1 .exp (lp39HyperRules_mul n (.app1 .arctanh y))

abbrev num := Expr.pow (lp39HyperRules_add one y) plusHalf

abbrev lp39HyperRules_den := lp39HyperRules_mul (.pow (lp39HyperRules_add one (lp39HyperRules_mul (lp39HyperRules_mul mone a) x)) oddHalf)
  (.app2 .root (lp39HyperRules_add one (lp39HyperRules_mul (lp39HyperRules_mul mone (.pow a two)) (.pow x two))) two)

def path := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m"

def lp39HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

end

end OSR.Toolkit.Statements
