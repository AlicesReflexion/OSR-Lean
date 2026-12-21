module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Expr
public import OSR.Handoff.Lp47AlgebraWeighted

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted

abbrev lp49ExpSplit_v := Expr.var

abbrev lp49ExpSplit_mul := Expr.app2 .mul

abbrev lp49ExpSplit_add := Expr.app2 .add

abbrev lp49ExpSplit_ln := Expr.app1 .ln

abbrev lp49ExpSplit_pow := Expr.pow

abbrev e0 := lp49ExpSplit_mul (lp49ExpSplit_v "a") (lp49ExpSplit_add (lp49ExpSplit_v "v") (lp49ExpSplit_mul (lp49ExpSplit_v "b") (lp49ExpSplit_ln (lp49ExpSplit_v "z"))))

abbrev e1 := lp49ExpSplit_mul (lp49ExpSplit_v "a") (lp49ExpSplit_v "v")

abbrev e2 := lp49ExpSplit_mul (lp49ExpSplit_mul (lp49ExpSplit_v "a") (lp49ExpSplit_v "b")) (lp49ExpSplit_ln (lp49ExpSplit_v "F"))

abbrev lp49ExpSplit_input := lp49ExpSplit_mul (lp49ExpSplit_v "u") (lp49ExpSplit_pow (lp49ExpSplit_v "F") e0)

abbrev lp49ExpSplit_residual := lp49ExpSplit_mul (lp49ExpSplit_mul (lp49ExpSplit_v "u") (lp49ExpSplit_pow (lp49ExpSplit_v "F") e1)) (lp49ExpSplit_pow (lp49ExpSplit_v "z") e2)

end

end OSR.Toolkit.Statements
