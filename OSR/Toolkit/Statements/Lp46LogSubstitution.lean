module

public import OSR.Calculus
public import OSR.Expr

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus

abbrev lp46LogSubstitution_v := Expr.var

abbrev lp46LogSubstitution_add := Expr.app2 .add

abbrev lp46LogSubstitution_mul := Expr.app2 .mul

abbrev lp46LogSubstitution_pow := Expr.pow

abbrev lp46LogSubstitution_affine (y : Expr) := lp46LogSubstitution_add (lp46LogSubstitution_v "a") (lp46LogSubstitution_mul (lp46LogSubstitution_v "b") y)

abbrev shift := lp46LogSubstitution_add (lp46LogSubstitution_v "m") (.int 1)

abbrev coordinate := Expr.app1 .ln (lp46LogSubstitution_mul (lp46LogSubstitution_v "c") (lp46LogSubstitution_v "x"))

end

end OSR.Toolkit.Statements
