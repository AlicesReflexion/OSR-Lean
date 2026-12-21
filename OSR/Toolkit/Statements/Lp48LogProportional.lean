module

public import OSR.Calculus
public import OSR.Expr

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus

abbrev lp48LogProportional_v := Expr.var

abbrev lp48LogProportional_mul := Expr.app2 .mul

abbrev lp48LogProportional_add := Expr.app2 .add

abbrev lp48LogProportional_pow := Expr.pow

abbrev leftForm := lp48LogProportional_add (lp48LogProportional_v "a") (lp48LogProportional_mul (lp48LogProportional_v "b") (lp48LogProportional_v "x"))

abbrev rightForm := lp48LogProportional_add (lp48LogProportional_v "c") (lp48LogProportional_mul (lp48LogProportional_v "d") (lp48LogProportional_v "x"))

abbrev inputBase := lp48LogProportional_mul (lp48LogProportional_mul (lp48LogProportional_v "f") (lp48LogProportional_pow leftForm (lp48LogProportional_v "p"))) (lp48LogProportional_pow rightForm (lp48LogProportional_v "q"))

abbrev outputBase := lp48LogProportional_mul (lp48LogProportional_mul (lp48LogProportional_mul (lp48LogProportional_pow (lp48LogProportional_v "b") (lp48LogProportional_v "p")) (lp48LogProportional_v "f")) (lp48LogProportional_pow (lp48LogProportional_pow (lp48LogProportional_v "d") (lp48LogProportional_v "p")) (.int (-1))))
    (lp48LogProportional_pow rightForm (lp48LogProportional_add (lp48LogProportional_v "p") (lp48LogProportional_v "q")))

abbrev wrapped (B : Expr) := lp48LogProportional_mul (lp48LogProportional_v "u") (lp48LogProportional_pow (.app1 .ln (lp48LogProportional_mul (lp48LogProportional_v "e") (lp48LogProportional_pow B (lp48LogProportional_v "r")))) (lp48LogProportional_v "s"))

end

end OSR.Toolkit.Statements
