module

public import OSR.Calculus
public import OSR.Expr

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus

abbrev lp47NestedExponential_v := Expr.var

abbrev lp47NestedExponential_mul := Expr.app2 .mul

abbrev u := Expr.app2 .add (lp47NestedExponential_v "a") (lp47NestedExponential_mul (lp47NestedExponential_v "b") (lp47NestedExponential_v "x"))

abbrev w := Expr.pow (lp47NestedExponential_mul (lp47NestedExponential_v "c") (.pow u (lp47NestedExponential_v "n"))) (lp47NestedExponential_v "m")

abbrev exponent := lp47NestedExponential_mul (lp47NestedExponential_v "d") w

abbrev lp47NestedExponential_input := Expr.pow (lp47NestedExponential_v "F") exponent

abbrev lp47NestedExponential_den := lp47NestedExponential_mul (lp47NestedExponential_mul (lp47NestedExponential_mul (lp47NestedExponential_v "b") (lp47NestedExponential_v "d")) w) (.app1 .ln (lp47NestedExponential_v "F"))

end

end OSR.Toolkit.Statements
