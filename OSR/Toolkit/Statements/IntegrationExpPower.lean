module

public import OSR.Calculus
public import OSR.Expr

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus Filter Topology

abbrev Helpers.integrationExpPower_v (s : String) : Expr := .var s

abbrev Helpers.integrationExpPower_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integrationExpPower_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integrationExpPower_pow (a b : Expr) : Expr := .pow a b

abbrev Helpers.integrationExpPower_inv (a : Expr) : Expr := Helpers.integrationExpPower_pow a (.int (-1))

abbrev Helpers.body : Expr := Helpers.integrationExpPower_pow (Helpers.integrationExpPower_pow (Helpers.integrationExpPower_v "F") (Helpers.integrationExpPower_mul (Helpers.integrationExpPower_v "c")
  (Helpers.integrationExpPower_add (Helpers.integrationExpPower_v "a") (Helpers.integrationExpPower_mul (Helpers.integrationExpPower_v "b") (Helpers.integrationExpPower_v "x"))))) (Helpers.integrationExpPower_v "n")

end

end OSR.Toolkit.Statements
