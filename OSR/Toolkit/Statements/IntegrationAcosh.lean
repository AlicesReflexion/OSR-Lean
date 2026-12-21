module

public import OSR.Calculus
public import OSR.Expr

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open Filter Topology
open OSR OSR.Calculus

abbrev Helpers.integrationAcosh_x : Expr := .var "x"

abbrev Helpers.integrationAcosh_v (s : String) : Expr := .var s

abbrev Helpers.integrationAcosh_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integrationAcosh_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integrationAcosh_inv (a : Expr) : Expr := .pow a (.int (-1))

abbrev Helpers.integrationAcosh_sqrt (a : Expr) : Expr := .app2 .root a (.int 2)

end

end OSR.Toolkit.Statements
