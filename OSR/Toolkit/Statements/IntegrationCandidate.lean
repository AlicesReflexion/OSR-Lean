module

public import OSR.Calculus
public import OSR.Expr

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus Filter Topology

abbrev Helpers.integrationCandidate_x : Expr := .var "x"

abbrev Helpers.integrationCandidate_v (s : String) : Expr := .var s

abbrev Helpers.integrationCandidate_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integrationCandidate_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integrationCandidate_pow (a b : Expr) : Expr := .pow a b

abbrev Helpers.integrationCandidate_inv (a : Expr) : Expr := Helpers.integrationCandidate_pow a (.int (-1))

abbrev Helpers.integrationCandidate_sq (a : Expr) : Expr := Helpers.integrationCandidate_pow a (.int 2)

abbrev Helpers.integrationCandidate_sqrt (a : Expr) : Expr := .app2 .root a (.int 2)

abbrev Helpers.integrationCandidate_rad : Expr := Helpers.integrationCandidate_sqrt (Helpers.integrationCandidate_add (Helpers.integrationCandidate_v "a") (Helpers.integrationCandidate_mul (Helpers.integrationCandidate_v "b") (Helpers.integrationCandidate_sq Helpers.integrationCandidate_x)))

abbrev Helpers.integrationCandidate_arg : Expr := Helpers.integrationCandidate_mul (Helpers.integrationCandidate_mul (Helpers.integrationCandidate_v "c") Helpers.integrationCandidate_x) (Helpers.integrationCandidate_inv Helpers.integrationCandidate_rad)

abbrev Helpers.atan : Expr := .app1 .arctan Helpers.integrationCandidate_arg

end

end OSR.Toolkit.Statements
