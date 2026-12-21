module

public import OSR.Calculus
public import OSR.Expr

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus Filter Topology

abbrev Helpers.integrationAtanh_x : Expr := .var "x"

abbrev Helpers.integrationAtanh_v (s : String) : Expr := .var s

abbrev Helpers.integrationAtanh_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integrationAtanh_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integrationAtanh_pow (a b : Expr) : Expr := .pow a b

abbrev Helpers.integrationAtanh_inv (a : Expr) : Expr := Helpers.integrationAtanh_pow a (.int (-1))

abbrev Helpers.integrationAtanh_sq (a : Expr) : Expr := Helpers.integrationAtanh_pow a (.int 2)

abbrev Helpers.integrationAtanh_sqrt (a : Expr) : Expr := .app2 .root a (.int 2)

abbrev Helpers.integrationAtanh_rad : Expr := Helpers.integrationAtanh_sqrt (Helpers.integrationAtanh_add (Helpers.integrationAtanh_v "a") (Helpers.integrationAtanh_mul (Helpers.integrationAtanh_v "b") (Helpers.integrationAtanh_sq Helpers.integrationAtanh_x)))

abbrev Helpers.integrationAtanh_arg : Expr := Helpers.integrationAtanh_mul (Helpers.integrationAtanh_mul (Helpers.integrationAtanh_v "c") Helpers.integrationAtanh_x) (Helpers.integrationAtanh_inv Helpers.integrationAtanh_rad)

abbrev Helpers.atanh : Expr := .app1 .arctanh Helpers.integrationAtanh_arg

end

end OSR.Toolkit.Statements
