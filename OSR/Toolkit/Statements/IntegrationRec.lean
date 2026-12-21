module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Rule

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus Filter Topology

abbrev Helpers.integrationRec_x : Expr := .var "x"

abbrev Helpers.integrationRec_v (n : String) : Expr := .var n

abbrev Helpers.integrationRec_ln (e : Expr) : Expr := .app1 .ln e

abbrev Helpers.sin (e : Expr) : Expr := .app1 .sin e

abbrev Helpers.cos (e : Expr) : Expr := .app1 .cos e

abbrev Helpers.integrationRec_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integrationRec_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integrationRec_inv (e : Expr) : Expr := .pow e (.int (-1))

abbrev Helpers.integrationRec_sq (e : Expr) : Expr := .pow e (.int 2)

abbrev Helpers.neg (e : Expr) : Expr := Helpers.integrationRec_mul (.int (-1)) e

def Helpers.integrationRec_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec_repo, locator := legacy, revision := some Helpers.integrationRec_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- `log(d x^n)`. -/
abbrev Helpers.integrationRec_logDxn : Expr := Helpers.integrationRec_ln (Helpers.integrationRec_mul (Helpers.integrationRec_v "d") (.pow Helpers.integrationRec_x (Helpers.integrationRec_v "n")))

/-- `a x log(b x)`. -/
abbrev Helpers.xLog : Expr := Helpers.integrationRec_mul (Helpers.integrationRec_mul (Helpers.integrationRec_v "a") Helpers.integrationRec_x) (Helpers.integrationRec_ln (Helpers.integrationRec_mul (Helpers.integrationRec_v "b") Helpers.integrationRec_x))

/-- `b c - a d`. -/
abbrev Helpers.detBC : Expr := Helpers.integrationRec_add (Helpers.integrationRec_mul (Helpers.integrationRec_v "b") (Helpers.integrationRec_v "c")) (Helpers.integrationRec_mul (Helpers.integrationRec_mul (.int (-1)) (Helpers.integrationRec_v "a")) (Helpers.integrationRec_v "d"))

/-- `a + b x^n`, `c + d x^n`. -/
abbrev Helpers.binA : Expr := Helpers.integrationRec_add (Helpers.integrationRec_v "a") (Helpers.integrationRec_mul (Helpers.integrationRec_v "b") (.pow Helpers.integrationRec_x (Helpers.integrationRec_v "n")))

abbrev Helpers.binB : Expr := Helpers.integrationRec_add (Helpers.integrationRec_v "c") (Helpers.integrationRec_mul (Helpers.integrationRec_v "d") (.pow Helpers.integrationRec_x (Helpers.integrationRec_v "n")))

/-- `a + c x^2`, `d + f x^2`. -/
abbrev Helpers.quadA : Expr := Helpers.integrationRec_add (Helpers.integrationRec_v "a") (Helpers.integrationRec_mul (Helpers.integrationRec_v "c") (Helpers.integrationRec_sq Helpers.integrationRec_x))

/-- `a + b x + c x^2`. -/
abbrev Helpers.trinom : Expr := Helpers.integrationRec_add (Helpers.integrationRec_add (Helpers.integrationRec_v "a") (Helpers.integrationRec_mul (Helpers.integrationRec_v "b") Helpers.integrationRec_x)) (Helpers.integrationRec_mul (Helpers.integrationRec_v "c") (Helpers.integrationRec_sq Helpers.integrationRec_x))

/-- `2 c d - b e`. -/
abbrev Helpers.detCD : Expr := Helpers.integrationRec_add (Helpers.integrationRec_mul (Helpers.integrationRec_mul (.int 2) (Helpers.integrationRec_v "c")) (Helpers.integrationRec_v "d")) (Helpers.integrationRec_mul (Helpers.integrationRec_mul (.int (-1)) (Helpers.integrationRec_v "b")) (Helpers.integrationRec_v "e"))

/-- `c d^2 + a e^2`. -/
abbrev Helpers.detQ : Expr := Helpers.integrationRec_add (Helpers.integrationRec_mul (Helpers.integrationRec_v "c") (Helpers.integrationRec_sq (Helpers.integrationRec_v "d"))) (Helpers.integrationRec_mul (Helpers.integrationRec_v "a") (Helpers.integrationRec_sq (Helpers.integrationRec_v "e")))

/-- `c d^2 - b d e + a e^2`. -/
abbrev Helpers.detT : Expr :=
  Helpers.integrationRec_add (Helpers.integrationRec_add (Helpers.integrationRec_mul (Helpers.integrationRec_v "c") (Helpers.integrationRec_sq (Helpers.integrationRec_v "d"))) (Helpers.integrationRec_mul (Helpers.integrationRec_mul (Helpers.integrationRec_mul (.int (-1)) (Helpers.integrationRec_v "b")) (Helpers.integrationRec_v "d")) (Helpers.integrationRec_v "e")))
    (Helpers.integrationRec_mul (Helpers.integrationRec_v "a") (Helpers.integrationRec_sq (Helpers.integrationRec_v "e")))

/-- `(e x)^m`. -/
abbrev Helpers.exm : Expr := .pow (Helpers.integrationRec_mul (Helpers.integrationRec_v "e") Helpers.integrationRec_x) (Helpers.integrationRec_v "m")

/-- `c + d x`. -/
abbrev Helpers.linCD : Expr := Helpers.integrationRec_add (Helpers.integrationRec_v "c") (Helpers.integrationRec_mul (Helpers.integrationRec_v "d") Helpers.integrationRec_x)

/-- `(c + d x)^n (e + f x)^p`. -/
abbrev Helpers.twoPow : Expr :=
  Helpers.integrationRec_mul (.pow Helpers.linCD (Helpers.integrationRec_v "n")) (.pow (Helpers.integrationRec_add (Helpers.integrationRec_v "e") (Helpers.integrationRec_mul (Helpers.integrationRec_v "f") Helpers.integrationRec_x)) (Helpers.integrationRec_v "p"))

/-- `b^2 - 4 a c`, `(b^2 - 4 a c)/(4 c)`, `(b + 2 c x)^2/(4 c)`. -/
abbrev Helpers.discr : Expr := Helpers.integrationRec_add (Helpers.integrationRec_sq (Helpers.integrationRec_v "b")) (Helpers.integrationRec_mul (Helpers.integrationRec_mul (Helpers.integrationRec_mul (.int (-1)) (.int 4)) (Helpers.integrationRec_v "a")) (Helpers.integrationRec_v "c"))

end

end OSR.Toolkit.Statements
