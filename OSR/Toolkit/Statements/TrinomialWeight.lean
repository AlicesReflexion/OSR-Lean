module

public import OSR.Expr
public import OSR.SymDeriv

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def xn (k : String) : Expr := .pow (.var "x") (.var k)

def trinomial : Expr := .pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (xn "n")))
  (.app2 .mul (.var "c") (xn "n2"))) (.var "p")

def trinomialWeight_weight (k : Expr) : Expr := .app2 .mul (.pow (.var "x") k) trinomial

def trinomialWeight_coeff (k : String) : Expr := .app2 .mul (.var k) (.pow (.var "f") (.var "m"))

def total : Expr := .app2 .add (.var "m") (.var "n")

end

end OSR.Toolkit.Statements
