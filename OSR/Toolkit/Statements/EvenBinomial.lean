module

public import OSR.Expr
public import OSR.SymDeriv

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def evenPower : Expr := .pow (.app2 .add (.var "a")
  (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")

def evenBinomial_weight (k : Expr) : Expr := .app2 .mul (.pow (.var "x") k) evenPower

def evenBinomial_coeff (v : String) : Expr := .app2 .mul (.var v) (.pow (.var "e") (.var "m"))

end

end OSR.Toolkit.Statements
