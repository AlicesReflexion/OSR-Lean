module

public import OSR.Expr
public import OSR.SymDeriv
public import OSR.Toolkit.Statements.LinearParts

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def productInv : Expr := .app2 .mul (.int 1)
  (.pow (.app2 .mul (linearParts_affine "a" "b") (linearParts_affine "c" "d")) (.int (-1)))

def det : Expr := .app2 .sub (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))

end

end OSR.Toolkit.Statements
