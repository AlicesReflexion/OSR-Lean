module

public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Expr
public import OSR.SymDeriv
public import OSR.Toolkit.Statements.LinearParts

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def numerator (k : Expr) : Expr := .app2 .mul
  (.app2 .mul (linearParts_affine "a" "b") (.pow (linearParts_affine "c" "d") k)) (.pow (linearParts_affine "e" "f") (.var "p"))

end

end OSR.Toolkit.Statements
