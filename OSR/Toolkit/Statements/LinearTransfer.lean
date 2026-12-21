module

public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Expr
public import OSR.SymDeriv
public import OSR.Toolkit.Statements.AffineTransfer
public import OSR.Toolkit.Statements.LinearParts

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def three (m n : Expr) : Expr := .app2 .mul
  (.app2 .mul (.pow (linearParts_affine "a" "b") m) (.pow (linearParts_affine "c" "d") n)) (.pow (linearParts_affine "e" "f") (.var "p"))

def lowerMiddle : List (String × Expr) :=
  [("I1", three (.var "m") (decrement "n")), ("I2", three (increment "m") (decrement "n"))]

end

end OSR.Toolkit.Statements
