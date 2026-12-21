module

public import OSR.Expr
public import OSR.SymDeriv
public import OSR.Toolkit.Statements.AffineTransfer
public import OSR.Toolkit.Statements.BinomialSplit

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def binomialTransfer_pair (k : Expr) := Expr.app2 .mul (factor "a" "b" k) (factor "c" "d" (.var "q"))

def body : Expr := .app2 .mul (binomialTransfer_pair (.var "p"))
  (.app2 .add (.var "e") (.app2 .mul (.var "f") monomial))

def parts : List (String × Expr) := [("I1", binomialTransfer_pair (.var "p")), ("I2", binomialTransfer_pair (increment "p"))]

end

end OSR.Toolkit.Statements
