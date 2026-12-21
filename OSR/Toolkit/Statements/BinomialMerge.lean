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

def multiplier : Expr := .pow (ratio "b" "d") (.var "q")

def merged : Expr := .app2 .mul (factor "a" "b" (.app2 .add (.var "p") (.var "q")))
  (factor "e" "f" (.var "r"))

def remaining : Expr := .app2 .mul (factor "c" "d" (.var "q")) (factor "e" "f" (.var "r"))

def binomialMerge_scalar : Expr := .pow (.var "a") (.var "p")

end

end OSR.Toolkit.Statements
