module

public import OSR.Expr
public import OSR.SymDeriv
public import OSR.Toolkit.Statements.AffineTransfer
public import OSR.Toolkit.Statements.LogWeight

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def term (k : Expr) : Expr := .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))
  (.pow (logTerm (.var "x")) k)

def denom : Expr := .app2 .mul (.app2 .mul (.var "b") (.var "n")) (increment "p")

def lifted : Expr := term (increment "p")

def first : Expr := .app2 .mul (.app2 .mul (.var "x") lifted) (.pow denom (.int (-1)))

def logRaise_coeff : Expr := .app2 .mul (.app1 .neg (increment "m")) (.pow denom (.int (-1)))

end

end OSR.Toolkit.Statements
