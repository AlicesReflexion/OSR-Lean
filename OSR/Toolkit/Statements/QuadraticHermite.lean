module

public import OSR.Expr
public import OSR.SymDeriv
public import OSR.Toolkit.Statements.AffineTransfer
public import OSR.Toolkit.Statements.LinearParts

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def disc : Expr := .app2 .sub (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c"))
  (.app2 .mul (.var "b") (.var "b"))

def sTerm : Expr := .app2 .sub (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e"))
  (.app2 .mul (.var "b") (.var "d"))

def tTerm : Expr := .app2 .sub (.app2 .mul (.var "b") (.var "e"))
  (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))

def reciprocal : Expr := .pow (.app2 .mul (increment "p") disc) (.int (-1))

def raisedQ : Expr := .pow (.app2 .add (linearParts_affine "a" "b")
  (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (increment "p")

def leading : Expr := .app2 .mul (.app2 .mul
  (.app2 .add sTerm (.app2 .mul tTerm (.var "x"))) raisedQ) reciprocal

def quadraticHermite_coeff : Expr := .app2 .mul (.app2 .mul
  (.app2 .sub (.int (-3)) (.app2 .mul (.int 2) (.var "p"))) tTerm) reciprocal

end

end OSR.Toolkit.Statements
