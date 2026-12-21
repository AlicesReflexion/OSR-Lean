module

public import OSR.Expr
public import OSR.SymDeriv
public import OSR.Toolkit.Statements.AffineTransfer
public import OSR.Toolkit.Statements.BinomialSplit
public import OSR.Toolkit.Statements.LinearParts

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def scaled (k : Expr) : Expr := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))
  (factor "a" "b" k)

def binomialBody : Expr := .app2 .mul (scaled (.var "p"))
  (.app2 .add (.var "c") (.app2 .mul (.var "d") monomial))

def binomialInts : List (String × Expr) := [("I1", scaled (.var "p")), ("I2", scaled (increment "p"))]

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def quadratic : Expr := .pow (.app2 .add (linearParts_affine "a" "b")
  (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")

def mixedTransfer_weighted (k : Expr) : Expr := .app2 .mul (.pow (linearParts_affine "d" "e") k) quadratic

end

end OSR.Toolkit.Statements
