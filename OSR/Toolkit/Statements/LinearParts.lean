module

public import OSR.Expr
public import OSR.SymDeriv

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def linearParts_affine (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))

def raised : Expr := .pow (linearParts_affine "a" "b") (.app2 .add (.var "m") (.int 1))

def linearParts_pair : Expr := .app2 .mul (.pow (linearParts_affine "c" "d") (.var "n")) (.pow (linearParts_affine "e" "f") (.var "p"))

def inverse : Expr := .pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))

def primitive : Expr := .app2 .mul (.app2 .mul raised linearParts_pair) inverse

def slope (a b k : String) : Expr := .app2 .mul (.app2 .mul (.var k)
  (.pow (linearParts_affine a b) (.app2 .add (.var k) (.int (-1))))) (.var b)

def linearParts_residual : Expr := .app2 .mul raised (.app2 .add
  (.app2 .mul (slope "c" "d" "n") (.pow (linearParts_affine "e" "f") (.var "p")))
  (.app2 .mul (.pow (linearParts_affine "c" "d") (.var "n")) (slope "e" "f" "p")))

def linearParts_coeff : Expr := .app2 .mul (.int (-1)) inverse

end

end OSR.Toolkit.Statements
