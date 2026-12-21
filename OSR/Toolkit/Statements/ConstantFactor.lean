module

public import OSR.Expr
public import OSR.SymDeriv
public import OSR.Toolkit.Statements.LinearParts

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def outer (op : Op1) (k : String) (u : Expr) : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 op u))) (.var k)

def linear : Expr := .pow (linearParts_affine "e" "f") (.var "m")

def onePower : Expr := .pow (linearParts_affine "d" "e") (.var "m")

def twoPowers : Expr := .app2 .mul onePower (.pow (linearParts_affine "f" "g") (.var "n"))

def constantFactor_scalar : Expr := .pow (.var "a") (.var "p")

def expTerm (u : Expr) : Expr := .app1 .exp (.app2 .mul (.var "n")
  (.app1 .arctanh (.app2 .mul (.var "c") u)))

end

end OSR.Toolkit.Statements
