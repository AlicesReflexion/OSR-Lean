module

public import OSR.Expr
public import OSR.SymDeriv
public import OSR.Toolkit.Statements.LinearParts

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def ratio (b d : String) : Expr := .app2 .mul (.var d) (.pow (.var b) (.int (-1)))

def offset (a b c d : String) : Expr := .app2 .sub (.var c) (.app2 .mul (.var a) (ratio b d))

def combine (a b c d : String) : Expr := .app2 .add
  (.app2 .mul (offset a b c d) (.var "I1")) (.app2 .mul (ratio b d) (.var "I2"))

def increment (k : String) : Expr := .app2 .add (.var k) (.int 1)

def decrement (k : String) : Expr := .app2 .add (.var k) (.int (-1))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def pairOfPowers (k : Expr) : Expr :=
  .app2 .mul (.pow (linearParts_affine "c" "d") k) (.pow (linearParts_affine "e" "f") (.var "p"))

end

end OSR.Toolkit.Statements
