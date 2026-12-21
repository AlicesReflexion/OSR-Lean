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

def angle : Expr := linearParts_affine "e" "f"

def cosine : Expr := .pow (.app2 .mul (.var "g") (.app1 .cos angle)) (.var "p")

def wave (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.app1 .sin angle))

def wavePair (m n : Expr) : Expr := .app2 .mul (.pow (wave "a" "b") m) (.pow (wave "c" "d") n)

def sineTransfer_weighted (m n : Expr) : Expr := .app2 .mul (.app2 .mul cosine (.pow (wave "a" "b") m))
  (.pow (wave "c" "d") n)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def denominator : Expr := .app2 .mul (.app2 .mul (.var "b") (.var "f")) (increment "m")

end

end OSR.Toolkit.Statements
