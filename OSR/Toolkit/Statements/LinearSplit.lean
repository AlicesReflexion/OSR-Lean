module

public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Expr
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Statements.LinearParts

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def linearSplit_rest : Expr := .app2 .mul (.app2 .mul (.pow (linearParts_affine "a" "b") (.var "m"))
  (.pow (linearParts_affine "c" "d") (.app2 .add (.var "n") (.int (-1))))) (.pow (linearParts_affine "e" "f") (.var "p"))

def result : Expr := .app2 .add (.app2 .mul (.var "c") (.var "I1")) (.app2 .mul (.var "d") (.var "I2"))

def residuals : List (String × Expr) := [("I1", linearSplit_rest), ("I2", .app2 .mul (.var "x") linearSplit_rest)]

/-- The twelve disjunctions shared by both pairs, in source order. -/
def alternatives : List Cond :=
  ["m", "n", "p"].flatMap fun k =>
    [Expr.var "m", .app2 .add (.var "n") (.var "p")].flatMap fun u =>
      [Expr.var "p", .app2 .add (.var "m") (.var "n")].map fun v =>
        .or (.or (.int (.app2 .mul (.int 2) (.var k))) (.int u)) (.int v)

end

end OSR.Toolkit.Statements
