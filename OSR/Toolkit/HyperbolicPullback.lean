module

public import OSR.Expr
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def coordinate : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))

def answer : Expr := .app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")

theorem hyperbolicPullback_readInv : Interp.complex.toInt? (-1 : ℂ) = some (-1) :=
  (Interp.complex.toInt?_eq _ _).mpr (by simp)

end

end OSR.Toolkit
