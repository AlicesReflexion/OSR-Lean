module

public import OSR.Expr
public import OSR.SymDeriv

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def monomial : Expr := .pow (.var "x") (.var "n")

def factor (a b : String) (k : Expr) : Expr :=
  .pow (.app2 .add (.var a) (.app2 .mul (.var b) monomial)) k

def triple (k : Expr) : Expr := .app2 .mul
  (.app2 .mul (factor "a" "b" (.var "p")) (factor "c" "d" k)) (factor "e" "f" (.var "r"))

def binomialSplit_rest : Expr := triple (.app2 .add (.var "q") (.int (-1)))

end

end OSR.Toolkit.Statements
