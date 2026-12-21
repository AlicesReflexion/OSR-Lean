module

public import OSR.Expr
public import OSR.SymDeriv

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def logTerm (u : Expr) : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b")
  (.app1 .ln (.app2 .mul (.var "c") (.pow u (.var "n")))))

def logPower (u : Expr) : Expr := .pow (logTerm u) (.var "p")

end

end OSR.Toolkit.Statements
