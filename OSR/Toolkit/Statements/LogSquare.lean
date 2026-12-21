module

public import OSR.Expr
public import OSR.SymDeriv

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def halfLog (u : Expr) : Expr :=
  .app2 .mul (.app1 .ln (.app2 .mul u u)) (.pow (.int 2) (.int (-1)))

end

end OSR.Toolkit.Statements
