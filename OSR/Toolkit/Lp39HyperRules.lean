module

public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

abbrev c : Expr := .var "c"

abbrev m : Expr := .var "m"

/-- Required catalogue finding for the independent binder introduced by evaluating IntegerQ. -/
def oddExponentFinding := "independence: Rubi tests IntegerQ[(n-1)/2] after evaluation. Success supplies a literal integer k, so the matched exponent n=2k+1 is independent of x."

end

end OSR.Toolkit
