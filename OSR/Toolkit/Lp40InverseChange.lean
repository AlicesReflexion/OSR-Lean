module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

abbrev inverseVar := Expr.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))

abbrev negativeHole := Expr.app2 .mul (.int (-1)) (.var "I1")

end

end OSR.Toolkit
