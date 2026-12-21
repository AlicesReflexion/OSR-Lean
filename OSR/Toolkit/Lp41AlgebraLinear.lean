module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

abbrev _root_.OSR.Handoff.Lp41AlgebraLinear.Helpers.denominator := Expr.app2 .mul (Expr.app2 .mul (.var "b") (.var "c")) (.var "n")

end

end OSR.Toolkit
