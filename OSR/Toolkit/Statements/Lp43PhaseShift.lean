module

public import OSR.Calculus
public import OSR.Expr

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus Filter Topology

abbrev _root_.OSR.Handoff.Lp43PhaseShift.Helpers.v := Expr.var

abbrev _root_.OSR.Handoff.Lp43PhaseShift.Helpers.z := Expr.int

abbrev _root_.OSR.Handoff.Lp43PhaseShift.Helpers.mul := Expr.app2 .mul

end

end OSR.Toolkit.Statements
