module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus

abbrev determinantGuard := Cond.ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
  (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)

end

end OSR.Toolkit
