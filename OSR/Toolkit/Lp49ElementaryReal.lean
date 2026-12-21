module

public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp49ElementaryReal
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp49ElementaryReal_intZ _root_.OSR.Toolkit.lp49ElementaryReal_intTh _root_.OSR.Toolkit.lp49ElementaryReal_intT _root_.OSR.Toolkit.lp49ElementaryReal_intS _root_.OSR.Toolkit.lp49ElementaryReal_intO _root_.OSR.Toolkit.lp49ElementaryReal_intM6 _root_.OSR.Toolkit.lp49ElementaryReal_intM4 _root_.OSR.Toolkit.lp49ElementaryReal_intM3 _root_.OSR.Toolkit.lp49ElementaryReal_intM2 _root_.OSR.Toolkit.lp49ElementaryReal_intM1 _root_.OSR.Toolkit.lp49ElementaryReal_intF _root_.OSR.Toolkit.lp49ElementaryReal_cintZ _root_.OSR.Toolkit.lp49ElementaryReal_cintTh _root_.OSR.Toolkit.lp49ElementaryReal_cintT _root_.OSR.Toolkit.lp49ElementaryReal_cintS _root_.OSR.Toolkit.lp49ElementaryReal_cintO _root_.OSR.Toolkit.lp49ElementaryReal_cintM6 _root_.OSR.Toolkit.lp49ElementaryReal_cintM4 _root_.OSR.Toolkit.lp49ElementaryReal_cintM3 _root_.OSR.Toolkit.lp49ElementaryReal_cintM2 _root_.OSR.Toolkit.lp49ElementaryReal_cintM1 _root_.OSR.Toolkit.lp49ElementaryReal_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

/-- The written coefficients share this denominator. -/
def crossSum : Cond := .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)

end

end OSR.Toolkit
