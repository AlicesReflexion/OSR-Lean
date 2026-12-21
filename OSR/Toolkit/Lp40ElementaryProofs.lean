module

public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.RecLin
public import OSR.Toolkit.LocalSimp.Lp40ElementaryProofs
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp40ElementaryProofs_iZeroreal _root_.OSR.Toolkit.lp40ElementaryProofs_iZerocomplex _root_.OSR.Toolkit.lp40ElementaryProofs_iTworeal _root_.OSR.Toolkit.lp40ElementaryProofs_iTwocomplex _root_.OSR.Toolkit.lp40ElementaryProofs_iOnereal _root_.OSR.Toolkit.lp40ElementaryProofs_iOnecomplex _root_.OSR.Toolkit.lp40ElementaryProofs_iNegreal _root_.OSR.Toolkit.lp40ElementaryProofs_iNegcomplex
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def lp40ElementaryProofs_leftFactor : Expr → Expr
  | .app2 .mul a _ => a
  | _ => .int 0

end

end OSR.Toolkit
