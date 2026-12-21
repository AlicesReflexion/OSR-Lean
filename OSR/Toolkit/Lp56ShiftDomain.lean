module

public import OSR.Calculus
public import OSR.Toolkit.LocalSimp.Lp56ShiftDomain
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp56ShiftDomain_two _root_.OSR.Toolkit.lp56ShiftDomain_one _root_.OSR.Toolkit.lp56ShiftDomain_mone
open OSR OSR.Calculus Filter Topology

def setting (slope : ℝ) (s : String) : ℝ :=
  if s="n" then 2 else if s="c" ∨ s="p" ∨ s="u" then 1 else if s="d" then slope else 0

end

end OSR.Toolkit
