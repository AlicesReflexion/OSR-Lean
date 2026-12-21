module

public import OSR.Calculus
public import OSR.Handoff.CalculusLogCut
public import OSR.Toolkit.LocalSimp.Lp46LogBranch
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.int_zero _root_.OSR.Toolkit.lp46LogBranch_int_neg
open OSR OSR.Calculus Filter Topology

def lp46LogBranch_sample {K : Type} [Field K] (s : String) : K :=
  if s="m" then -1 else if s="p" then 0 else 1

end

end OSR.Toolkit
