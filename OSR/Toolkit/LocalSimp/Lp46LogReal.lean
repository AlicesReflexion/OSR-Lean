module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OSR.Calculus
public import OSR.Handoff.Lp46LogChain
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem lp46LogReal_int_neg : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)

end

end OSR.Toolkit
