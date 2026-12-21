module

public import OSR.Calculus
public import OSR.Handoff.CalculusLogCut
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem lp46LogBranch_int_neg {K : Type} [Field K] [CharZero K] :
    intValue? (-1:K)=some (-1) := (intValue?_eq _ _).2 (by simp)

theorem int_zero {K : Type} [Field K] [CharZero K] :
    intValue? (0:K)=some 0 := (intValue?_eq _ _).2 (by simp)

end

end OSR.Toolkit
