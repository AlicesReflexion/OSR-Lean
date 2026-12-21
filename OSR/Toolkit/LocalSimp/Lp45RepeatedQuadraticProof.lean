module

public import OSR.Calculus
public import OSR.Handoff.Lp45RepeatedQuadraticKernel
public import OSR.Interp
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem lp45RepeatedQuadraticProof_readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem lp45RepeatedQuadraticProof_readNeg : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
