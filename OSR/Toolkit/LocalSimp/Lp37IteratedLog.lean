module

public import OSR.Calculus
public import OSR.Handoff.Lp37LogBoundary
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Lp37LogBoundary Filter Topology

theorem lp37IteratedLog_readZero : intValue? (0:ℂ)=some 0 := (intValue?_eq _ _).2 (by norm_num)

theorem lp37IteratedLog_readOne : intValue? (1:ℂ)=some 1 := (intValue?_eq _ _).2 (by norm_num)

theorem lp37IteratedLog_readNegOne : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
