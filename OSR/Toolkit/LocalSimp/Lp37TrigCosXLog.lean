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

theorem lp37TrigCosXLog_readNegOne : intValue? (-1:ℂ) = some (-1:ℤ) :=
  (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
