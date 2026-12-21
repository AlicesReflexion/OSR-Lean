module

public import OSR.Handoff.CalculusLogCut
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem sourceLogCut_readZero : intValue? (0 : ℂ) = some 0 := (intValue?_eq _ _).2 (by norm_num)

theorem sourceLogCut_readOne : intValue? (1 : ℂ) = some 1 := (intValue?_eq _ _).2 (by norm_num)

theorem sourceLogCut_readNegOne : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
