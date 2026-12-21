module

public import OSR.Handoff.CalculusLogCut
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem sourceCutSpecialisation_readOne : intValue? (1:ℂ) = some 1 := (intValue?_eq _ _).2 (by norm_num)

theorem sourceCutSpecialisation_readZero : intValue? (0:ℂ) = some 0 := (intValue?_eq _ _).2 (by norm_num)

theorem sourceCutSpecialisation_readNegOne : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
