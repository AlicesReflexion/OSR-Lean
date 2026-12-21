module

public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrinomialSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem lp37AlgebraBranches_m1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)

theorem lp37AlgebraBranches_z0 : intValue? (0:ℂ) = some 0 := (intValue?_eq _ _).mpr (by norm_num)

theorem lp37AlgebraBranches_z1 : intValue? (1:ℂ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)

theorem lp37AlgebraBranches_z2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)

end

end OSR.Toolkit
