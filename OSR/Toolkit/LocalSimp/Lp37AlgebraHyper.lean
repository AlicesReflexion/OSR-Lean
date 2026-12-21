module

public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem lp37AlgebraHyper_m1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)

theorem lp37AlgebraHyper_z0 : intValue? (0:ℂ) = some 0 := (intValue?_eq _ _).mpr (by norm_num)

theorem lp37AlgebraHyper_z1 : intValue? (1:ℂ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)

theorem lp37AlgebraHyper_z2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)

end

end OSR.Toolkit
