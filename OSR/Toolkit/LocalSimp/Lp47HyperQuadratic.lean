module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp47HyperQuadratic_i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem lp47HyperQuadratic_iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem i3 : intValue? (3:ℝ)=some 3 := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
