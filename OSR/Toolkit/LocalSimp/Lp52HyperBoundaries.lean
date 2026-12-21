module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import OSR.Calculus
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp52HyperBoundaries_iN2 : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp52HyperBoundaries_iN1 : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp52HyperBoundaries_i0 : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).2 (by norm_num)

theorem lp52HyperBoundaries_i1 : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp52HyperBoundaries_i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
