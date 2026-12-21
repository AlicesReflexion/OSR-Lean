module

public import OSR.Calculus
public import OSR.Export
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp40ElementaryDoubleAngle_iZeroreal : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)

theorem lp40ElementaryDoubleAngle_iOnereal : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp40ElementaryDoubleAngle_iTworeal : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp40ElementaryDoubleAngle_iNegreal : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp40ElementaryDoubleAngle_iZerocomplex : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)

theorem lp40ElementaryDoubleAngle_iOnecomplex : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp40ElementaryDoubleAngle_iTwocomplex : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp40ElementaryDoubleAngle_iNegcomplex : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
