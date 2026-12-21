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

theorem lp43ElementarySubst_intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp43ElementarySubst_intOne : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)

theorem lp43ElementarySubst_intZero : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
