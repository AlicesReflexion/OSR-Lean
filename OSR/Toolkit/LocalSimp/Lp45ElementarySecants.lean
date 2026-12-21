module

public import OSR.Calculus
public import OSR.Export
public import OSR.Handoff.Lp45ElementaryPowers
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp45ElementarySecants_intM6 : intValue? (-6:ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)

theorem lp45ElementarySecants_intM4 : intValue? (-4:ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)

theorem lp45ElementarySecants_intM3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)

theorem lp45ElementarySecants_intM2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp45ElementarySecants_intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp45ElementarySecants_intZ : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)

theorem lp45ElementarySecants_intO : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp45ElementarySecants_intT : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp45ElementarySecants_intTh : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)

theorem lp45ElementarySecants_intF : intValue? (4:ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)

theorem lp45ElementarySecants_intS : intValue? (6:ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
