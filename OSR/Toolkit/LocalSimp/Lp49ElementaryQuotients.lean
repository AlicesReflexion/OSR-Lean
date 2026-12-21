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

theorem lp49ElementaryQuotients_intM6 : intValue? (-6:ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_intM4 : intValue? (-4:ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_intM3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_intM2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_intZ : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_intO : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_intT : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_intTh : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_intF : intValue? (4:ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_intS : intValue? (6:ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem lp49ElementaryQuotients_cintM6 : intValue? (-6:ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_cintM4 : intValue? (-4:ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_cintM3 : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_cintM2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_cintM1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_cintZ : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_cintO : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_cintT : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_cintTh : intValue? (3:ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_cintF : intValue? (4:ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)

theorem lp49ElementaryQuotients_cintS : intValue? (6:ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
