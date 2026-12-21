module

public import OSR.Calculus
public import OSR.Export
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp50ElementaryTan3_intM6 : intValue? (-6:ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_intM4 : intValue? (-4:ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_intM3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_intM2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_intZ : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_intO : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_intT : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_intTh : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_intF : intValue? (4:ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_intS : intValue? (6:ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem lp50ElementaryTan3_cintM6 : intValue? (-6:ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_cintM4 : intValue? (-4:ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_cintM3 : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_cintM2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_cintM1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_cintZ : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_cintO : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_cintT : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_cintTh : intValue? (3:ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_cintF : intValue? (4:ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50ElementaryTan3_cintS : intValue? (6:ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
