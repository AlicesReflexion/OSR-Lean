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

theorem lp39ElementaryProofs_read_two (I : Interp ℝ) : I.toInt? 2 = some 2 :=
  (I.toInt?_eq _ _).2 (by norm_num)

theorem read_minus_one (I : Interp ℝ) : I.toInt? (-1) = some (-1) :=
  (I.toInt?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
