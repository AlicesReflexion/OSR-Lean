module

public import OSR.Calculus
public import OSR.Export
public import OSR.Interp
public import OSR.Toolkit.Lp39ElementaryProofs
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp39ElementaryProofs_readTwo : intValue? (2:ℝ) = some 2 := lp39ElementaryProofs_read_two .real

theorem lp39ElementaryProofs_readNegOne : intValue? (-1:ℝ) = some (-1) := read_minus_one .real

theorem readTwoC : intValue? (2:ℂ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)

theorem readNegOneC : intValue? (-1:ℂ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
