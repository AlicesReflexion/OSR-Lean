module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import OSR.Calculus
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem readN1 : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem readN2 : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp45RepeatedQuadraticCases_read0 : intValue? (0:ℝ)=some 0 := (intValue?_eq _ _).2 (by norm_num)

theorem lp45RepeatedQuadraticCases_read1 : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)

theorem read2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
