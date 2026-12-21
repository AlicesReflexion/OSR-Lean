module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem lp56QuadraticDomain_mone : intValue? (-1:ℝ)=some (-1) := (intValue?_eq ..).2 (by norm_num)

theorem lp56QuadraticDomain_two : intValue? (2:ℝ)=some 2 := (intValue?_eq ..).2 (by norm_num)

theorem lp56QuadraticDomain_one : intValue? (1:ℝ)=some 1 := (intValue?_eq ..).2 (by norm_num)

end

end OSR.Toolkit
