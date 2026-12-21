module

public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem lp39HyperProofs_readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem readMOne : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
