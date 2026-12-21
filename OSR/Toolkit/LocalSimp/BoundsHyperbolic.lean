module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem boundsHyperbolic_readZero : intValue? (0 : ℝ) = some 0 := by
  simpa using intValue?_intCast (α := ℝ) 0

theorem boundsHyperbolic_readOne : intValue? (1 : ℝ) = some 1 := by
  simpa using intValue?_intCast (α := ℝ) 1

theorem boundsHyperbolic_readMinusOne : intValue? (-1 : ℝ) = some (-1) := by
  simpa using intValue?_intCast (α := ℝ) (-1)

theorem boundsHyperbolic_readTwo : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem readThree : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)

theorem readMinusThree : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
