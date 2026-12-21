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

theorem lp37Reciprocal_readInv : intValue? (-1:ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

theorem lp37Reciprocal_readTwo : intValue? (2:ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)

theorem lp37Reciprocal_readCast (k : ℤ) : intValue? (k:ℝ) = some k := (intValue?_eq _ _).2 rfl

theorem lp37Reciprocal_readNeg (k : ℤ) : intValue? (-(k:ℝ)) = some (-k) :=
  (intValue?_eq _ _).2 (by norm_num)

theorem readAddTwo (k : ℤ) : intValue? ((k:ℝ) + 2) = some (k+2) :=
  (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
