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

theorem lp37RealIsotropic_readTwo : intValue? (2 : ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)

theorem lp37RealIsotropic_readNegOne : intValue? (-1 : ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

theorem zeroPair {a b : ℝ} (h : a^2+b^2=0) : a=0 ∧ b=0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

end

end OSR.Toolkit
