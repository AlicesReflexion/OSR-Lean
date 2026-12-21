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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem lp37Three_readCast (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).2 rfl

theorem lp37Three_readMinus (k : ℤ) : intValue? ((k:ℝ)+ -1)=some (k-1) := (intValue?_eq _ _).2 (by push_cast; ring)

theorem lp37Three_readPlus (k : ℤ) : intValue? ((k:ℝ)+1)=some (k+1) := (intValue?_eq _ _).2 (by push_cast; ring)

theorem lp37Three_readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem lp37Three_readNegOne : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
