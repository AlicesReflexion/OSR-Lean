module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Toolkit.LocalSimp.Lp42HyperRadical
public import OSR.Toolkit.Lp42HyperAngles
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp42HyperRadical_iN _root_.OSR.Toolkit.lp42HyperRadical_i2
open OSR OSR.Calculus Filter Topology

theorem cNonzero (a b c t:ℝ) (hp : 0 < a+b*t^2) (ct : c*t ≠ 0) :
    ratio a b c t ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr hp).ne' ct

end

end OSR.Toolkit
