module

public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `tanh y = (e^(2y) - 1) / (e^(2y) + 1)`, with `e^(2y) = e^y e^y`. -/
theorem tform (y : ℝ) :
    Interp.real.fn .tanh y = (Interp.real.exp y * Interp.real.exp y - 1) *
      (Interp.real.exp y * Interp.real.exp y + 1)⁻¹ := by
  have hX : 0 < Interp.real.exp y := Real.exp_pos y
  rw [FunCalc.real.tanh_eq, FunCalc.real.sinh_exp, FunCalc.real.cosh_exp]
  have h1 : Interp.real.exp y * Interp.real.exp y + 1 ≠ 0 := by positivity
  have h2 : Interp.real.exp y + (Interp.real.exp y)⁻¹ ≠ 0 := by positivity
  field_simp

end

end OSR.Toolkit
