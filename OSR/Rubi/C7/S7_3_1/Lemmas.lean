module

public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Section 7.3.1: `artanh` as logarithms, and powers of `1 / x` -/

namespace OSR.Rubi.S7_3_1

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `a + b arctanh u` in the logarithmic form of the rules. -/
theorem key {a b u : ℝ} (h : Interp.real.fnDefined .arctanh u) :
    a + b * Interp.real.ln (1 + u) * 2⁻¹ + -(b * Interp.real.ln (1 + -u) * 2⁻¹) =
      a + b * Interp.real.fn .arctanh u := by
  rw [(InvValues.real.arctanh_ln u h).2.2]
  ring

/-- `x^(-k) c⁻¹ = (c x^k)⁻¹` for an integer `k`. -/
theorem inv_form {x c : ℝ} (k : ℤ) :
    PowerExt.real.pow x (-(k : ℝ)) * c⁻¹ = (c * PowerExt.real.pow x k)⁻¹ := by
  change x ^ (-(k : ℝ)) * c⁻¹ = (c * x ^ (k : ℝ))⁻¹
  rw [show -(k : ℝ) = ((-k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast, Real.rpow_intCast,
    zpow_neg, mul_inv, mul_comm]

end

end OSR.Rubi.S7_3_1
