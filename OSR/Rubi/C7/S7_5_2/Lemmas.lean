module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_5_2

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem exp_r (u : ℝ) : Interp.real.exp u = Real.exp u := rfl

theorem at_r (u : ℝ) : Interp.real.fn .arcsinh u = Real.arsinh u := rfl

theorem atd_r (u : ℝ) : Interp.real.fn .arccosh u = Real.arcosh u := rfl

theorem lt_r (u : ℝ) : Interp.real.fnDefined .arccosh u ↔ 1 ≤ u := Iff.rfl

theorem exp_int_mul (k : ℤ) (u : ℝ) : Real.exp (k * u) = Real.exp u ^ k := by
  rw [mul_comm, Real.exp_mul, Real.rpow_intCast]

end

end OSR.Rubi.S7_5_2
