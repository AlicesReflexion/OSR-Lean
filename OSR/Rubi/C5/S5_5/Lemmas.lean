module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.5: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_5

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem acos_r (u : ℝ) : Interp.real.fn .arccos u = Real.arccos u := rfl

theorem asin_r (u : ℝ) : Interp.real.fn .arcsin u = Real.arcsin u := rfl

theorem acosD_r (u : ℝ) : Interp.real.fnDefined .arccos u ↔ -1 ≤ u ∧ u ≤ 1 := Iff.rfl

theorem asinD_r (u : ℝ) : Interp.real.fnDefined .arcsin u ↔ -1 ≤ u ∧ u ≤ 1 := Iff.rfl

end

end OSR.Rubi.S5_5
