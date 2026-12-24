module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Section 5.5: where arcsine and arccosine are defined over ℝ -/

namespace OSR.Rubi.S5_5

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem acosD_r (u : ℝ) : Interp.real.fnDefined .arccos u ↔ -1 ≤ u ∧ u ≤ 1 := Iff.rfl

theorem asinD_r (u : ℝ) : Interp.real.fnDefined .arcsin u ↔ -1 ≤ u ∧ u ≤ 1 := Iff.rfl

end

end OSR.Rubi.S5_5
