module

public import OSR.HeadSemantics
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # `ln|v|` over ℝ

RUBI writes `ln(v)`, which over ℝ has a value for `v > 0` only. `ln|v|` has the same derivative
`1/v` and a value for every `v ≠ 0`. -/

namespace OSR.Toolkit

open OSR

variable (E : Ext ℝ) (v : ℝ)

theorem absDefined_real : (Interp.real.withExt E).fnDefined .abs v := trivial

theorem ln_abs_real : (Interp.real.withExt E).ln ((Interp.real.withExt E).fn .abs v) = Real.log v :=
  Real.log_abs v

theorem lnDefined_abs_real :
    (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs v) ↔ v ≠ 0 :=
  abs_pos

end OSR.Toolkit
