module

public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.General
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale

@[expose] public section

/-!
# What the generic proofs use, in `offLog`

These laws say nothing about `ln` and `arctan`, so they are those of the usual complex interpretation.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

theorem OrderLaws.offLog (E : Ext ℂ) : OrderLaws (offLog E) :=
  ⟨(OrderLaws.complexWith E).combination⟩

theorem ScaleLaws.offLog (E : Ext ℂ) : ScaleLaws (offLog E) (offLogPower E) :=
  let S := ScaleLaws.complexWith E
  ⟨S.scale, S.root, S.neg_mul_pos⟩

theorem RootEdge.offLog (E : Ext ℂ) : RootEdge (offLog E) :=
  ⟨(RootEdge.complexWith E).quadratic⟩

theorem CoshCalc.offLog (E : Ext ℂ) : CoshCalc (offLog E) :=
  let C := CoshCalc.complexWith E
  ⟨C.zero, C.root, C.arccosh, C.nhds, C.ne⟩

theorem OrdCalc.realWith (E : Ext ℝ) : OrdCalc (Interp.real.withExt E) :=
  ⟨OrdCalc.real.ne, OrdCalc.real.trans⟩

end OSR.Toolkit
