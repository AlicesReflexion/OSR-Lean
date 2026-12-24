module

public import OSR.Toolkit.General
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.LawsWithHeads

@[expose] public section

/-!
# What the generic proofs use, in `offLog`

These laws say nothing about `ln` and `arctan`, so they are those of the usual complex
interpretation.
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

theorem FunCalc.offLog (E : Ext ℂ) : FunCalc (offLog E) :=
  let F := FunCalc.complexWith E
  ⟨F.sin, F.cos, F.sq, F.cos_two, F.sin_two, F.sin_add, F.cos_add, F.tan_eq, F.cot_eq, F.sec_eq,
    F.csc_eq, F.tan_ne, F.sec_ne, F.cot_ne, F.csc_ne, F.tan_of, F.sec_of, F.cot_of, F.csc_of,
    F.exp, F.exp_ne, F.exp_add, F.sinh, F.cosh, F.hsq, F.sinh_def, F.cosh_def, F.half, F.sinh_exp,
    F.cosh_exp, F.exp_neg, F.tanh_eq, F.coth_eq, F.sech_eq, F.csch_eq, F.tanh_ne, F.sech_ne,
    F.coth_ne, F.csch_ne, F.tanh_of, F.sech_of, F.coth_of, F.csch_of⟩

/-- Only `const_base` has a logarithm; off its cut, its argument is not zero. -/
theorem PowerAlg.offLog (E : Ext ℂ) : PowerAlg (offLog E) (offLogPower E) :=
  let A := PowerAlg.complexWith E
  ⟨A.add, A.mul_int, A.ne_zero, A.mul_base,
    fun F p h => A.const_base F p (Complex.slitPlane_ne_zero h)⟩

theorem PowerInv.offLog (E : Ext ℂ) : PowerInv (offLog E) (offLogPower E) :=
  let P := PowerInv.complex E
  ⟨P.inv, P.any, P.half, P.exp_int⟩

end OSR.Toolkit
