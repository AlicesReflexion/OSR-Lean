module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.Handoff.HyperbolicRepairSolve
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrinomialSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem tanh_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.fn .cosh u ≠ 0) :
    HasDerivAt (I.fn .tanh) ((I.fn .cosh u ^ 2)⁻¹) u := by
  have e : I.fn .tanh = fun v => I.fn .sinh v * (I.fn .cosh v)⁻¹ := funext C.tanh_eq
  rw [e]
  refine ((C.sinh u).fun_mul ((C.cosh u).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination C.hsq u

theorem coth_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.fn .sinh u ≠ 0) :
    HasDerivAt (I.fn .coth) (-(I.fn .sinh u ^ 2)⁻¹) u := by
  have e : I.fn .coth = fun v => I.fn .cosh v * (I.fn .sinh v)⁻¹ := funext C.coth_eq
  rw [e]
  refine ((C.cosh u).fun_mul ((C.sinh u).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination -C.hsq u

theorem section6_sech_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.fn .cosh u ≠ 0) :
    HasDerivAt (I.fn .sech) (-(I.fn .sinh u * (I.fn .cosh u ^ 2)⁻¹)) u := by
  have e : I.fn .sech = fun v => (I.fn .cosh v)⁻¹ := funext C.sech_eq
  rw [e]
  refine ((C.cosh u).fun_inv h).congr_deriv ?_
  field_simp

theorem section6_csch_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.fn .sinh u ≠ 0) :
    HasDerivAt (I.fn .csch) (-(I.fn .cosh u * (I.fn .sinh u ^ 2)⁻¹)) u := by
  have e : I.fn .csch = fun v => (I.fn .sinh v)⁻¹ := funext C.csch_eq
  rw [e]
  refine ((C.sinh u).fun_inv h).congr_deriv ?_
  field_simp

end

end OSR.Toolkit
