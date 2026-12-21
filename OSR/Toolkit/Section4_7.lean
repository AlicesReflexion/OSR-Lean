module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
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

theorem section4_7_tan_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.cos u ≠ 0) :
    HasDerivAt I.tan ((I.cos u ^ 2)⁻¹) u := by
  have e : I.tan = fun v => I.sin v * (I.cos v)⁻¹ := funext C.tan_eq
  rw [e]
  refine ((C.sin u).fun_mul ((C.cos u).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination C.sq u

theorem section4_7_cot_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.sin u ≠ 0) :
    HasDerivAt (I.fn .cot) (-(I.sin u ^ 2)⁻¹) u := by
  have e : I.fn .cot = fun v => I.cos v * (I.sin v)⁻¹ := funext C.cot_eq
  rw [e]
  refine ((C.cos u).fun_mul ((C.sin u).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination -C.sq u

theorem section4_7_sec_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.cos u ≠ 0) :
    HasDerivAt (I.fn .sec) (I.sin u * (I.cos u ^ 2)⁻¹) u := by
  have e : I.fn .sec = fun v => (I.cos v)⁻¹ := funext C.sec_eq
  rw [e]
  refine ((C.cos u).fun_inv h).congr_deriv ?_
  field_simp

theorem section4_7_csc_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.sin u ≠ 0) :
    HasDerivAt (I.fn .csc) (-(I.cos u * (I.sin u ^ 2)⁻¹)) u := by
  have e : I.fn .csc = fun v => (I.sin v)⁻¹ := funext C.csc_eq
  rw [e]
  refine ((C.sin u).fun_inv h).congr_deriv ?_
  field_simp

end

end OSR.Toolkit
