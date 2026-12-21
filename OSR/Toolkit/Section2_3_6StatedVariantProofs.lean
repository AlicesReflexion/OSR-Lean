module

public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem section2_3_6StatedVariantProofs_sech_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.fn .cosh u ≠ 0) :
    HasDerivAt (I.fn .sech) (-(I.fn .sinh u * (I.fn .cosh u ^ 2)⁻¹)) u := by
  have e : I.fn .sech = fun v => (I.fn .cosh v)⁻¹ := funext C.sech_eq
  rw [e]
  refine ((C.cosh u).fun_inv h).congr_deriv ?_
  field_simp

theorem section2_3_6StatedVariantProofs_csch_d {I : Interp 𝕜} (C : FunCalc I) {u : 𝕜} (h : I.fn .sinh u ≠ 0) :
    HasDerivAt (I.fn .csch) (-(I.fn .cosh u * (I.fn .sinh u ^ 2)⁻¹)) u := by
  have e : I.fn .csch = fun v => (I.fn .sinh v)⁻¹ := funext C.csch_eq
  rw [e]
  refine ((C.sinh u).fun_inv h).congr_deriv ?_
  field_simp

end

end OSR.Toolkit
