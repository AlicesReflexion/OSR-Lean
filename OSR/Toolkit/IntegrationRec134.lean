module

public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- `d/dw tanh (a + b w) = b / cosh² (a + b w)`. -/
theorem hasDerivAt_tanh_lin (a b t : ℝ) :
    HasDerivAt (fun w => Real.tanh (a + b * w)) (b / Real.cosh (a + b * t) ^ 2) t := by
  have hl : HasDerivAt (fun w => a + b * w) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hc : Real.cosh (a + b * t) ≠ 0 := (Real.cosh_pos _).ne'
  have h := ((Real.hasDerivAt_sinh (a + b * t)).div (Real.hasDerivAt_cosh (a + b * t)) hc).comp t hl
  have hf : (fun w => Real.tanh (a + b * w)) = (fun w => Real.sinh (a + b * w) / Real.cosh (a + b * w)) := by
    funext w; rw [Real.tanh_eq_sinh_div_cosh]
  rw [hf]
  refine h.congr_deriv ?_
  have hcs := Real.cosh_sq_sub_sinh_sq (a + b * t)
  field_simp
  linear_combination b * hcs

/-- `d/dw coth (a + b w) = -b / sinh² (a + b w)` where `sinh (a + b w) ≠ 0`. -/
theorem hasDerivAt_coth_lin (a b t : ℝ) (hs : Real.sinh (a + b * t) ≠ 0) :
    HasDerivAt (fun w => Fn.coth (a + b * w)) (-b / Real.sinh (a + b * t) ^ 2) t := by
  have hl : HasDerivAt (fun w => a + b * w) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have h := ((Real.hasDerivAt_cosh (a + b * t)).div (Real.hasDerivAt_sinh (a + b * t)) hs).comp t hl
  have hev : (fun w => Real.cosh (a + b * w) / Real.sinh (a + b * w)) =ᶠ[𝓝 t] (fun w => Fn.coth (a + b * w)) := by
    have hcont : ContinuousAt (fun w => Real.sinh (a + b * w)) t := by fun_prop
    filter_upwards [hcont.eventually_ne hs] with w hw
    have hc : Real.cosh (a + b * w) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [Fn.coth, Real.tanh_eq_sinh_div_cosh]
    field_simp
  refine (h.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hcs := Real.cosh_sq_sub_sinh_sq (a + b * t)
  field_simp
  linear_combination -b * hcs

end

end OSR.Toolkit
