module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

noncomputable def lp43HyperExp_E (z : ℝ) := Real.exp (2*z)

noncomputable def wave (s z : ℝ) := (lp43HyperExp_E z-s)/(lp43HyperExp_E z+s)

theorem tanh_eq (z : ℝ) : Real.tanh z = wave 1 z := by
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,wave,lp43HyperExp_E,two_mul,Real.exp_add,Real.exp_neg]
  have h := Real.exp_pos z
  have unit : Real.exp z+ (Real.exp z)⁻¹ ≠ 0 := by positivity
  have unit₂ : Real.exp z * Real.exp z + 1 ≠ 0 := by positivity
  field_simp [h.ne',unit,unit₂]

end

end OSR.Toolkit
