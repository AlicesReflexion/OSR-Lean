module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

noncomputable def lp37InverseHyper_E (z : ℝ) := Real.exp (2*z)

noncomputable def quotient (s z : ℝ) := (lp37InverseHyper_E z-s)/(lp37InverseHyper_E z+s)

theorem tanhEq (z : ℝ) : Real.tanh z = quotient 1 z := by
  rw [Real.tanh_eq, Real.exp_neg]
  simp only [quotient,lp37InverseHyper_E,two_mul,Real.exp_add]
  have p := Real.exp_pos z
  have d1 : Real.exp z + (Real.exp z)⁻¹ ≠ 0 := by positivity
  have d2 : Real.exp z * Real.exp z + 1 ≠ 0 := by positivity
  field_simp [d1,d2,p.ne']

theorem cancelExceptional {e s d R D : ℝ} (hn : e+s ≠ 0) (hr : R ≠ 0)
    (hd : D ≠ 0) (h : R*(e+s)^2 = -4*d*s*e*D) :
    R⁻¹*(d*((2*e*(e+s)-(e-s)*(2*e))/(e+s)^2)) = -D⁻¹ := by
  field_simp [hn, hr, hd]
  linear_combination h

end

end OSR.Toolkit
