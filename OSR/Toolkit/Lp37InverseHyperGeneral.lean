module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.SymDeriv
public import OSR.Toolkit.Lp37InverseHyper
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

noncomputable def plusD (s c d z : ℝ) := 1+c-d+s*(1+c+d)*lp37InverseHyper_E z

noncomputable def minusD (s c d z : ℝ) := 1-c+d+s*(1-c-d)*lp37InverseHyper_E z

theorem cancelGeneral {e s d R P M a b : ℝ} (hn : e+s ≠ 0) (hr : R ≠ 0)
    (hp : P ≠ 0) (hm : M ≠ 0) (split : R*(e+s)^2 = P*M)
    (cross : a*M - b*P = 4*d) :
    R⁻¹*(d*((2*e*(e+s)-(e-s)*(2*e))/(e+s)^2)) = s*e*(a/P-b/M) := by
  calc
    _ = (4*d*s*e)/(R*(e+s)^2) := by field_simp [hn,hr]; ring
    _ = _ := by rw [split,← cross]; field_simp [hp,hm]

end

end OSR.Toolkit
