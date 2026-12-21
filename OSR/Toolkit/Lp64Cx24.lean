module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp64Cx24_cx_sqrt_ofReal {r : ℝ} (h : 0 ≤ r) : FnC.sqrt (r : ℂ) = ((Real.sqrt r : ℝ) : ℂ) := by
  rw [FnC.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow h]
  norm_num

end

end OSR.Toolkit
