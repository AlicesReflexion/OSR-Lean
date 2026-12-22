module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.FractionalPower.InverseFunctions
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.3: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3

section
open OSR OSR.Calculus

/-- Reciprocal arccotangent derivative, valid on both open components. -/
theorem cot_deriv {f : ℝ → ℝ} {v t : ℝ} (hd : HasDerivAt f v t) (nz : f t ≠ 0) :
    HasDerivAt (fun x => Real.arctan (f x)⁻¹) (-v / (1 + f t ^ 2)) t := by
  apply ((Real.hasDerivAt_arctan' _).comp t (hd.inv nz)).congr_deriv
  have p : 1 + (f t)⁻¹ ^ 2 ≠ 0 := by positivity
  have q : 1 + f t ^ 2 ≠ 0 := by positivity
  change (1 + (f t)⁻¹ ^ 2)⁻¹ * (-v / f t^2) = -v / (1 + f t^2)
  rw [inv_mul_eq_iff_eq_mul₀ p]
  field_simp [nz,q]
  all_goals ring

end

end OSR.Rubi.S5_3
