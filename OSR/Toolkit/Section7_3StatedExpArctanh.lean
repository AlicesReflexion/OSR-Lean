module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Where `artanh (a x)⁻¹` is defined, `(a x)² > 1`. -/
theorem inv_sq {a x : ℝ} (h0 : a * x ≠ 0) (h : -1 < (a * x)⁻¹ ∧ (a * x)⁻¹ < 1) :
    0 < (a * x) ^ 2 - 1 := by
  have h1 : (a * x)⁻¹ ^ 2 < 1 := by nlinarith [h.1, h.2]
  have h2 : 0 < (a * x) ^ 2 := by positivity
  have h3 : (a * x)⁻¹ ^ 2 * (a * x) ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
  nlinarith

end

end OSR.Toolkit
