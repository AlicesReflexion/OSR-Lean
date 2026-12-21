module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `d + c² d x²` splits as `d (1 + c² x²)` under an integer power. -/
theorem vsplit {d c x : ℝ} (k : ℤ) :
    (d + c ^ 2 * d * x ^ 2) ^ (k : ℝ) = d ^ (k : ℝ) * (1 + c ^ 2 * x ^ 2) ^ (k : ℝ) := by
  rw [show d + c ^ 2 * d * x ^ 2 = d * (1 + c ^ 2 * x ^ 2) by ring, Real.rpow_intCast,
    Real.rpow_intCast, Real.rpow_intCast, mul_zpow]

end

end OSR.Toolkit
