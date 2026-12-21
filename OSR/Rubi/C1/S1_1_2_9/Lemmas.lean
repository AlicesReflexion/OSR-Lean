module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_9

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Rewriting `u^m / √v` as `u^(m+1/2) / (√u √v)`, for `u > 0`. -/
theorem half_shift {u v A m : ℝ} (hu : 0 < u) (hv : √v ≠ 0) (hA : A ≠ 0) :
    (√u * √v)⁻¹ * (u ^ (m + 2⁻¹) * A⁻¹) = u ^ m * (√v * A)⁻¹ := by
  rw [Real.rpow_add hu, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have := Real.sqrt_ne_zero'.2 hu
  field_simp

end

end OSR.Rubi.S1_1_2_9
