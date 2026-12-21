module

public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec232_hasDerivAt_lin (a b t : ℝ) : HasDerivAt (fun w => a + b * w) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

/-- Where `|tan u| < 1`, `cos^2 u - sin^2 u = cos (2 u)` is positive. -/
theorem cos_two_pos {u : ℝ} (hc : Real.cos u ≠ 0) (h1 : -1 < Real.tan u)
    (h2 : Real.tan u < 1) : 0 < 2 * Real.cos u ^ 2 - 1 := by
  have hT : Real.tan u ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_lt]; exact ⟨h1, h2⟩
  have hC : 0 < Real.cos u ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))
  rw [Real.tan_eq_sin_div_cos, div_pow, div_lt_one hC] at hT
  nlinarith [Real.sin_sq_add_cos_sq u]

end

end OSR.Toolkit
