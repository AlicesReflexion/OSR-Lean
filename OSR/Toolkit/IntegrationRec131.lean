module

public import OSR.IntegrationFindings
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

open Set in
/-- The derivative of `Real.artanh` on `(-1, 1)`. -/
theorem hasDerivAt_artanh {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    HasDerivAt Real.artanh (1 - x ^ 2)⁻¹ x := by
  have hev : (fun y => 1 / 2 * Real.log ((1 + y) / (1 - y))) =ᶠ[𝓝 x] Real.artanh := by
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    rw [Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩]
  have hp : 0 < 1 + x := by linarith
  have hq : 0 < 1 - x := by linarith
  have hd : HasDerivAt (fun y => (1 + y) / (1 - y)) ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
    ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) (ne_of_gt hq) |>.congr_deriv (by simp)
  have := (hd.log (div_pos hp hq).ne').const_mul (1 / 2 : ℝ)
  refine (this.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hne : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hq' : 1 - x ≠ 0 := ne_of_gt hq
  have hp' : 1 + x ≠ 0 := ne_of_gt hp
  field_simp
  ring

/-- `n (x · x^(n-1)) = n xⁿ` for every integer `n` and every `x`. -/
theorem int_mul_zpow_pred (x : ℝ) (k : ℤ) : (k : ℝ) * (x * x ^ (k - 1)) = k * x ^ k := by
  rcases eq_or_ne k 0 with hk | hk
  · simp [hk]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx, zero_zpow k hk]
  · rw [mul_comm x, ← zpow_add_one₀ hx, sub_add_cancel]

end

end OSR.Toolkit
