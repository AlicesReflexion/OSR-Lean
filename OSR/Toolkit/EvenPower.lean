module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # A real power that is positive -/

namespace OSR.Toolkit

/-- `x ^ q` is positive for `x > 0`, and for `x ≠ 0` if `q` is an even integer. -/
theorem rpow_pos_of_even {x q : ℝ} (h0 : x ≠ 0) (h : 0 < x ∨ ∃ j : ℤ, q * 2⁻¹ = j) : 0 < x ^ q := by
  rcases h with h | ⟨j, h⟩
  · exact Real.rpow_pos_of_pos h q
  · obtain rfl : q = ((2 * j : ℤ) : ℝ) := by push_cast; linear_combination 2 * h
    rw [Real.rpow_intCast]
    exact Even.zpow_pos (even_two_mul j) h0

end OSR.Toolkit
