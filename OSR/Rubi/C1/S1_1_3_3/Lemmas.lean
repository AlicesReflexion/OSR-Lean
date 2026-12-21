module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_3

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `x^(n k)` is defined where `x^n` is, for an integer `k`. -/
theorem def_mul {x n : ℝ} (k : ℤ) (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n * k = j := by
  rcases h with h | ⟨h, j, rfl⟩
  exacts [Or.inl h, Or.inr ⟨h, j * k, by push_cast; ring⟩]

end

end OSR.Rubi.S1_1_3_3
