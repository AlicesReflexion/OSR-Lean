module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.C1.S1_1_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_4

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `x^(m + n k) = x^m (x^n)^k` where `x^m` and `x^n` are defined, for an integer `k`. -/
theorem pow_add_mul {x m n : ℝ} (k : ℤ) (hm : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, m = j)
    (hn : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) : x ^ (m + n * k) = x ^ m * (x ^ n) ^ k := by
  rcases hm with hx | ⟨hx, j, rfl⟩
  · rw [Real.rpow_add hx, Toolkit.section1StatedRewrites_pow_mul_int k (Or.inl hx)]
  rcases hn with hx' | ⟨-, i, rfl⟩
  · rw [Real.rpow_add hx', Toolkit.section1StatedRewrites_pow_mul_int k (Or.inl hx')]
  rw [show (j : ℝ) + i * k = ((j + i * k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
    Real.rpow_intCast, Real.rpow_intCast, zpow_add₀ hx, zpow_mul]

/-- `x^(m + n k)` is defined where `x^m` and `x^n` are, for an integer `k`. -/
theorem def_add_mul {x m n : ℝ} (k : ℤ) (hm : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, m = j)
    (hn : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, m + n * k = j := by
  rcases hm with hx | ⟨hx, j, rfl⟩
  · exact Or.inl hx
  rcases hn with hx' | ⟨-, i, rfl⟩
  · exact Or.inl hx'
  exact Or.inr ⟨hx, j + i * k, by push_cast; ring⟩

end

end OSR.Rubi.S1_1_3_4
