module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec39
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1StatedRewrites

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec39_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec39_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `x^(-n)` is defined where `x^n` is. -/
theorem def_neg {x n : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, -n = j := by
  rcases h with h | ⟨h, j, rfl⟩
  exacts [Or.inl h, Or.inr ⟨h, -j, by push_cast; ring⟩]

theorem flip_ne {x n a b : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j)
    (hq : a + b * x ^ n ≠ 0) : b + a * x ^ (-n) ≠ 0 := by
  rw [Toolkit.flip_eq a b h]
  exact mul_ne_zero (inv_ne_zero (Toolkit.npow_inv h).2) hq

/-- The integrand identity of 1.1.3.3 #2 and 1.1.3.4 #10, with `X = x^n`. -/
theorem flip_id {X a b c d : ℝ} (k l : ℤ) (hX : X ≠ 0) :
    X ^ (k + l) * (X⁻¹ * (a + b * X)) ^ k * (X⁻¹ * (c + d * X)) ^ l =
      (a + b * X) ^ k * (c + d * X) ^ l := by
  rw [mul_zpow, mul_zpow, zpow_add₀ hX, inv_zpow, inv_zpow]
  field_simp

end

end OSR.Rubi.S1_1_3
