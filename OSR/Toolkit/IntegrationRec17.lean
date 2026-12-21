module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Interp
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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem integrationRec17_toInt?_val {I : Interp 𝕜} {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) :
    v = (k : 𝕜) := (I.toInt?_eq _ _).1 h

theorem integrationRec17_toInt?_m1 (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

/-- `w^a w^b = w^(a+b)` when `w ≠ 0` or both exponents are nonnegative. -/
theorem zpow_add_of (w : 𝕜) (a b : ℤ) (h : w ≠ 0 ∨ (0 ≤ a ∧ 0 ≤ b)) :
    w ^ a * w ^ b = w ^ (a + b) := by
  rcases h with h | ⟨ha, hb⟩
  · exact (zpow_add₀ h a b).symm
  · lift a to ℕ using ha
    lift b to ℕ using hb
    rw [zpow_natCast, zpow_natCast, ← Int.natCast_add, zpow_natCast, _root_.pow_add]

end

end OSR.Toolkit
