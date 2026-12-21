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

theorem integrationRec35_toInt?_val {I : Interp 𝕜} {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) :
    v = (k : 𝕜) := (I.toInt?_eq _ _).1 h

theorem integrationRec35_toInt?_neg_one (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

/-- `(a + b xⁿ)^p = x^(n p) (b + a x^(-n))^p` for `x ≠ 0` or `n = 0`. -/
theorem pos_flip (w a b : 𝕜) (n p : ℤ) (h : w ≠ 0 ∨ n = 0) :
    (a + b * w ^ n) ^ p = w ^ (n * p) * (b + a * w ^ (-n)) ^ p := by
  rcases h with hw | rfl
  · have hn : w ^ n ≠ 0 := zpow_ne_zero n hw
    have h1 : b + a * w ^ (-n) = (a + b * w ^ n) * (w ^ n)⁻¹ := by
      rw [zpow_neg]; field_simp; ring
    have hz : w ^ (n * p) ≠ 0 := zpow_ne_zero _ hw
    rw [h1, mul_zpow, inv_zpow, ← zpow_mul]
    field_simp
  · simp [add_comm]

end

end OSR.Toolkit
