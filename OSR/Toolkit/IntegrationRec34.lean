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

theorem integrationRec34_toInt?_val {I : Interp 𝕜} {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) :
    v = (k : 𝕜) := (I.toInt?_eq _ _).1 h

theorem integrationRec34_toInt?_neg_one (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

/-- `(c + d x^(-n))^q = (d + c xⁿ)^q (x^(n q))⁻¹` for `x ≠ 0` or `n = 0`. -/
theorem neg_flip (w c d : 𝕜) (n q : ℤ) (h : w ≠ 0 ∨ n = 0) :
    (c + d * w ^ (-n)) ^ q = (d + c * w ^ n) ^ q * (w ^ (n * q))⁻¹ := by
  rcases h with hw | rfl
  · have hn : w ^ n ≠ 0 := zpow_ne_zero n hw
    have h1 : c + d * w ^ (-n) = (d + c * w ^ n) * (w ^ n)⁻¹ := by
      rw [zpow_neg]; field_simp; ring
    rw [h1, mul_zpow, inv_zpow, ← zpow_mul]
  · simp [add_comm]

end

end OSR.Toolkit
