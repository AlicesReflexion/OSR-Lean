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

theorem integrationRec32_toInt?_val {I : Interp 𝕜} {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) :
    v = (k : 𝕜) := (I.toInt?_eq _ _).1 h

/-- `x^(2 n p) (c + b x^(-n) + a x^(-2n))^p = (a + b xⁿ + c x²ⁿ)^p` for `x ≠ 0`. -/
theorem trinom_core (w a b c : 𝕜) (n p : ℤ) (hw : w ≠ 0) :
    w ^ (2 * n * p) * (c + b * w ^ (-n) + a * w ^ (-(2 * n))) ^ p =
      (a + b * w ^ n + c * w ^ (2 * n)) ^ p := by
  have hn : w ^ n ≠ 0 := zpow_ne_zero n hw
  have h2 : w ^ (2 * n) = w ^ n * w ^ n := by rw [two_mul, zpow_add₀ hw]
  have h1 : c + b * w ^ (-n) + a * w ^ (-(2 * n)) =
      (a + b * w ^ n + c * w ^ (2 * n)) * (w ^ (2 * n))⁻¹ := by
    rw [zpow_neg, zpow_neg, h2]; field_simp; ring
  have hz : w ^ (2 * n * p) ≠ 0 := zpow_ne_zero _ hw
  rw [h1, mul_zpow, inv_zpow, ← zpow_mul]
  field_simp

end

end OSR.Toolkit
