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

theorem integrationRec20_toInt?_val {I : Interp 𝕜} {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) :
    v = (k : 𝕜) := (I.toInt?_eq _ _).1 h

/-- The integer value of a metavariable constrained by `.int` and `.gt`. -/
theorem int_gt [CharZero 𝕜] {I : Interp 𝕜}
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) {v : 𝕜} {k : ℤ}
    (hk : I.toInt? v = some k) (z : ℤ) (h : I.lt (z : 𝕜) v) : z < k := by
  rw [integrationRec20_toInt?_val hk] at h
  have h' : I.lt ((z : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by simpa using h
  exact_mod_cast (hlt _ _).1 h'

/-- `(b - a s)(a + b s) = a b c²` when `a² = b²` and `s² + c² = 1`, rearranged. -/
theorem quot_core {a b s c P : 𝕜} (j : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hD : a + b * s ≠ 0) (hab : a ^ 2 = b ^ 2) (hP : s ^ 2 + c ^ 2 = 1) :
    a⁻¹ * (P * c ^ j) - b⁻¹ * (P * c ^ j * s) = P * c ^ (j + 2) * (a + b * s)⁻¹ := by
  field_simp
  linear_combination (-(P * c ^ j * a * b)) * hP + (-(P * c ^ j * s)) * hab

theorem integrationRec20_toInt?_two (I : Interp 𝕜) : I.toInt? (2 : 𝕜) = some 2 :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec20_toInt?_neg_one (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

/-- The integer value of a metavariable constrained to lie below `z`. -/
theorem int_lt [CharZero 𝕜] {I : Interp 𝕜}
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) {v : 𝕜} {k : ℤ}
    (hk : I.toInt? v = some k) (z : ℤ) (h : I.lt v (z : 𝕜)) : k < z := by
  rw [integrationRec20_toInt?_val hk] at h
  have h' : I.lt ((k : ℚ) : 𝕜) ((z : ℚ) : 𝕜) := by simpa using h
  exact_mod_cast (hlt _ _).1 h'

end

end OSR.Toolkit
