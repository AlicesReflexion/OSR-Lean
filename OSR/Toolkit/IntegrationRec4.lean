module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `x^(n p) (b + a x^(-n))^p = (a + b x^n)^p` for `x ≠ 0`. -/
theorem binom_core (w a b : 𝕜) (n p : ℤ) (hw : w ≠ 0) :
    w ^ (n * p) * (b + a * w ^ (-n)) ^ p = (a + b * w ^ n) ^ p := by
  have hn : w ^ n ≠ 0 := zpow_ne_zero n hw
  have h1 : b + a * w ^ (-n) = (a + b * w ^ n) * (w ^ n)⁻¹ := by
    rw [zpow_neg]; field_simp; ring
  have hz : w ^ (n * p) ≠ 0 := zpow_ne_zero _ hw
  rw [h1, mul_zpow, inv_zpow, ← zpow_mul]
  field_simp

/-- `binom_core` with `x^(-n)` written `(x^n)⁻¹`, as `simp` leaves it. -/
theorem binom_core_inv (w a b : 𝕜) (n p : ℤ) (hw : w ≠ 0) :
    w ^ (n * p) * (b + a * (w ^ n)⁻¹) ^ p = (a + b * w ^ n) ^ p := by
  simpa using binom_core w a b n p hw

/-- The integer an assignment gives to a metavariable whose `toInt?` is `k`. -/
theorem integrationRec4_toInt?_val {I : Interp 𝕜} {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) :
    v = (k : 𝕜) := (I.toInt?_eq _ _).1 h

end

end OSR.Toolkit
