module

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

theorem integrationRec7_toInt?_val {I : Interp 𝕜} {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) :
    v = (k : 𝕜) := (I.toInt?_eq _ _).1 h

theorem integrationRec7_toInt?_m1 (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec7_toInt?_2 (I : Interp 𝕜) : I.toInt? (2 : 𝕜) = some 2 :=
  (I.toInt?_eq _ _).2 (by simp)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- `d/dw log(c wⁿ) = n/t` where `c tⁿ > 0` (at `t = 0` this forces `n = 0`). -/
theorem hasDerivAt_log_monomial (c t : ℝ) (n : ℤ) (h : 0 < c * t ^ n) :
    HasDerivAt (fun w => Real.log (c * w ^ n)) ((n : ℝ) / t) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hn : n = 0 := by
      by_contra hn
      rw [zero_zpow n hn, mul_zero] at h
      exact lt_irrefl 0 h
    subst hn
    simpa using hasDerivAt_const (0 : ℝ) (Real.log c)
  · have hc : c ≠ 0 := by rintro rfl; simp at h
    have := ((hasDerivAt_zpow n t (Or.inl ht)).const_mul c).log h.ne'
    convert this using 1
    rw [zpow_sub_one₀ ht]
    field_simp

/-- `t (n/t) = n` where `c tⁿ > 0`. -/
theorem mul_div_of_log_monomial (c t : ℝ) (n : ℤ) (h : 0 < c * t ^ n) :
    t * ((n : ℝ) / t) = n := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hn : n = 0 := by
      by_contra hn
      rw [zero_zpow n hn, mul_zero] at h
      exact lt_irrefl 0 h
    simp [hn]
  · field_simp

theorem iv_val {v : ℝ} {k : ℤ} (h : intValue? v = some k) : v = (k : ℝ) :=
  (intValue?_eq _ _).1 h

end

end OSR.Toolkit
