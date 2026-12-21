module

public import OSR.IntegrationFindings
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

/-- An affine function that takes integer values on a neighbourhood is constant. -/
theorem int_valued_const {a b c t : ℝ}
    (h : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (c * (a + b * w)) = some k) : c * b = 0 := by
  by_contra hcb
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h
  have hpos : 0 < |c * b| := abs_pos.2 hcb
  set δ := min (ε / 2) (1 / (2 * |c * b|)) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδc : |c * b| * δ ≤ 1 / 2 := by
    have := min_le_right (ε / 2) (1 / (2 * |c * b|))
    calc |c * b| * δ ≤ |c * b| * (1 / (2 * |c * b|)) := by gcongr
      _ = 1 / 2 := by field_simp
  obtain ⟨k1, hk1⟩ := hb (y := t) (by simp [hε])
  obtain ⟨k2, hk2⟩ := hb (y := t + δ) (by
    rw [Real.dist_eq, show t + δ - t = δ by ring, abs_of_pos hδpos]; exact hδε)
  rw [intValue?_eq] at hk1 hk2
  have hdiff : ((k2 - k1 : ℤ) : ℝ) = c * b * δ := by push_cast; rw [← hk1, ← hk2]; ring
  have habs : |((k2 - k1 : ℤ) : ℝ)| < 1 := by
    rw [hdiff, abs_mul, abs_of_pos hδpos]; linarith
  have hk : k2 - k1 = 0 := by
    have : |k2 - k1| < 1 := by exact_mod_cast habs
    exact Int.abs_lt_one_iff.1 this
  rw [hk] at hdiff
  push_cast at hdiff
  have : c * b * δ ≠ 0 := mul_ne_zero hcb hδpos.ne'
  exact this hdiff.symm

end

end OSR.Toolkit
