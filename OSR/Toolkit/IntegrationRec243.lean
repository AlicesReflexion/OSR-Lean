module

public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- A bound `1 ≤ c + d w` holding near `t` holds strictly at `t` when `d ≠ 0`. -/
theorem integrationRec243_one_lt_of_eventually_lin {c d t : ℝ} (hd : d ≠ 0)
    (h : ∀ᶠ w in 𝓝 t, 1 ≤ c + d * w) : 1 < c + d * t := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have h1 := hball (y := t + ε / 2) (by
      rw [Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
    nlinarith
  · have h1 := hball (y := t - ε / 2) (by
      rw [Real.dist_eq, show t - ε / 2 - t = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith)
    nlinarith

end

end OSR.Toolkit
