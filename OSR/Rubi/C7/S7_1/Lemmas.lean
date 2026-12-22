module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.1: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_1

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- With `e = c^2 d` and `d ≥ 0`, `sqrt(d + e x^2) = sqrt d sqrt(1 + c^2 x^2)`. -/
theorem sqrt_factor {c d e : ℝ} (hrel : e = c ^ 2 * d) (hd : 0 ≤ d) (w : ℝ) :
    Real.sqrt (d + e * w ^ 2) = Real.sqrt d * Real.sqrt (1 + c ^ 2 * w ^ 2) := by
  rw [← Real.sqrt_mul hd, hrel]
  congr 1
  ring

end

end OSR.Rubi.S7_1
