module

public import OSR.IntegrationFindings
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

theorem split_eq {K : Type} [Field K] (a b w : K) (n : ℤ) (hw : w ≠ 0) :
    a + b * w ^ n = w ^ n * (b + a * (w ^ n)⁻¹) := by
  have e : w ^ n * (w ^ n)⁻¹ = 1 := mul_inv_cancel₀ (zpow_ne_zero n hw)
  linear_combination (-a) * e

end

end OSR.Toolkit
