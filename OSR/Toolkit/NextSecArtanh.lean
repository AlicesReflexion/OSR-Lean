module

public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem sin_bounds {x : ℝ} (hc : Real.cos x ≠ 0) :
    -1 < Real.sin x ∧ Real.sin x < 1 := by
  have h := Real.sin_sq_add_cos_sq x
  have hp := sq_pos_of_ne_zero hc
  constructor <;> nlinarith

end

end OSR.Toolkit
