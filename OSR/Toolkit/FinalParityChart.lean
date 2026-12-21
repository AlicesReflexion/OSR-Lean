module

public import OSR.Handoff.FinalSubst
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FinalSubst Filter Topology
open OSR.IntegrationNum1
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem proj (X C : ℝ) (hc : C≠0) (h : X^2+C^2=1) :
    1+(X/C)^2=(C^2)⁻¹ := by field_simp [hc]; linear_combination h

end

end OSR.Toolkit
