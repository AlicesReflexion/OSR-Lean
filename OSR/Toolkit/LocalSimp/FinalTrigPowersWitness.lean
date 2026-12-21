module

public import OSR.Handoff.FinalSubst
public import OSR.Handoff.NextInvSupport
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 OSR.NextInv Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem finalTrigPowersWitness_rd (z : ℤ) : intValue? (z:ℝ) = some z := (intValue?_eq _ _).2 rfl

theorem finalTrigPowersWitness_rdTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem finalTrigPowersWitness_rdNeg : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem rdOne : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)

theorem rdZero : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
