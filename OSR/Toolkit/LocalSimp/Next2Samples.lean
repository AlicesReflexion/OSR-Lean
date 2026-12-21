module

public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "atSample" simpArgs (location)? : tactic
macro_rules
  | `(tactic| atSample [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem next2Samples_readTwo : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem readNegThree : intValue? (-3:ℝ) = some (-3:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem next2Samples_readOne : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem next2Samples_readNegOne : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
