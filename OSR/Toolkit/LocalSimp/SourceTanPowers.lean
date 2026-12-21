module

public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.RecLin
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem sourceTanPowers_readTwoComplex : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem sourceTanPowers_readNegOneComplex : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem sourceTanPowers_readTwoReal : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem sourceTanPowers_readNegOneReal : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
