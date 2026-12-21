module

public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem sourceIsotropic_readTwo : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem sourceIsotropic_readNegOne : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem sourceIsotropic_readNegTwo : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
