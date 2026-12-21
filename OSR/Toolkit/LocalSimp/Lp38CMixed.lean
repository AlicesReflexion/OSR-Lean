module

public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem lp38CMixed_readZero : intValue? (0:ℂ)=some 0 := (intValue?_eq _ _).2 (by norm_num)

theorem lp38CMixed_readTwo : intValue? (2:ℂ)=some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem lp38CMixed_readM1 : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
