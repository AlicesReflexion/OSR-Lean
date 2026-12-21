module

public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem lp38Algebra_readCast (k : ℤ) : intValue? (k:ℂ)=some k := (intValue?_eq _ _).2 rfl

theorem lp38Algebra_readNext (k : ℤ) : intValue? ((k:ℂ)+1)=some (k+1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

end OSR.Toolkit
