module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem sourceHyperbolicPoles_readTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem sourceHyperbolicPoles_readNegOne : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
