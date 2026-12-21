module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Handoff.Lp49AlgebraKernels
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

def _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient : Expr :=
  .app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))

def _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio : Expr :=
  .pow (.app2 .mul (.var "e") (.pow (.var "g") (.int (-1)))) (.var "m")

end

end OSR.Toolkit
