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
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff0 : Expr := .app2 .mul (.int (1)) (.pow (.pow (.var "a") (.var "m")) (.int (-1)))

def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff1 : Expr := .app2 .mul (.int (1)) (.pow (.pow (.var "b") (.var "m")) (.int (-1)))

def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff3 : Expr := .app2 .mul (.int (1)) (.pow (.pow (.var "b") (.int (2))) (.int (-1)))

def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff4 : Expr := .pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.pow (.var "d") (.int (-1)))) (.var "m")

def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff5 : Expr := .pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int (2)))) (.pow (.var "c") (.int (-1)))) (.var "q")

def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff6 : Expr := .pow (.app2 .mul (.var "e") (.pow (.var "g") (.int (-1)))) (.var "m")

end

end OSR.Toolkit
