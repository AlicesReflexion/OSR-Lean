module

public import OSR.Handoff.BinomialOpen
public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.ReauthRealDerivatives
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.NextInv OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem next2Rubi712R5_readCast (k : ℤ) : intValue? (k : ℝ) = some k :=
  (intValue?_eq _ _).2 rfl

theorem next2Rubi712R5_readTwo : intValue? (2 : ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)

theorem next2Rubi712R5_readMinusOne : intValue? (-1 : ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

theorem next2Rubi712R5_readPlus (k : ℤ) : intValue? ((k : ℝ) + 1) = some (k + 1) :=
  (intValue?_eq _ _).2 (by push_cast; rfl)

theorem next2Rubi712R5_readMinus (k : ℤ) : intValue? ((k : ℝ) + -1) = some (k - 1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

end OSR.Toolkit
