module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Handoff.FinalInverseLocal
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.LocalSimp.FinalInverseScale
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.finalInverseScale_readTwo _root_.OSR.Toolkit.finalInverseScale_readPlus _root_.OSR.Toolkit.finalInverseScale_readMinusOne _root_.OSR.Toolkit.finalInverseScale_readMinus _root_.OSR.Toolkit.finalInverseScale_readDouble _root_.OSR.Toolkit.finalInverseScale_readCast
open OSR.Next2 OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

theorem doublePower (r : ℝ) (p : ℤ) (hr : r≠0) : r^(2*p+1) = (r^2)^p*r := by
  rw [zpow_add_one₀ hr, zpow_mul, zpow_ofNat]

end

end OSR.Toolkit
