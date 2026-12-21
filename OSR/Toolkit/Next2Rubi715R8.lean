module

public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.ReauthRealDerivatives
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.LocalSimp.Next2Rubi715R8
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.next2Rubi715R8_readTwo _root_.OSR.Toolkit.next2Rubi715R8_readPlus _root_.OSR.Toolkit.next2Rubi715R8_readMinusOne _root_.OSR.Toolkit.next2Rubi715R8_readMinus _root_.OSR.Toolkit.next2Rubi715R8_readCast
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

def _root_.OSR.Handoff.Next2Rubi715R8.Helpers.sample (k : String) : ℝ := if k="m" then -1 else 1

end

end OSR.Toolkit
