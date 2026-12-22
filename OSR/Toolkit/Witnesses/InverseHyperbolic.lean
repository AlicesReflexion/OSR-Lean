module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! Checks of rules (inverse hyperbolic): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def param (m n : ℤ) : String → ℝ
  | "m" => m | "n" => n | _ => 1

end

end OSR.Toolkit
