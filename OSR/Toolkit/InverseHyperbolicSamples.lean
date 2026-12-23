module

public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! Sample values for the rules with inverse hyperbolic sine and cosine, and what it means that a rule applies there. -/

namespace OSR.Rubi.S7_1_4

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_half_eq_none
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

def sample (m n e : ℤ) : String → ℝ
  | "m" => m | "n" => n | "p" => 0 | "e" => e | "e2" => -1 | _ => 1

def Admits (r : CRule) (ρ : String → ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds Interp.real ρ) ∧
  ∀ᶠ w in 𝓝 (2:ℝ), Defined Interp.real (Function.update ρ "x" w) r.body

end

end OSR.Rubi.S7_1_4
