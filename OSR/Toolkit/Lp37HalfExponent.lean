module

public import OSR.Calculus
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR.IntegrationNum1 OSR OSR.Calculus Filter Topology

def env (m n p d : ℤ) : String → ℝ
  | "m" => m | "n" => n | "p" => p | "d" => d | "e" => -d | "a" => 2 | _ => 1

/-- The preconditions hold and the original input is defined throughout (0,1). -/
def lp37HalfExponent_Admits (r : CRule) (ρ : String → ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds Interp.real ρ) ∧
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, Defined Interp.real (Function.update ρ "x" t) r.body

end

section
open OSR.IntegrationNum1 OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem lp37HalfExponent_oddHalf (u : ℝ) (k : ℤ) (hu : 2*u = 2*(k:ℝ)+1) : intValue? u = none := by
  cases hv : intValue? u with
  | none => rfl
  | some j =>
    have he : 2*j = 2*k+1 := by exact_mod_cast (show 2*(j:ℝ) = 2*(k:ℝ)+1 by simpa [(intValue?_eq _ _).1 hv] using hu)
    omega

end

end OSR.Toolkit
