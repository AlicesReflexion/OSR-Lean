module

public import OSR.Handoff.ReauthRealDerivatives
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem next2HyperWitness_oddHalf (u : ℝ) (k : ℤ) (hu : 2*u = 2*(k:ℝ)+1) : intValue? u = none := by
  cases hv : intValue? u with
  | none => rfl
  | some j =>
    have he : 2*j = 2*k+1 := by exact_mod_cast (show 2*(j:ℝ) = 2*(k:ℝ)+1 by simpa [(intValue?_eq _ _).1 hv] using hu)
    omega

theorem ivN3 : intValue? (-3:ℝ) = some (-3:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem ivN2 : intValue? (-2:ℝ) = some (-2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem ivN1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem next2HyperWitness_iv0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem next2HyperWitness_iv1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem next2HyperWitness_iv2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem next2HyperWitness_iv3 : intValue? (3:ℝ) = some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem next2HyperWitness_readHalf : intValue? (1/2:ℝ) = none := next2HyperWitness_oddHalf _ 0 (by norm_num)

theorem next2HyperWitness_readNegHalf : intValue? (-(1/2:ℝ)) = none := next2HyperWitness_oddHalf _ (-1) (by norm_num)

end

end OSR.Toolkit
