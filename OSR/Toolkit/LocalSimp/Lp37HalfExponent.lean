module

public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.Lp37HalfExponent
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR.IntegrationNum1 OSR OSR.Calculus Filter Topology

theorem read_zero : intValue? (0 : ℝ)=some (0 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem read_one : intValue? (1 : ℝ)=some (1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem lp37HalfExponent_read_two : intValue? (2 : ℝ)=some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem read_negOne : intValue? (-1 : ℝ)=some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem read_negTwo : intValue? (-2 : ℝ)=some (-2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem read_negThree : intValue? (-3 : ℝ)=some (-3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR.IntegrationNum1 OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem lp37HalfExponent_readHalf : intValue? (1/2:ℝ) = none := lp37HalfExponent_oddHalf _ 0 (by norm_num)

theorem lp37HalfExponent_readNegHalf : intValue? (-(1/2:ℝ)) = none := lp37HalfExponent_oddHalf _ (-1) (by norm_num)

end

end OSR.Toolkit
