module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem lp37Algebra_intM : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp37Algebra_intOne : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)

theorem lp37Algebra_intTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem intFour : intValue? (4:ℝ) = some 4 := (intValue?_eq _ _).2 (by norm_num)

theorem complexInv : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
