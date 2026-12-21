module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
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
local macro "finishCoefficient" : tactic =>
  `(tactic| simp only [mul_inv_rev] <;> ring_nf <;> simp)

theorem lp37InverseScale_readTwo : intValue? (2:ℝ) = some 2 :=
  (intValue?_eq _ _).mpr (by norm_num)

theorem lp37InverseScale_readMinusOne : intValue? (-1:ℝ) = some (-1) :=
  (intValue?_eq _ _).mpr (by norm_num)

end

end OSR.Toolkit
