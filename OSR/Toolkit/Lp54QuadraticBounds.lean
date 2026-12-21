module

public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem lp54QuadraticBounds_iv (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).mpr rfl

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def lp54QuadraticBounds_sample (a p : ℝ) (s : String) : ℝ :=
  if s="p" then p else if s="a" then a else if s="b" then 1 else 0

def lp54QuadraticBounds_Active (r : CRule) := ∃ env : String → ℝ, (∀ g∈r.conditions,g.Holds .real env) ∧
  (∀ᶠ v in 𝓝 (1:ℝ), Defined Interp.real (Function.update env "x" v) r.body) ∧
  eval Interp.real (Function.update env "x" 1) r.body ≠ 0

end

end OSR.Toolkit
