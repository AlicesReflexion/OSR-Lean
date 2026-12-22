module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1_6.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_6

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule53_source_real : rule53_source.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand Interp.real
  intro env guards w hw
  have g := guards _ (show rule53_source.conditions[0]! ∈ rule53_source.conditions by simp [rule53_source])
  normalise [rule53_source,Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨n, hn⟩ := g
  normalise [rule53_source,Defined,eval,Interp.real, hn, Fn.csc, Fn.sec, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let u := Real.sin (env "d" + env "e" * w)
  let v := Real.cos (env "d" + env "e" * w)
  have hu : u ≠ 0 := hw.2.1
  have factor : b + a*u + c*v = u*(a + b*u⁻¹ + c*(v/u)) := by field_simp; ring
  change (n < 0 → b+a*u+c*v ≠ 0) ∧ u^n*(a+b*u⁻¹+c*(v/u))^n = (b+a*u+c*v)^n
  rw [factor, mul_zpow]
  exact ⟨fun h => mul_ne_zero hu (hw.2.2 h), rfl⟩

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

end OSR.Rubi.S4_1_6
