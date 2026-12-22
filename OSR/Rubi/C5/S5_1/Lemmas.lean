module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.InverseFunctions
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rewrite
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 5.1: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1

section
open Filter Topology

theorem angleInterior (c t:ℝ) (h:∀ᶠ z in 𝓝 t, -1≤c*z ∧ c*z≤1) :
    -1<c*t ∧ c*t<1 := by
  by_cases hc:c=0
  · simp [hc]
  · exact OSR.SymDeriv.mem_Ioo_of_eventually_mul hc h

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

def coefficient : Expr → Expr
  | .app2 .mul k _ => k
  | e => e

theorem mem_Ioo_of_eventually_mul {c t : ℝ} (hc : c ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, -1 ≤ c * v ∧ c * v ≤ 1) : -1 < c * t ∧ c * t < 1 := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ c hc
  have hs : e ⁻¹' Set.Icc (-1) 1 ∈ 𝓝 t := by
    filter_upwards [h] with v hv
    exact hv
  have ht : t ∈ interior (e ⁻¹' Set.Icc (-1) 1) := mem_interior_iff_mem_nhds.2 hs
  rw [← e.preimage_interior, interior_Icc] at ht
  exact ht

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def sample (s : String) : ℝ := if s = "n" ∨ s = "a" ∨ s = "d" then 1 else 0

end

end OSR.Rubi.S5_1
