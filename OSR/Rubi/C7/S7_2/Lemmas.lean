module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Calculus
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.IntegrationRec242
public import OSR.Toolkit.LocalSimp.Lp37InverseCosh
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.2: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2

section
attribute [local simp] _root_.OSR.Toolkit.lp37InverseCosh_readTwo _root_.OSR.Toolkit.lp37InverseCosh_readMinusOne
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem strictInterior {c t : ℝ} (h : ∀ᶠ v in 𝓝 t, 1 ≤ c*v) : 1 < c*t := by
  rcases h.self_of_nhds.lt_or_eq with hp | he
  · exact hp
  · have hmin : IsLocalMin (fun v : ℝ => c*v) t := by
      change ∀ᶠ v in 𝓝 t, c*t ≤ c*v
      simpa only [← he] using h
    have hc := hmin.hasDerivAt_eq_zero ((hasDerivAt_id t).const_mul c)
    simp only [mul_one] at hc
    simp [hc] at he

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- A neighbourhood on which `1 ≤ c z` puts `c w` in `(1, ∞)`. -/
theorem strict_Ici {c w : ℝ} (h : ∀ᶠ z in 𝓝 w, 1 ≤ c * z) : 1 < c * w := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h
  have h1 := hb (y := w + ε / 2) (by rw [Real.dist_eq, show w + ε / 2 - w = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
  have h2 := hb (y := w - ε / 2) (by rw [Real.dist_eq, show w - ε / 2 - w = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
  rcases lt_trichotomy c 0 with hc | hc | hc
  · nlinarith
  · subst hc; norm_num at h1
  · nlinarith

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec242_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

/-- A bound `1 ≤ c w` holding near `t` holds strictly at `t`. -/
theorem one_lt_of_eventually_mul {c t : ℝ} (h : ∀ᶠ w in 𝓝 t, 1 ≤ c * w) :
    1 < c * t := by
  have hc : c ≠ 0 := by
    intro h0
    have := h.self_of_nhds
    rw [h0, zero_mul] at this
    linarith
  have := Toolkit.integrationRec242_one_lt_of_eventually_lin (c := 0) (d := c) hc (by simpa using h)
  simpa using this

/-- `arcosh (c x)` has derivative `c / (sqrt(1 + c x) sqrt(-1 + c x))` where `1 < c x`. -/
theorem hasDerivAt_arcosh_mul {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.arcosh (c * w))
      (c * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have hA := (Real.hasDerivAt_arcosh (x := c * t) h).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [show (c * t) ^ 2 - 1 = (1 + c * t) * (-1 + c * t) by ring,
    Real.sqrt_mul (by linarith)]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec243_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

theorem pow_four (v : ℝ) : PowerExt.real.pow v 4 = v ^ 4 := by
  change v ^ (4 : ℝ) = v ^ 4
  rw [← Real.rpow_natCast]
  norm_num

theorem near_facts {v : ℝ} (h1 : 1 / 2 < v) (h2 : v < 2) :
    (0 < v ∧ 1 / 4 < v ^ 2 ∧ v ^ 2 < 4) ∧ 0 < v ^ 3 ∧ 1 / 16 < v ^ 4 ∧ v ^ 4 < 4 * v ^ 2 ∧
      0 < (v - 1 / 2) * (2 - v) := by
  have h0 : 0 < v := by linarith
  have h3 : 1 / 4 < v ^ 2 := by nlinarith
  have h4 : v ^ 2 < 4 := by nlinarith
  exact ⟨⟨h0, h3, h4⟩, by positivity, by nlinarith, by nlinarith,
    mul_pos (by linarith) (by linarith)⟩

end

end OSR.Rubi.S7_2
