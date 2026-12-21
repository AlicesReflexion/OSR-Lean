module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Calculus
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec117
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec117_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec117_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : ℝ)‖ := by
  intro n hn; rw [Int.norm_cast_real, Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hn

theorem complex_hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : ℂ)‖ := by
  intro n hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Int.norm_cast_real, Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hn

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S2_3.rule36 _root_.OSR.Rubi.S2_3.rule37
  _root_.OSR.Rubi.S2_3.rule12_listRule11
  _root_.OSR.Rubi.S2_3.rule27_listRule23 _root_.OSR.Rubi.S2_3.rule28_listRule24 _root_.OSR.Rubi.S2_3.rule30
  _root_.OSR.Rubi.S2_3.rule39 _root_.OSR.Rubi.S2_3.rule41 _root_.OSR.Rubi.S2_3.rule65
  _root_.OSR.Rubi.S2_3.rule83
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_expo (F : ℝ) (h : Interp.real.lt 0 F) : Interp.real.lnDefined F ∧
    ∀ p, PowerExt.real.powDefined F p ∧ HasDerivAt (fun q => PowerExt.real.pow F q)
      (PowerExt.real.pow F p * Interp.real.ln F) p :=
  have h' : 0 < F := h
  ⟨h', fun p => ⟨Or.inl h', (Real.hasStrictDerivAt_const_rpow h' p).hasDerivAt⟩⟩

theorem complex_expo (F : ℂ) (h : Interp.complex.lt 0 F) :
    Interp.complex.lnDefined F ∧
    ∀ p, PowerExt.complex.powDefined F p ∧ HasDerivAt (fun q => PowerExt.complex.pow F q)
      (PowerExt.complex.pow F p * Interp.complex.ln F) p := by
  obtain ⟨-, -, h⟩ := h
  have hs : F ∈ Complex.slitPlane := Or.inl (by simpa using h)
  have h0 := Complex.slitPlane_ne_zero hs
  exact ⟨h0, fun p => ⟨Or.inl hs, (Complex.hasStrictDerivAt_const_cpow (Or.inl h0)).hasDerivAt⟩⟩

/-- If `F^(q v)` is defined near `t`, either `F^p` is defined for every `p`, or `q` takes
integer values near `t` and is constant there. -/
theorem real_rigid (F : ℝ) (q : ℝ → ℝ) (t : ℝ) (hq : ContinuousAt q t)
    (h : ∀ᶠ v in 𝓝 t, PowerExt.real.powDefined F (q v)) :
    (Interp.real.lnDefined F ∧ ∀ p, PowerExt.real.powDefined F p) ∨ ∀ᶠ v in 𝓝 t, q v = q t := by
  by_cases hF : 0 < F
  · exact Or.inl ⟨hF, fun p => Or.inl hF⟩
  have hi : ∀ᶠ v in 𝓝 t, ∃ k : ℤ, q v = k := h.mono fun v hv => (hv.resolve_left hF).2
  obtain ⟨k₀, h0⟩ := hi.self_of_nhds
  refine Or.inr ?_
  filter_upwards [hi, hq.eventually (Metric.ball_mem_nhds (q t) one_pos)] with v ⟨k, hk⟩ hb
  change dist (q v) (q t) < 1 at hb
  rw [hk, h0, Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at hb
  have hb' : |k - k₀| < 1 := by exact_mod_cast hb
  rw [hk, h0, sub_eq_zero.1 (Int.abs_lt_one_iff.1 hb')]

theorem complex_rigid (F : ℂ) (q : ℂ → ℂ) (t : ℂ) (hq : ContinuousAt q t)
    (h : ∀ᶠ v in 𝓝 t, PowerExt.complex.powDefined F (q v)) :
    (Interp.complex.lnDefined F ∧ ∀ p, PowerExt.complex.powDefined F p) ∨
      ∀ᶠ v in 𝓝 t, q v = q t := by
  by_cases hF : F ∈ Complex.slitPlane
  · exact Or.inl ⟨Complex.slitPlane_ne_zero hF, fun p => Or.inl hF⟩
  have hi : ∀ᶠ v in 𝓝 t, ∃ k : ℤ, q v = k := h.mono fun v hv => (hv.resolve_left hF).2
  obtain ⟨k₀, h0⟩ := hi.self_of_nhds
  refine Or.inr ?_
  filter_upwards [hi, hq.eventually (Metric.ball_mem_nhds (q t) one_pos)] with v ⟨k, hk⟩ hb
  change dist (q v) (q t) < 1 at hb
  rw [hk, h0, Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast,
    ← Int.cast_abs] at hb
  have hb' : |k - k₀| < 1 := by exact_mod_cast hb
  rw [hk, h0, sub_eq_zero.1 (Int.abs_lt_one_iff.1 hb')]

theorem real_laws (F : ℝ) : (Interp.real.lnDefined F →
    F ≠ 0 ∧ (∀ p, PowerExt.real.pow F p ≠ 0) ∧
    (∀ (s : ℝ) (k : ℤ), PowerExt.real.pow F (s * k) = PowerExt.real.pow F s ^ k) ∧
    ∀ G, Interp.real.lnDefined G → ∀ p q r, q * Interp.real.ln G = r * Interp.real.ln F →
      PowerExt.real.pow G (p + q) = PowerExt.real.pow G p * PowerExt.real.pow F r) ∧
    ∀ p, PowerExt.real.powDefined F p → PowerExt.real.powDefined F (-p) := by
  refine ⟨fun h => ?_, fun p h => h.imp id fun ⟨h0, k, hk⟩ => ⟨h0, -k, by rw [hk]; push_cast; rfl⟩⟩
  have h' : 0 < F := h
  refine ⟨h'.ne', fun p => (Real.rpow_pos_of_pos h' p).ne', fun s k => ?_, fun G hG p q r e => ?_⟩
  · change F ^ (s * k) = (F ^ s) ^ k
    rw [Real.rpow_mul h'.le, Real.rpow_intCast]
  · have hG' : 0 < G := hG
    have e' : q * Real.log G = r * Real.log F := e
    change G ^ (p + q) = G ^ p * F ^ r
    rw [Real.rpow_def_of_pos hG', Real.rpow_def_of_pos hG', Real.rpow_def_of_pos h',
      ← Real.exp_add]
    congr 1
    linear_combination e'

theorem complex_laws (F : ℂ) : (Interp.complex.lnDefined F →
    F ≠ 0 ∧ (∀ p, PowerExt.complex.pow F p ≠ 0) ∧
    (∀ (s : ℂ) (k : ℤ), PowerExt.complex.pow F (s * k) = PowerExt.complex.pow F s ^ k) ∧
    ∀ G, Interp.complex.lnDefined G → ∀ p q r,
      q * Interp.complex.ln G = r * Interp.complex.ln F →
        PowerExt.complex.pow G (p + q) = PowerExt.complex.pow G p * PowerExt.complex.pow F r) ∧
    ∀ p, PowerExt.complex.powDefined F p → PowerExt.complex.powDefined F (-p) := by
  refine ⟨fun h => ?_, fun p h => h.imp id fun ⟨h0, k, hk⟩ => ⟨h0, -k, by rw [hk]; push_cast; rfl⟩⟩
  have h' : F ≠ 0 := h
  refine ⟨h', fun p => ?_, fun s k => ?_, fun G hG p q r e => ?_⟩
  · change F ^ p ≠ 0
    rw [Complex.cpow_def_of_ne_zero h']
    exact Complex.exp_ne_zero _
  · change F ^ (s * k) = (F ^ s) ^ k
    rw [Complex.cpow_def_of_ne_zero h', Complex.cpow_def_of_ne_zero h', ← Complex.exp_int_mul]
    congr 1
    ring
  · have hG' : G ≠ 0 := hG
    have e' : q * Complex.log G = r * Complex.log F := e
    change G ^ (p + q) = G ^ p * F ^ r
    rw [Complex.cpow_def_of_ne_zero hG', Complex.cpow_def_of_ne_zero hG',
      Complex.cpow_def_of_ne_zero h', ← Complex.exp_add]
    congr 1
    linear_combination e'

end

end OSR.Rubi.S2_3
