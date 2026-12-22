module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import OSR.Interp

@[expose] public section
noncomputable section

/-! Strict derivatives of real functions used by the symbolic derivative. -/

namespace OSR.RealDerivatives

section
open Filter Topology Set

theorem arsinh_strict (x : ℝ) :
    HasStrictDerivAt Real.arsinh (Real.sqrt (1 + x ^ 2))⁻¹ x :=
  Real.hasStrictDerivAt_arsinh x

theorem arcosh_strict {x : ℝ} (hx : 1 < x) :
    HasStrictDerivAt Real.arcosh (Real.sqrt (x ^ 2 - 1))⁻¹ x :=
  Real.hasStrictDerivAt_arcosh hx

theorem artanh_strict {x : ℝ} (hl : -1 < x) (hr : x < 1) :
    HasStrictDerivAt Real.artanh (1 - x ^ 2)⁻¹ x := by
  have heq : (fun y => 1 / 2 * Real.log ((1 + y) / (1 - y))) =ᶠ[𝓝 x] Real.artanh := by
    filter_upwards [Ioo_mem_nhds hl hr] with y hy
    rw [Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩]
  have hp : 0 < 1 + x := by linarith
  have hq : 0 < 1 - x := by linarith
  have hd := ((hasStrictDerivAt_id x).const_add 1).div ((hasStrictDerivAt_id x).const_sub 1) hq.ne'
  have hlog := (Real.hasStrictDerivAt_log (div_pos hp hq).ne').comp x hd
  refine (((hlog.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq heq).congr_deriv ?_)
  have hn : 1 - x ^ 2 ≠ 0 := by nlinarith
  simp only [id_eq]
  field_simp [hp.ne', hq.ne', hn]
  ring

end

end OSR.RealDerivatives
