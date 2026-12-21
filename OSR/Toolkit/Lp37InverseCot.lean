module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.SymDeriv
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

theorem artanhDeriv {x : ℝ} (hl : -1 < x) (hr : x < 1) :
    HasDerivAt Real.artanh (1 - x ^ 2)⁻¹ x := by
  have heq : (fun y => 1 / 2 * Real.log ((1 + y) / (1 - y))) =ᶠ[𝓝 x] Real.artanh := by
    filter_upwards [Ioo_mem_nhds hl hr] with y hy
    rw [Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩]
  have hp : 0 < 1 + x := by linarith
  have hq : 0 < 1 - x := by linarith
  have hd := ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) hq.ne'
  have hlog := (Real.hasDerivAt_log (div_pos hp hq).ne').comp x hd
  refine (((hlog.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq heq.symm).congr_deriv ?_)
  have hn : 1 - x ^ 2 ≠ 0 := by nlinarith
  simp only [id_eq]
  field_simp [hp.ne', hq.ne', hn]
  ring

end

end OSR.Toolkit
