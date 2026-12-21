module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A local minimum with value `0` has derivative `0`. -/
theorem deriv_of_min {q : ℝ → ℝ} {q' t : ℝ} (h : ∀ᶠ x in 𝓝 t, 0 ≤ q x)
    (h0 : q t = 0) (hq : HasDerivAt q q' t) : q' = 0 :=
  IsLocalMin.hasDerivAt_eq_zero (h.mono fun x hx => by rw [h0]; exact hx) hq

theorem quad_deriv (a b c t : ℝ) :
    HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
  refine ((((hasDerivAt_id t).const_mul b).const_add a).fun_add
    ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
  norm_num
  ring

theorem lin_deriv (f g t : ℝ) : HasDerivAt (fun v => f + g * v) g t :=
  (((hasDerivAt_id t).const_mul g).const_add f).congr_deriv (mul_one g)

theorem pow_succ_r {u : ℝ} (m : ℝ) (hu : u ≠ 0) :
    PowerExt.real.pow u (m + 1) = PowerExt.real.pow u m * u := by
  change u ^ (m + 1) = u ^ m * u
  exact Real.rpow_add_one hu m

end

end OSR.Toolkit
