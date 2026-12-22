module

public import OSR.HeadSemantics
public import OSR.Toolkit.SlopeIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# `CoshIntegral`

`CoshIntegral[z] = γ + log z + ∫₀^z (cosh t - 1) / t dt` (DLMF 6.2.16).

Over ℂ it is defined off the cut `(-∞, 0]` of the logarithm.  Over ℝ it is defined for `x > 0`, as
`Log` is: for `x < 0` Mathematica's value is not real (`CoshIntegral[-x] = CoshIntegral[x] + i π`).
`complexCoshIntegral_ofReal` says that the complex function extends the real one.

Convention: Mathematica's `CoshIntegral` (reference.wolfram.com/language/ref/CoshIntegral.html).
Checked numerically with Wolfram Engine 15.0: `CoshIntegral[z]` minus the formula above is below
`1e-12` at `z = 0.7, 2.3, 5, 1.2+0.8i, -0.9+1.4i, -1.1-0.6i, -3+0.2i`.
-/

namespace OSR.Heads

open OSR.Toolkit

/-- `γ + log x + ∫₀^x (cosh t - 1) / t dt` over ℝ. -/
noncomputable def realCoshIntegral (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log x + realSlopeIntegral Real.cosh x

/-- `γ + log z + ∫₀^z (cosh t - 1) / t dt` over ℂ. -/
noncomputable def complexCoshIntegral (z : ℂ) : ℂ :=
  Real.eulerMascheroniConstant + Complex.log z + complexSlopeIntegral Complex.cosh z

theorem hasDerivAt_realCoshIntegral {x : ℝ} (hx : 0 < x) :
    HasDerivAt realCoshIntegral (Real.cosh x / x) x :=
  slope_log_deriv _ hx.ne' Real.cosh_zero (Real.hasDerivAt_log hx.ne')
    (hasDerivAt_realSlopeIntegral Real.differentiable_cosh x)

theorem hasDerivAt_complexCoshIntegral {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt complexCoshIntegral (Complex.cosh z / z) z :=
  slope_log_deriv _ (Complex.slitPlane_ne_zero hz) Complex.cosh_zero (Complex.hasDerivAt_log hz)
    (hasDerivAt_complexSlopeIntegral Complex.differentiable_cosh z)

/-- The complex function extends the real one. -/
theorem complexCoshIntegral_ofReal {x : ℝ} (hx : 0 < x) : complexCoshIntegral x = realCoshIntegral x := by
  rw [complexCoshIntegral, realCoshIntegral, complexSlopeIntegral_ofReal (g := Real.cosh)
    (fun x => (Complex.ofReal_cosh x).symm)
    (by simp [(Real.hasDerivAt_cosh 0).deriv, (Complex.hasDerivAt_cosh 0).deriv]) x]
  push_cast [Complex.ofReal_log hx.le]
  rfl

/-- RUBI's `CoshIntegral[z]`. -/
noncomputable def coshIntegral : HeadSem where
  sym := ⟨"rubi1", "CoshIntegral"⟩
  real := some (.point (fun xs => match xs with | [x] => realCoshIntegral x | _ => 0)
    (fun xs => match xs with | [x] => 0 < x | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => complexCoshIntegral z | _ => 0)
    (fun xs => match xs with | [z] => z ∈ Complex.slitPlane | _ => False))

end OSR.Heads
