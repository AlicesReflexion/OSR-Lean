module

public import OSR.HeadSemantics
public import OSR.Toolkit.SlopeIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# `CosIntegral`

`CosIntegral[z] = γ + log z + ∫₀^z (cos t - 1) / t dt` (DLMF 6.2.13).

Over ℂ it is defined off the cut `(-∞, 0]` of the logarithm.  Over ℝ it is defined for `x > 0`, as
`Log` is: for `x < 0` Mathematica's value is not real (`CosIntegral[-x] = CosIntegral[x] + i π`).
`complexCosIntegral_ofReal` says that the complex function extends the real one.

Convention: Mathematica's `CosIntegral` (reference.wolfram.com/language/ref/CosIntegral.html).
Checked numerically with Wolfram Engine 15.0: `CosIntegral[z]` minus the formula above is below
`1e-12` at `z = 0.7, 2.3, 5, 1.2+0.8i, -0.9+1.4i, -1.1-0.6i, -3+0.2i`.
-/

namespace OSR.Heads

open OSR.Toolkit

/-- `γ + log x + ∫₀^x (cos t - 1) / t dt` over ℝ. -/
noncomputable def realCosIntegral (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log x + realSlopeIntegral Real.cos x

/-- `γ + log z + ∫₀^z (cos t - 1) / t dt` over ℂ. -/
noncomputable def complexCosIntegral (z : ℂ) : ℂ :=
  Real.eulerMascheroniConstant + Complex.log z + complexSlopeIntegral Complex.cos z

theorem hasDerivAt_realCosIntegral {x : ℝ} (hx : 0 < x) :
    HasDerivAt realCosIntegral (Real.cos x / x) x :=
  slope_log_deriv _ hx.ne' Real.cos_zero (Real.hasDerivAt_log hx.ne')
    (hasDerivAt_realSlopeIntegral Real.differentiable_cos x)

theorem hasDerivAt_complexCosIntegral {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt complexCosIntegral (Complex.cos z / z) z :=
  slope_log_deriv _ (Complex.slitPlane_ne_zero hz) Complex.cos_zero (Complex.hasDerivAt_log hz)
    (hasDerivAt_complexSlopeIntegral Complex.differentiable_cos z)

/-- The complex function extends the real one. -/
theorem complexCosIntegral_ofReal {x : ℝ} (hx : 0 < x) : complexCosIntegral x = realCosIntegral x := by
  rw [complexCosIntegral, realCosIntegral, complexSlopeIntegral_ofReal (g := Real.cos)
    (fun x => (Complex.ofReal_cos x).symm)
    (by simp [(Real.hasDerivAt_cos 0).deriv, (Complex.hasDerivAt_cos 0).deriv]) x]
  push_cast [Complex.ofReal_log hx.le]
  rfl

/-- RUBI's `CosIntegral[z]`. -/
noncomputable def cosIntegral : HeadSem where
  sym := ⟨"rubi1", "CosIntegral"⟩
  real := some (.point (fun xs => match xs with | [x] => realCosIntegral x | _ => 0)
    (fun xs => match xs with | [x] => 0 < x | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => complexCosIntegral z | _ => 0)
    (fun xs => match xs with | [z] => z ∈ Complex.slitPlane | _ => False))

end OSR.Heads
