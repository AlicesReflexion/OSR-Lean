module

public import OSR.HeadSemantics
public import OSR.Toolkit.SlopeIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# `SinIntegral`

`SinIntegral[z] = ∫₀^z sin t / t dt` (DLMF 6.2.9).

The function is entire, so it is defined everywhere, over ℝ and over ℂ, and has no branch cut.
Over ℂ the integral is taken along the segment from `0` to `z`; `complexSinIntegral_ofReal` says that
the complex function extends the real one.

Convention: Mathematica's `SinIntegral` (reference.wolfram.com/language/ref/SinIntegral.html).
Checked numerically with Wolfram Engine 15.0: `SinIntegral[z]` minus the formula above is below
`1e-12` at `z = 0.7, 2.3, 5, 1.2+0.8i, -0.9+1.4i, -1.1-0.6i, -3+0.2i`.
-/

namespace OSR.Heads

open OSR.Toolkit

/-- `∫₀^x sin t / t dt` over ℝ. -/
noncomputable def realSinIntegral (x : ℝ) : ℝ := realSlopeIntegral Real.sin x

/-- `∫₀^z sin t / t dt` over ℂ. -/
noncomputable def complexSinIntegral (z : ℂ) : ℂ := complexSlopeIntegral Complex.sin z

theorem hasDerivAt_realSinIntegral (x : ℝ) : HasDerivAt realSinIntegral (dslope Real.sin 0 x) x :=
  hasDerivAt_realSlopeIntegral Real.differentiable_sin x

theorem hasDerivAt_complexSinIntegral (z : ℂ) :
    HasDerivAt complexSinIntegral (dslope Complex.sin 0 z) z :=
  hasDerivAt_complexSlopeIntegral Complex.differentiable_sin z

/-- The complex function extends the real one. -/
theorem complexSinIntegral_ofReal (x : ℝ) : complexSinIntegral x = realSinIntegral x :=
  complexSlopeIntegral_ofReal (fun x => (Complex.ofReal_sin x).symm)
    (by simp [(Real.hasDerivAt_sin 0).deriv, (Complex.hasDerivAt_sin 0).deriv]) x

/-- RUBI's `SinIntegral[z]`. -/
noncomputable def sinIntegral : HeadSem where
  sym := ⟨"rubi1", "SinIntegral"⟩
  real := some (.point (fun xs => match xs with | [x] => realSinIntegral x | _ => 0)
    (fun xs => match xs with | [_] => True | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => complexSinIntegral z | _ => 0)
    (fun xs => match xs with | [_] => True | _ => False))

end OSR.Heads
