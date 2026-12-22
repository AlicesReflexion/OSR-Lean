module

public import OSR.HeadSemantics
public import OSR.Toolkit.SlopeIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# `SinhIntegral`

`SinhIntegral[z] = ∫₀^z sinh t / t dt` (DLMF 6.2.15).

The function is entire, so it is defined everywhere, over ℝ and over ℂ, and has no branch cut.
Over ℂ the integral is taken along the segment from `0` to `z`; `complexSinhIntegral_ofReal` says that
the complex function extends the real one.

Convention: Mathematica's `SinhIntegral` (reference.wolfram.com/language/ref/SinhIntegral.html).
Checked numerically with Wolfram Engine 15.0: `SinhIntegral[z]` minus the formula above is below
`1e-12` at `z = 0.7, 2.3, 5, 1.2+0.8i, -0.9+1.4i, -1.1-0.6i, -3+0.2i`.
-/

namespace OSR.Heads

open OSR.Toolkit

/-- `∫₀^x sinh t / t dt` over ℝ. -/
noncomputable def realSinhIntegral (x : ℝ) : ℝ := realSlopeIntegral Real.sinh x

/-- `∫₀^z sinh t / t dt` over ℂ. -/
noncomputable def complexSinhIntegral (z : ℂ) : ℂ := complexSlopeIntegral Complex.sinh z

theorem hasDerivAt_realSinhIntegral (x : ℝ) : HasDerivAt realSinhIntegral (dslope Real.sinh 0 x) x :=
  hasDerivAt_realSlopeIntegral Real.differentiable_sinh x

theorem hasDerivAt_complexSinhIntegral (z : ℂ) :
    HasDerivAt complexSinhIntegral (dslope Complex.sinh 0 z) z :=
  hasDerivAt_complexSlopeIntegral Complex.differentiable_sinh z

/-- The complex function extends the real one. -/
theorem complexSinhIntegral_ofReal (x : ℝ) : complexSinhIntegral x = realSinhIntegral x :=
  complexSlopeIntegral_ofReal (fun x => (Complex.ofReal_sinh x).symm)
    (by simp [(Real.hasDerivAt_sinh 0).deriv, (Complex.hasDerivAt_sinh 0).deriv]) x

/-- RUBI's `SinhIntegral[z]`. -/
noncomputable def sinhIntegral : HeadSem where
  sym := ⟨"rubi1", "SinhIntegral"⟩
  real := some (.point (fun xs => match xs with | [x] => realSinhIntegral x | _ => 0)
    (fun xs => match xs with | [_] => True | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => complexSinhIntegral z | _ => 0)
    (fun xs => match xs with | [_] => True | _ => False))

end OSR.Heads
