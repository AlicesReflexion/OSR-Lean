module

public import OSR.HeadSemantics
public import OSR.ThirdParty.LeanDLMF.SegmentPrimitive
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# `FresnelC`

`C(z) = ∫₀^z cos (π t² / 2) dt`, with the factor `π/2` inside (DLMF 7.2.7 and 7.2.8, not the
unnormalized `∫ cos t²`).

The function is entire, so it is defined everywhere, over ℝ and over ℂ, and has
no branch cut.  Over ℂ the integral is taken along the segment from `0` to `z`;
`complexFresnelC_ofReal` says that the complex function extends the real one.

Convention: Mathematica's `FresnelC` (reference.wolfram.com/language/ref/FresnelC.html).
Checked numerically with Wolfram Engine 15.0: `FresnelC[z]` minus the formula above
is below `1e-8` at `z = 0.7, -1.3, 2.1, 1.2+0.8i, -0.9+1.4i, -1.1-0.6i`.
-/

namespace OSR.Heads

open OSR.ThirdParty.LeanDLMF

/-- The real Fresnel integral `∫₀^z cos (π t² / 2) dt`. -/
noncomputable def realFresnelC (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.cos (Real.pi * t ^ 2 / 2)

/-- The complex Fresnel integral `∫₀^z cos (π t² / 2) dt`. -/
noncomputable def complexFresnelC (z : ℂ) : ℂ := primitive (fun t => Complex.cos (Real.pi * t ^ 2 / 2)) z

theorem hasDerivAt_realFresnelC (x : ℝ) : HasDerivAt realFresnelC (Real.cos (Real.pi * x ^ 2 / 2)) x := by
  have hc : Continuous fun t : ℝ => Real.cos (Real.pi * t ^ 2 / 2) := by fun_prop
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem hasDerivAt_complexFresnelC (z : ℂ) : HasDerivAt complexFresnelC (Complex.cos (Real.pi * z ^ 2 / 2)) z :=
  hasDerivAt_primitive (f := fun t => Complex.cos (Real.pi * t ^ 2 / 2)) (by fun_prop) z

/-- The complex function extends the real one. -/
theorem complexFresnelC_ofReal (x : ℝ) : complexFresnelC x = realFresnelC x := by
  rw [complexFresnelC, primitive_ofReal, realFresnelC]
  push_cast [← intervalIntegral.integral_ofReal]
  rfl

/-- RUBI's `FresnelC[z]`. -/
noncomputable def fresnelC : HeadSem where
  sym := ⟨"rubi1", "FresnelC"⟩
  real := some (.point (fun xs => match xs with | [z] => realFresnelC z | _ => 0)
    (fun xs => match xs with | [_] => True | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => complexFresnelC z | _ => 0)
    (fun xs => match xs with | [_] => True | _ => False))

end OSR.Heads
