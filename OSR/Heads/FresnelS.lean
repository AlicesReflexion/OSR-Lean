module

public import OSR.HeadSemantics
public import OSR.ThirdParty.LeanDLMF.SegmentPrimitive
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# `FresnelS`

`S(z) = ∫₀^z sin (π t² / 2) dt`, with the factor `π/2` inside (DLMF 7.2.7 and 7.2.8, not the
unnormalized `∫ sin t²`).

The function is entire, so it is defined everywhere, over ℝ and over ℂ, and has
no branch cut.  Over ℂ the integral is taken along the segment from `0` to `z`;
`complexFresnelS_ofReal` says that the complex function extends the real one.

Convention: Mathematica's `FresnelS` (reference.wolfram.com/language/ref/FresnelS.html).
Checked numerically with Wolfram Engine 15.0: `FresnelS[z]` minus the formula above
is below `1e-8` at `z = 0.7, -1.3, 2.1, 1.2+0.8i, -0.9+1.4i, -1.1-0.6i`.
-/

namespace OSR.Heads

open OSR.ThirdParty.LeanDLMF

/-- The real Fresnel integral `∫₀^z sin (π t² / 2) dt`. -/
noncomputable def realFresnelS (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.sin (Real.pi * t ^ 2 / 2)

/-- The complex Fresnel integral `∫₀^z sin (π t² / 2) dt`. -/
noncomputable def complexFresnelS (z : ℂ) : ℂ := primitive (fun t => Complex.sin (Real.pi * t ^ 2 / 2)) z

theorem hasDerivAt_realFresnelS (x : ℝ) : HasDerivAt realFresnelS (Real.sin (Real.pi * x ^ 2 / 2)) x := by
  have hc : Continuous fun t : ℝ => Real.sin (Real.pi * t ^ 2 / 2) := by fun_prop
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem hasDerivAt_complexFresnelS (z : ℂ) : HasDerivAt complexFresnelS (Complex.sin (Real.pi * z ^ 2 / 2)) z :=
  hasDerivAt_primitive (f := fun t => Complex.sin (Real.pi * t ^ 2 / 2)) (by fun_prop) z

/-- The complex function extends the real one. -/
theorem complexFresnelS_ofReal (x : ℝ) : complexFresnelS x = realFresnelS x := by
  rw [complexFresnelS, primitive_ofReal, realFresnelS]
  push_cast [← intervalIntegral.integral_ofReal]
  rfl

/-- RUBI's `FresnelS[z]`. -/
noncomputable def fresnelS : HeadSem where
  sym := ⟨"rubi1", "FresnelS"⟩
  real := some (.point (fun xs => match xs with | [z] => realFresnelS z | _ => 0)
    (fun xs => match xs with | [_] => True | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => complexFresnelS z | _ => 0)
    (fun xs => match xs with | [_] => True | _ => False))

end OSR.Heads
