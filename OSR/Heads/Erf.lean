module

public import OSR.HeadSemantics
public import OSR.ThirdParty.LeanDLMF.SegmentPrimitive
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# `Erf`

`erf z = 2/√π ∫₀^z exp (-t²) dt`.

The function is entire, so it is defined everywhere, over ℝ and over ℂ, and has
no branch cut.  Over ℂ the integral is taken along the segment from `0` to `z`;
`complexErf_ofReal` says that the complex function extends the real one.

Convention: Mathematica's `Erf` (reference.wolfram.com/language/ref/Erf.html; DLMF 7.2.1).
Checked numerically with Wolfram Engine 15.0: `Erf[z]` minus the formula above
is below `1e-8` at `z = 0.7, -1.3, 2.1, 1.2+0.8i, -0.9+1.4i, -1.1-0.6i`.
-/

namespace OSR.Heads

open OSR.ThirdParty.LeanDLMF

/-- The real error function `2/√π ∫₀^z exp (-t²) dt`. -/
noncomputable def realErf (x : ℝ) : ℝ := 2 / √Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

/-- The complex error function `2/√π ∫₀^z exp (-t²) dt`. -/
noncomputable def complexErf (z : ℂ) : ℂ := 2 / (√Real.pi : ℝ) * primitive (fun t => Complex.exp (-t ^ 2)) z

theorem hasDerivAt_realErf (x : ℝ) : HasDerivAt realErf (2 / √Real.pi * Real.exp (-x ^ 2)) x := by
  have hc : Continuous fun t : ℝ => Real.exp (-t ^ 2) := by fun_prop
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul _

theorem hasDerivAt_complexErf (z : ℂ) : HasDerivAt complexErf (2 / (√Real.pi : ℝ) * Complex.exp (-z ^ 2)) z :=
  (hasDerivAt_primitive (f := fun t => Complex.exp (-t ^ 2)) (by fun_prop) z).const_mul _

/-- The complex function extends the real one. -/
theorem complexErf_ofReal (x : ℝ) : complexErf x = realErf x := by
  rw [complexErf, primitive_ofReal, realErf]
  push_cast [← intervalIntegral.integral_ofReal]
  rfl

/-- RUBI's `Erf[z]`. -/
noncomputable def erf : HeadSem where
  sym := ⟨"rubi1", "Erf"⟩
  real := some (.point (fun xs => match xs with | [z] => realErf z | _ => 0)
    (fun xs => match xs with | [_] => True | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => complexErf z | _ => 0)
    (fun xs => match xs with | [_] => True | _ => False))

end OSR.Heads
