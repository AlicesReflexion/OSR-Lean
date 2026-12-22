module

public import OSR.HeadSemantics
public import OSR.Heads.Erf
public import OSR.ThirdParty.LeanDLMF.SegmentPrimitive
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# `Erfi`

`erfi z = 2/√π ∫₀^z exp (t²) dt = -i erf (i z)` (`complexErfi_eq`).

The function is entire, so it is defined everywhere, over ℝ and over ℂ, and has
no branch cut.  Over ℂ the integral is taken along the segment from `0` to `z`;
`complexErfi_ofReal` says that the complex function extends the real one.

Convention: Mathematica's `Erfi` (reference.wolfram.com/language/ref/Erfi.html, "erf(iz)/i").
Checked numerically with Wolfram Engine 15.0: `Erfi[z]` minus the formula above
is below `1e-8` at `z = 0.7, -1.3, 2.1, 1.2+0.8i, -0.9+1.4i, -1.1-0.6i`.
-/

namespace OSR.Heads

open OSR.ThirdParty.LeanDLMF

/-- The real imaginary error function `2/√π ∫₀^z exp (t²) dt`. -/
noncomputable def realErfi (x : ℝ) : ℝ := 2 / √Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)

/-- The complex imaginary error function `2/√π ∫₀^z exp (t²) dt`. -/
noncomputable def complexErfi (z : ℂ) : ℂ := 2 / (√Real.pi : ℝ) * primitive (fun t => Complex.exp (t ^ 2)) z

theorem hasDerivAt_realErfi (x : ℝ) : HasDerivAt realErfi (2 / √Real.pi * Real.exp (x ^ 2)) x := by
  have hc : Continuous fun t : ℝ => Real.exp (t ^ 2) := by fun_prop
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul _

theorem hasDerivAt_complexErfi (z : ℂ) : HasDerivAt complexErfi (2 / (√Real.pi : ℝ) * Complex.exp (z ^ 2)) z :=
  (hasDerivAt_primitive (f := fun t => Complex.exp (t ^ 2)) (by fun_prop) z).const_mul _

/-- The complex function extends the real one. -/
theorem complexErfi_ofReal (x : ℝ) : complexErfi x = realErfi x := by
  rw [complexErfi, primitive_ofReal, realErfi]
  push_cast [← intervalIntegral.integral_ofReal]
  rfl

/-- `erfi z = -i erf (i z)`, Mathematica's definition of `Erfi`. -/
theorem complexErfi_eq (z : ℂ) : complexErfi z = -Complex.I * complexErf (Complex.I * z) := by
  have h : ∀ t : ℝ, -((t : ℂ) * (Complex.I * z)) ^ 2 = ((t : ℂ) * z) ^ 2 := fun t => by
    linear_combination (-(t : ℂ) ^ 2 * z ^ 2) * Complex.I_sq
  simp only [complexErfi, complexErf, primitive, h]
  linear_combination (2 / (√Real.pi : ℝ) * z *
    ∫ t in (0 : ℝ)..1, Complex.exp (((t : ℂ) * z) ^ 2)) * Complex.I_sq

/-- RUBI's `Erfi[z]`. -/
noncomputable def erfi : HeadSem where
  sym := ⟨"rubi1", "Erfi"⟩
  real := some (.point (fun xs => match xs with | [z] => realErfi z | _ => 0)
    (fun xs => match xs with | [_] => True | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => complexErfi z | _ => 0)
    (fun xs => match xs with | [_] => True | _ => False))

end OSR.Heads
