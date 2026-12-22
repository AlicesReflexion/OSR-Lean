module

public import OSR.ThirdParty.LeanDLMF.SegmentPrimitive
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-!
# `∫₀^z (f t - f 0) / t dt`

For an entire `f` the integrand extends to an entire function (`dslope f 0`), so the integral is
entire.  With `f = sin, sinh` it is the sine and hyperbolic sine integral; with `f = cos, cosh, exp`
it is `Ci`, `Chi`, and `Ei` without their logarithm `γ + log z` (DLMF 6.2).
-/

namespace OSR.Toolkit

open OSR.ThirdParty.LeanDLMF

/-- `∫₀^x (f t - f 0) / t dt` over ℝ. -/
noncomputable def realSlopeIntegral (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, dslope f 0 t

/-- `∫₀^z (f t - f 0) / t dt` over ℂ, along the segment from `0` to `z`. -/
noncomputable def complexSlopeIntegral (f : ℂ → ℂ) (z : ℂ) : ℂ := primitive (dslope f 0) z

theorem hasDerivAt_realSlopeIntegral {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    HasDerivAt (realSlopeIntegral f) (dslope f 0 x) x := by
  have hc : Continuous (dslope f 0) := continuous_iff_continuousAt.2 fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · exact continuousAt_dslope_same.2 (hf 0)
    · exact (continuousAt_dslope_of_ne hy).2 (hf y).continuousAt
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem hasDerivAt_complexSlopeIntegral {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasDerivAt (complexSlopeIntegral f) (dslope f 0 z) z :=
  hasDerivAt_primitive (differentiableOn_univ.1
    ((Complex.differentiableOn_dslope Filter.univ_mem).2 hf.differentiableOn)) z

theorem dslope_zero_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜] (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    dslope f 0 x = (f x - f 0) / x := by
  rw [dslope_of_ne f hx, slope_def_field, sub_zero]

/-- `log` and a slope integral: the derivative of `c + log z + ∫₀^z (f t - 1) / t dt`. -/
theorem slope_log_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f L G : 𝕜 → 𝕜} {x : 𝕜} (c : 𝕜)
    (hx : x ≠ 0) (h0 : f 0 = 1) (hL : HasDerivAt L x⁻¹ x) (hG : HasDerivAt G (dslope f 0 x) x) :
    HasDerivAt (fun y => c + L y + G y) (f x / x) x := by
  refine ((hL.const_add c).fun_add hG).congr_deriv ?_
  rw [dslope_zero_eq f hx, h0]
  field_simp
  ring

/-- The complex integral extends the real one. -/
theorem complexSlopeIntegral_ofReal {f : ℂ → ℂ} {g : ℝ → ℝ} (h : ∀ x : ℝ, f x = g x)
    (hd : deriv f 0 = (deriv g 0 : ℝ)) (x : ℝ) :
    complexSlopeIntegral f x = realSlopeIntegral g x := by
  rw [complexSlopeIntegral, primitive_ofReal, realSlopeIntegral,
    ← intervalIntegral.integral_ofReal]
  congr 1
  ext t
  rcases eq_or_ne t 0 with rfl | ht
  · simp [dslope_same, hd]
  · rw [dslope_zero_eq f (Complex.ofReal_ne_zero.2 ht), dslope_zero_eq g ht, h, ← Complex.ofReal_zero,
      h]
    push_cast
    rfl

end OSR.Toolkit
