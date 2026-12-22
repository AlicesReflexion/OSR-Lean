module

public import OSR.HeadSemantics
public import OSR.Toolkit.SlopeIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# `ExpIntegralEi`

`ExpIntegralEi[z] = γ + log z + ∫₀^z (eᵗ - 1) / t dt`, an antiderivative of `eᶻ / z`.

Over ℂ it is defined off the cut `(-∞, 0]` of the logarithm.  Over ℝ it is defined for `x ≠ 0`, with
`log |x|`: this is the principal value `-PV ∫_{-x}^∞ e⁻ᵗ / t dt` (DLMF 6.2.5), and also
Mathematica's value on the cut, which is real.  `complexExpIntegralEi_ofReal` says that the complex
function extends the real one for `x > 0`; for `x < 0` its limits from above and below the cut are
the real value plus and minus `i π`.

Convention: Mathematica's `ExpIntegralEi` (reference.wolfram.com/language/ref/ExpIntegralEi.html).
Checked numerically with Wolfram Engine 15.0: `ExpIntegralEi[z]` minus the formula above is below
`1e-12` at `z = 0.7, 2.3, 5, 1.2+0.8i, -0.9+1.4i, -1.1-0.6i, -3+0.2i`, and over ℝ at
`x = -0.4, -1.3, -3, 0.4, 2`.
-/

namespace OSR.Heads

open OSR.Toolkit

/-- `γ + log |x| + ∫₀^x (eᵗ - 1) / t dt` over ℝ.  (`Real.log x` is `log |x|`.) -/
noncomputable def realExpIntegralEi (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log x + realSlopeIntegral Real.exp x

/-- `γ + log z + ∫₀^z (eᵗ - 1) / t dt` over ℂ. -/
noncomputable def complexExpIntegralEi (z : ℂ) : ℂ :=
  Real.eulerMascheroniConstant + Complex.log z + complexSlopeIntegral Complex.exp z

theorem hasDerivAt_realExpIntegralEi {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt realExpIntegralEi (Real.exp x / x) x :=
  slope_log_deriv _ hx Real.exp_zero (Real.hasDerivAt_log hx)
    (hasDerivAt_realSlopeIntegral Real.differentiable_exp x)

theorem hasDerivAt_complexExpIntegralEi {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt complexExpIntegralEi (Complex.exp z / z) z :=
  slope_log_deriv _ (Complex.slitPlane_ne_zero hz) Complex.exp_zero (Complex.hasDerivAt_log hz)
    (hasDerivAt_complexSlopeIntegral Complex.differentiable_exp z)

/-- The complex function extends the real one on the positive axis. -/
theorem complexExpIntegralEi_ofReal {x : ℝ} (hx : 0 < x) :
    complexExpIntegralEi x = realExpIntegralEi x := by
  rw [complexExpIntegralEi, realExpIntegralEi, complexSlopeIntegral_ofReal (g := Real.exp)
    (fun x => (Complex.ofReal_exp x).symm)
    (by simp [(Real.hasDerivAt_exp 0).deriv, (Complex.hasDerivAt_exp 0).deriv]) x]
  push_cast [Complex.ofReal_log hx.le]
  rfl

/-- RUBI's `ExpIntegralEi[z]`. -/
noncomputable def expIntegralEi : HeadSem where
  sym := ⟨"rubi1", "ExpIntegralEi"⟩
  real := some (.point (fun xs => match xs with | [x] => realExpIntegralEi x | _ => 0)
    (fun xs => match xs with | [x] => x ≠ 0 | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => complexExpIntegralEi z | _ => 0)
    (fun xs => match xs with | [z] => z ∈ Complex.slitPlane | _ => False))

end OSR.Heads
