module

public import OSR.Heads.ExpIntegralEi

@[expose] public section

/-!
# `LogIntegral`

`LogIntegral[z] = ExpIntegralEi[log z]` (DLMF 6.2.8), an antiderivative of `1 / log z`.

Over ℂ it is defined off the cut `(-∞, 1]`: off the cut of `log z`, and with `log z` off the cut of
`ExpIntegralEi`.  Over ℝ it is defined for `x > 0`, `x ≠ 1`, as the principal value `PV ∫₀^x dt / log t`;
for `x < 0` Mathematica's value is not real.

Convention: Mathematica's `LogIntegral` (reference.wolfram.com/language/ref/LogIntegral.html).
Checked numerically with Wolfram Engine 15.0: `LogIntegral[z]` minus the formula above is below
`1e-12` at `z = 1.7, 3, 0.5+0.1i, -2+0.3i, 0.2-0.7i, -4-i`, and over ℝ at `x = 0.2, 0.8, 1.5, 4`.
-/

namespace OSR.Heads

/-- `Ei (log x)` over ℝ. -/
noncomputable def realLogIntegral (x : ℝ) : ℝ := realExpIntegralEi (Real.log x)

/-- `Ei (log z)` over ℂ. -/
noncomputable def complexLogIntegral (z : ℂ) : ℂ := complexExpIntegralEi (Complex.log z)

theorem hasDerivAt_realLogIntegral {x : ℝ} (hx : 0 < x) (h1 : x ≠ 1) :
    HasDerivAt realLogIntegral (Real.log x)⁻¹ x := by
  have h := Real.log_ne_zero_of_pos_of_ne_one hx h1
  refine ((hasDerivAt_realExpIntegralEi h).comp x (Real.hasDerivAt_log hx.ne')).congr_deriv ?_
  rw [Real.exp_log hx]
  field_simp

theorem hasDerivAt_complexLogIntegral {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (h1 : Complex.log z ∈ Complex.slitPlane) :
    HasDerivAt complexLogIntegral (Complex.log z)⁻¹ z := by
  have h := Complex.slitPlane_ne_zero h1
  have h0 := Complex.slitPlane_ne_zero hz
  refine ((hasDerivAt_complexExpIntegralEi h1).comp z (Complex.hasDerivAt_log hz)).congr_deriv ?_
  rw [Complex.exp_log h0]
  field_simp

/-- The complex function extends the real one for `x > 1`. -/
theorem complexLogIntegral_ofReal {x : ℝ} (hx : 1 < x) :
    complexLogIntegral x = realLogIntegral x := by
  rw [complexLogIntegral, realLogIntegral, ← Complex.ofReal_log (by linarith),
    complexExpIntegralEi_ofReal (Real.log_pos hx)]

/-- RUBI's `LogIntegral[z]`. -/
noncomputable def logIntegral : HeadSem where
  sym := ⟨"rubi1", "LogIntegral"⟩
  real := some (.point (fun xs => match xs with | [x] => realLogIntegral x | _ => 0)
    (fun xs => match xs with | [x] => 0 < x ∧ x ≠ 1 | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => complexLogIntegral z | _ => 0)
    (fun xs => match xs with
      | [z] => z ∈ Complex.slitPlane ∧ Complex.log z ∈ Complex.slitPlane | _ => False))

end OSR.Heads
