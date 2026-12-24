module

public import OSR.Toolkit.LogarithmParts
public import OSR.Toolkit.LogarithmRatios

@[expose] public section

/-!
# Integration by parts with the logarithm of a linear function

The rules write an integral with `ln (c (d + e x) ^ n)` as `ln y S - ∫ ln y S'`, where `y` is linear. The function
`l` is the logarithm, or `ln |·|` over ℝ.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `a + b ln (c (d + e x) ^ n)`. -/
theorem deriv_add_ln_linear (K : PowerCalc I P) (L : LogCalc I) (a b : 𝕜) {c d e n t : 𝕜}
    (hu : P.powDefined (d + e * t) n) (hl : I.lnDefined (c * P.pow (d + e * t) n)) :
    HasDerivAt (fun x => a + b * I.ln (c * P.pow (d + e * x) n)) (b * (n * (e * (d + e * t)⁻¹))) t :=
  ((deriv_ln_of_logDeriv L (logDeriv_const_mul c
    (logDeriv_pow K (logDeriv_linear (K.ne_zero _ _ hu)) hu)) hl).const_mul b).const_add a

/-- `e (f + g x)/k`. -/
theorem logDeriv_scaled {e f g k t : 𝕜} (h : f + g * t ≠ 0) :
    HasDerivAt (fun v => e * (f + g * v) * k⁻¹) (e * (f + g * t) * k⁻¹ * (g * (f + g * t)⁻¹)) t :=
  ((logDeriv_const_mul e (logDeriv_linear h)).mul_const k⁻¹).congr_deriv (by ring)

/-- `ln (y) S/g - C Φ/g`, where the remaining integral `Φ` of `ln (y) w` cancels the derivative `C w` of `S`. -/
theorem deriv_ln_over_parts {l Y S Φ : 𝕜 → 𝕜} {C g r w t : 𝕜} (hg : g ≠ 0) (hy : Y t ≠ 0)
    (hl : HasDerivAt l (Y t)⁻¹ (Y t)) (hY : HasDerivAt Y (Y t * (g * r)) t) (hS : HasDerivAt S (C * w) t)
    (hΦ : HasDerivAt Φ (l (Y t) * w) t) :
    HasDerivAt (fun v => l (Y v) * S v * g⁻¹ + -(C * g⁻¹ * Φ v)) (S t * r) t := by
  refine ((((hl.comp t hY).fun_mul hS).mul_const g⁻¹).fun_add (hΦ.const_mul (C * g⁻¹)).fun_neg).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

/-- `e (f + g x)/k` varies. -/
theorem varies_scaled {e f g k t : ℂ} (he : e ≠ 0) (hg : g ≠ 0) (hk : k ≠ 0) :
    Varies t fun v => e * (f + g * v) * k⁻¹ := by
  simpa only [mul_comm] using
    ((((Varies.var t).const_mul hg).const_add f).const_mul he).const_mul (inv_ne_zero hk)

end OSR.Toolkit
