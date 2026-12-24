module

public import OSR.Toolkit.FactorSlope
public import OSR.Toolkit.LogAbs

@[expose] public section

/-! # Locally constant products of powers, from the logarithmic derivatives of the bases

`SlopeAt f l t` says that `f` is not 0 at `t` and has the logarithmic derivative `l` there.  The bases may have absolute values,
as in the forms of rules over ℝ (`SlopeAt.abs`). -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `U^p/Z^r` is locally constant. -/
theorem Laws.deriv_ratio (L : Laws I P) {U Z : 𝕜 → 𝕜} {b c p r t : 𝕜} (hU : SlopeAt U b t) (hZ : SlopeAt Z c t)
    (dU : P.powDefined (U t) p) (dZ : P.powDefined (Z t) r) (h : p * b = r * c) :
    HasDerivAt (fun v => P.pow (U v) p * (P.pow (Z v) r)⁻¹) 0 t :=
  ((hU.pow L dU).mul (hZ.pow L dZ).inv).deriv_zero (by linear_combination h)

/-- `X^q U^p/Z^r` is locally constant. -/
theorem Laws.deriv_mul_ratio (L : Laws I P) {X U Z : 𝕜 → 𝕜} {a b c p q r t : 𝕜} (hX : SlopeAt X a t) (hU : SlopeAt U b t)
    (hZ : SlopeAt Z c t) (dX : P.powDefined (X t) q) (dU : P.powDefined (U t) p) (dZ : P.powDefined (Z t) r)
    (h : q * a + p * b = r * c) :
    HasDerivAt (fun v => P.pow (X v) q * P.pow (U v) p * (P.pow (Z v) r)⁻¹) 0 t :=
  (((hX.pow L dX).mul (hU.pow L dU)).mul (hZ.pow L dZ).inv).deriv_zero (by linear_combination h)

/-- `U^p/(X^q Z^r)` is locally constant. -/
theorem Laws.deriv_ratio_mul (L : Laws I P) {X U Z : 𝕜 → 𝕜} {a b c p q r t : 𝕜} (hX : SlopeAt X a t) (hU : SlopeAt U b t)
    (hZ : SlopeAt Z c t) (dX : P.powDefined (X t) q) (dU : P.powDefined (U t) p) (dZ : P.powDefined (Z t) r)
    (h : p * b = q * a + r * c) :
    HasDerivAt (fun v => P.pow (U v) p * (P.pow (X v) q * P.pow (Z v) r)⁻¹) 0 t :=
  ((hU.pow L dU).mul ((hX.pow L dX).mul (hZ.pow L dZ)).inv).deriv_zero (by linear_combination h)

/-- `|f|` has the logarithmic derivative of `f`. -/
theorem SlopeAt.abs (E : Ext ℝ) {f : ℝ → ℝ} {l t : ℝ} (h : SlopeAt f l t) :
    SlopeAt (fun v => (Interp.real.withExt E).fn .abs (f v)) l t := by
  refine ⟨abs_ne_zero.2 h.1, ((hasDerivAt_abs h.1).comp t h.2).congr_deriv ?_⟩
  change _ = |f t| * l
  rw [← mul_assoc, sign_mul_self]

end OSR.Toolkit
