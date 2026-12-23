module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.PolyLogArcs

@[expose] public section

/-!
# `(a + b arctan(c x))^p Li_s(u)` over ℂ

`i arctan(c x)` has the derivative of `arctanh(i c x)`, so `PolyLogCalc.arctanh_power` with `i c` and
`-i b` for `c` and `b` gives the derivative with `arctan(c x)` or `arctan(1/(c x))`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {I : Interp ℂ} {P : PowerExt I} {L : ℂ → ℂ → ℂ} {D : Set ℂ} {t : ℂ}

theorem I_mul_I_add_inv (z : ℂ) : Complex.I * (Complex.I + z)⁻¹ = (1 + -(Complex.I * z))⁻¹ := by
  rw [show Complex.I + z = Complex.I * (1 + -(Complex.I * z)) by linear_combination z * Complex.I_sq,
    mul_inv, mul_inv_cancel_left₀ Complex.I_ne_zero]

/-- The derivative of `arctan(c x)`. -/
theorem arctan_mul_deriv (A : ArctanCalc I) {c : ℂ} (h : I.arctanDefined (c * t)) :
    1 + c ^ 2 * t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => I.arctan (c * v)) (c * (1 + c ^ 2 * t ^ 2)⁻¹) t := by
  refine ⟨fun e => A.ne _ h (by linear_combination e), ?_⟩
  refine ((A.arctan _ h).comp t ((hasDerivAt_id' t).const_mul c)).congr_deriv ?_
  rw [mul_pow]; ring

/-- The derivative of `arctan(1/(c x))`. -/
theorem arctan_inv_mul_deriv (A : ArctanCalc I) {c : ℂ} (hc : c ≠ 0) (ht : t ≠ 0)
    (h : I.arctanDefined (t⁻¹ * c⁻¹)) : 1 + c ^ 2 * t ^ 2 ≠ 0 ∧
      HasDerivAt (fun v => I.arctan (v⁻¹ * c⁻¹)) (-(c * (1 + c ^ 2 * t ^ 2)⁻¹)) t := by
  have h0 := A.ne _ h
  have h1 : 1 + c ^ 2 * t ^ 2 ≠ 0 := fun e => h0 (by field_simp; linear_combination e)
  refine ⟨h1, ((A.arctan _ h).comp t ((hasDerivAt_inv ht).mul_const c⁻¹)).congr_deriv ?_⟩
  have h2 : 1 + (t⁻¹ * c⁻¹) ^ 2 = (1 + c ^ 2 * t ^ 2) * (t⁻¹ * c⁻¹) ^ 2 := by field_simp; ring
  rw [h2]
  field_simp

theorem not_eventually_mul_const {c : ℂ} (hc : c ≠ 0) : ¬∀ᶠ v in 𝓝 t, c * v = c * t := by
  intro h
  have h1 := ((hasDerivAt_id' t).const_mul c).unique
    ((hasDerivAt_const t (c * t)).congr_of_eventuallyEq h)
  exact hc (by simpa using h1)

/-- `1 + (c x)²` varies: the branch cut of `arctan(c x)`. -/
theorem varies_one_add_mul_sq {c : ℂ} (hc : c ≠ 0) : Varies t fun v => 1 + (c * v) ^ 2 :=
  .one_add_sq (.of_forall fun v => ((hasDerivAt_id' v).const_mul c).differentiableAt)
    (not_eventually_mul_const hc)

/-- `1 + (1/(c x))²` varies: the branch cut of `arctan(1/(c x))`. -/
theorem varies_one_add_mul_inv_sq {c : ℂ} (hc : c ≠ 0) (h : ∀ᶠ v in 𝓝 t, c * v ≠ 0) :
    Varies t fun v => 1 + (c * v)⁻¹ ^ 2 :=
  .one_add_inv_sq (.of_forall fun v => ((hasDerivAt_id' v).const_mul c).differentiableAt)
    (not_eventually_mul_const hc) h

/-- The derivative of `(a + b f)^p Li_{s+1}(w)`, where `f` is `arctan(c x)` or `-arctan(1/(c x))`. -/
theorem PolyLogCalc.arctan_power (pl : PolyLogCalc I L D) (K : PowerCalc I P) {w f : ℂ → ℂ}
    {a b c d e p s γ : ℂ} (hp : P.powDefined (a + b * f t) p) (hγ : γ ^ 2 = 1) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e = c ^ 2 * d)
    (hf : 1 + c ^ 2 * t ^ 2 ≠ 0 ∧ HasDerivAt f (c * (1 + c ^ 2 * t ^ 2)⁻¹) t)
    (hw : DifferentiableAt ℂ w t)
    (hs : ∀ᶠ v in 𝓝 t, 1 + γ * (Complex.I * c) * v ≠ 0 →
      w v ^ 2 = (1 + -(2 * (1 + γ * (Complex.I * c) * v)⁻¹)) ^ 2) (hL : w t ∈ D) :
    HasDerivAt (fun v => P.pow (a + b * f v) p * L (s + 1) (w v) *
        (Complex.I * (d⁻¹ * (c⁻¹ * 2⁻¹))))
      (Complex.I * (b * p * 2⁻¹ * (P.pow (a + b * f t) (p + -1) * L (s + 1) (w t) *
        (d + e * t ^ 2)⁻¹)) + γ * (P.pow (a + b * f t) p * L s (w t) * (d + e * t ^ 2)⁻¹)) t := by
  have h1 : ∀ z, a + -Complex.I * b * (Complex.I * z) = a + b * z := fun z => by
    linear_combination -(b * z) * Complex.I_sq
  have h2 : (Complex.I * c) ^ 2 * t ^ 2 - 1 ^ 2 = -(1 + c ^ 2 * t ^ 2) := by
    linear_combination c ^ 2 * t ^ 2 * Complex.I_sq
  have H := pl.arctanh_power (s := s) (b := -Complex.I * b) (f := fun v => Complex.I * f v)
    (c := Complex.I * c) (d := d) (e := e) (p := p) (a := a) K two_ne_zero (by rw [h1]; exact hp) hγ
    (mul_ne_zero Complex.I_ne_zero hc) hd (by linear_combination he + c ^ 2 * d * Complex.I_sq)
    ⟨by rw [h2]; exact neg_ne_zero.2 hf.1, (hf.2.const_mul Complex.I).congr_deriv (by
      rw [h2, inv_neg]; ring)⟩ hw hs hL
  simp only [h1] at H
  refine ((H.const_mul (-1)).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · simp only [mul_inv, Complex.inv_I]; ring
  · ring

end OSR.Toolkit
