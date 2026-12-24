module

public import OSR.Toolkit.ArctanByParts
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions

@[expose] public section

/-!
# Integration by parts with `arctanh (c + d T(x))`, where `T` is `tan`, `cot`, `tanh`, or `coth`

`ExponentialRatio` says that `T = ε (y - σ)/(y + σ)` for `y = e^(2 a + 2 b x)` or `y = e^(2 i a + 2 i b x)`, over ℝ or ℂ.
`ExponentialRatio.fractions` writes `w'/(1 - w²)` for `w = c + d T` as a sum of two fractions in `y`, and `ExponentialRatio.fraction`
as one fraction where `(c - d ε)² = 1`.  This is the derivative of `arctanh w` and of `arctanh (1/w)`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

/-- `T = ε (y - σ)/(y + σ)` with `y' = k y`, near a point where `T` has a value. -/
structure ExponentialRatio (T y : 𝕜 → 𝕜) (ε σ k t : 𝕜) : Prop where
  deriv : HasDerivAt y (k * y t) t
  ne : y t + σ ≠ 0
  eq : ∀ v, T v = ε * ((y v - σ) * (y v + σ)⁻¹)
  sq : σ ^ 2 = 1

theorem ExpRatio.general {T y : ℂ → ℂ} {ε σ k t : ℂ} (R : ExpRatio T y ε σ k t) : ExponentialRatio T y ε σ k t :=
  ⟨R.deriv, R.ne, R.eq, R.sq⟩

/-- The derivatives of `arctanh w` and `arctanh (1/w)` are the same. -/
theorem hasDerivAt_arctanh_of (A : InvCalc I) {w : 𝕜 → 𝕜} {w' t : 𝕜} (hw : HasDerivAt w w' t) :
    (I.fnDefined .arctanh (w t) → 1 - w t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => I.fn .arctanh (w v)) (w' * (1 - w t ^ 2)⁻¹) t) ∧
    (w t ≠ 0 → I.fnDefined .arctanh (w t)⁻¹ →
      1 - w t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => I.fn .arctanh (w v)⁻¹) (w' * (1 - w t ^ 2)⁻¹) t) := by
  refine ⟨fun h => ⟨A.arctanh_ne _ h, ((A.arctanh _ h).comp t hw).congr_deriv (mul_comm _ _)⟩, fun w0 h => ?_⟩
  have h1 := A.arctanh_ne _ h
  have e : 1 - (w t)⁻¹ ^ 2 = -((1 - w t ^ 2) * (w t ^ 2)⁻¹) := by field_simp; ring
  have h2 : 1 - w t ^ 2 ≠ 0 := fun h => h1 (by rw [e, h]; ring)
  refine ⟨h2, ((A.arctanh _ h).comp t (hw.fun_inv w0)).congr_deriv ?_⟩
  rw [e]
  generalize 1 - w t ^ 2 = u at *
  field_simp

private theorem hasDerivAt_exp_line (F : FunCalc I) (a b t : 𝕜) :
    HasDerivAt (fun v => I.exp (a + b * v)) (b * I.exp (a + b * t)) t :=
  ((F.exp _).comp t (((hasDerivAt_id' t).const_mul b).const_add a)).congr_deriv (by ring)

private theorem exp_double (F : FunCalc I) (a b v : 𝕜) : I.exp (2 * a + 2 * b * v) = I.exp (a + b * v) ^ 2 := by
  rw [show 2 * a + 2 * b * v = (a + b * v) + (a + b * v) by ring, F.exp_add, sq]

private theorem two_ne (F : FunCalc I) : (2 : 𝕜) ≠ 0 := fun h => by simpa [h] using F.half

private theorem cancel_right {x y z : 𝕜} (h : z ≠ 0) : x * z * (y * z)⁻¹ = x * y⁻¹ := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_right _ _ h]

namespace ExponentialRatio

theorem tanh (F : FunCalc I) {a b t : 𝕜} (h : I.fn .cosh (a + b * t) ≠ 0) :
    ExponentialRatio (fun v => I.fn .tanh (a + b * v)) (fun v => I.exp (2 * a + 2 * b * v)) 1 1 (2 * b) t where
  deriv := hasDerivAt_exp_line F _ _ t
  ne := by
    have e := F.exp_ne (a + b * t)
    have two := two_ne F
    rw [F.cosh_exp] at h
    rw [exp_double F]
    generalize I.exp (a + b * t) = z at *
    exact fun h1 => h (by field_simp; linear_combination h1)
  eq v := by
    have e := F.exp_ne (a + b * v)
    have two := two_ne F
    rw [exp_double F, F.tanh_eq, F.sinh_exp, F.cosh_exp]
    generalize I.exp (a + b * v) = z at *
    rw [show (z - z⁻¹) * 2⁻¹ = (z ^ 2 - 1) * (2 * z)⁻¹ by field_simp, show (z + z⁻¹) * 2⁻¹ = (z ^ 2 + 1) * (2 * z)⁻¹ by field_simp,
      cancel_right (inv_ne_zero (mul_ne_zero two e)), one_mul]
  sq := one_pow 2

theorem coth (F : FunCalc I) {a b t : 𝕜} (h : I.fn .sinh (a + b * t) ≠ 0) :
    ExponentialRatio (fun v => I.fn .coth (a + b * v)) (fun v => I.exp (2 * a + 2 * b * v)) 1 (-1) (2 * b) t where
  deriv := hasDerivAt_exp_line F _ _ t
  ne := by
    have e := F.exp_ne (a + b * t)
    have two := two_ne F
    rw [F.sinh_exp] at h
    rw [exp_double F]
    generalize I.exp (a + b * t) = z at *
    exact fun h1 => h (by field_simp; linear_combination h1)
  eq v := by
    have e := F.exp_ne (a + b * v)
    have two := two_ne F
    rw [exp_double F, F.coth_eq, F.sinh_exp, F.cosh_exp]
    generalize I.exp (a + b * v) = z at *
    rw [show (z - z⁻¹) * 2⁻¹ = (z ^ 2 + -1) * (2 * z)⁻¹ by field_simp; ring,
      show (z + z⁻¹) * 2⁻¹ = (z ^ 2 - -1) * (2 * z)⁻¹ by field_simp; ring,
      cancel_right (inv_ne_zero (mul_ne_zero two e)), one_mul]
  sq := neg_one_sq

variable {T y : 𝕜 → 𝕜} {k c d ε σ t : 𝕜}

theorem hasDerivAt (R : ExponentialRatio T y ε σ k t) (c d : 𝕜) :
    HasDerivAt (fun v => c + d * T v) (2 * d * ε * σ * k * y t * ((y t + σ)⁻¹) ^ 2) t := by
  have h := R.ne
  rw [funext R.eq]
  refine ((((((R.deriv.sub_const σ).fun_mul ((R.deriv.add_const σ).fun_inv h))).const_mul ε).const_mul d).const_add c).congr_deriv ?_
  field_simp
  ring

private theorem factors (R : ExponentialRatio T y ε σ k t) :
    σ * (1 - (c - d * ε)) + (1 - (c + d * ε)) * y t = (y t + σ) * (1 - (c + d * T t)) ∧
      σ * (1 + (c - d * ε)) + (1 + (c + d * ε)) * y t = (y t + σ) * (1 + (c + d * T t)) := by
  have h := mul_inv_cancel₀ R.ne
  rw [R.eq]
  constructor
  · linear_combination d * ε * (y t - σ) * h
  · linear_combination -(d * ε * (y t - σ)) * h

/-- `w'/(1 - w²)` as a sum of two fractions.  The factor `j` is 1 or -1 in the rules. -/
theorem fractions (R : ExponentialRatio T y ε σ k t) (two : (2 : 𝕜) ≠ 0) (h1 : 1 - (c + d * T t) ^ 2 ≠ 0) {j κ p q r s : 𝕜}
    (hj : j ≠ 0) (hκ : κ = -(k * 2⁻¹)) (hp : p = j * (σ * (1 - (c - d * ε)))) (hq : q = j * (1 - (c + d * ε)))
    (hr : r = j * (σ * (1 + (c - d * ε)))) (hs : s = j * (1 + (c + d * ε))) :
    p + q * y t ≠ 0 ∧ r + s * y t ≠ 0 ∧ 2 * d * ε * σ * k * y t * ((y t + σ)⁻¹) ^ 2 * (1 - (c + d * T t) ^ 2)⁻¹ =
      κ * (q * (y t * (p + q * y t)⁻¹) - s * (y t * (r + s * y t)⁻¹)) := by
  obtain ⟨e1, e2⟩ := R.factors (c := c) (d := d)
  have h := R.ne
  have h2 : (1 - (c + d * T t)) * (1 + (c + d * T t)) ≠ 0 := fun h => h1 (by linear_combination h)
  have a := mul_ne_zero h (left_ne_zero_of_mul h2)
  have b := mul_ne_zero h (right_ne_zero_of_mul h2)
  have e3 : 1 - (c + d * T t) ^ 2 = (σ * (1 - (c - d * ε)) + (1 - (c + d * ε)) * y t) *
      (σ * (1 + (c - d * ε)) + (1 + (c + d * ε)) * y t) * ((y t + σ)⁻¹) ^ 2 := by
    rw [e1, e2]
    field_simp
    ring
  rw [← e1] at a
  rw [← e2] at b
  rw [e3, show p + q * y t = j * (σ * (1 - (c - d * ε)) + (1 - (c + d * ε)) * y t) by rw [hp, hq]; ring,
    show r + s * y t = j * (σ * (1 + (c - d * ε)) + (1 + (c + d * ε)) * y t) by rw [hr, hs]; ring, hκ, hq, hs]
  refine ⟨mul_ne_zero hj a, mul_ne_zero hj b, ?_⟩
  have e4 : (1 - (c + d * ε)) * (σ * (1 + (c - d * ε)) + (1 + (c + d * ε)) * y t) -
      (1 + (c + d * ε)) * (σ * (1 - (c - d * ε)) + (1 - (c + d * ε)) * y t) = -(4 * d * ε * σ) := by ring
  generalize σ * (1 - (c - d * ε)) + (1 - (c + d * ε)) * y t = A at *
  generalize σ * (1 + (c - d * ε)) + (1 + (c + d * ε)) * y t = B at *
  generalize 1 - (c + d * ε) = Q at *
  generalize 1 + (c + d * ε) = S at *
  field_simp
  linear_combination k * y t * e4

/-- `w'/(1 - w²)` as one fraction where `(c - d ε)² = 1`. -/
theorem fraction (R : ExponentialRatio T y ε σ k t) (two : (2 : 𝕜) ≠ 0) (h1 : 1 - (c + d * T t) ^ 2 ≠ 0) {κ p q : 𝕜}
    (hc : p ^ 2 = 1) (hκ : κ = -(k * 2⁻¹)) (hp : p = c - d * ε) (hq : q = σ * c) :
    p + q * y t ≠ 0 ∧ 2 * d * ε * σ * k * y t * ((y t + σ)⁻¹) ^ 2 * (1 - (c + d * T t) ^ 2)⁻¹ = κ * (p + q * y t)⁻¹ := by
  obtain ⟨e1, e2⟩ := R.factors (c := c) (d := d)
  have h := R.ne
  have e : (1 - (c + d * T t) ^ 2) * (y t + σ) ^ 2 = -(4 * d * ε * σ * y t) * (p + q * y t) := by
    rw [show (1 - (c + d * T t) ^ 2) * (y t + σ) ^ 2 = (y t + σ) * (1 - (c + d * T t)) * ((y t + σ) * (1 + (c + d * T t))) by ring,
      ← e1, ← e2, hq, ← hp, show c + d * ε = 2 * c - p by rw [hp]; ring, show 4 * d * ε = 4 * (c - p) by rw [hp]; ring]
    linear_combination (-(σ ^ 2) - y t ^ 2 - 2 * σ * y t) * hc + 4 * c * (c - p) * y t ^ 2 * R.sq
  have h2 := mul_ne_zero h1 (pow_ne_zero 2 h)
  rw [e] at h2
  refine ⟨right_ne_zero_of_mul h2, ?_⟩
  have h3 := right_ne_zero_of_mul h2
  have h4 := neg_ne_zero.1 (left_ne_zero_of_mul h2)
  rw [show 1 - (c + d * T t) ^ 2 = -(4 * d * ε * σ * y t) * (p + q * y t) * ((y t + σ)⁻¹) ^ 2 by rw [← e]; field_simp, hκ]
  generalize p + q * y t = A at *
  simp only [mul_ne_zero_iff] at h4
  obtain ⟨⟨⟨⟨four, d0⟩, e0⟩, s0⟩, y0⟩ := h4
  field_simp
  ring

end ExponentialRatio

/-- `b sec²(z)/(1 - tan²(z)) = b sec(2 z)`, and the derivative of `tan`. -/
theorem tan_secant (F : FunCalc I) {a b t : 𝕜} (h0 : I.cos (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.tan (a + b * v)) ((I.cos (a + b * t) ^ 2)⁻¹ * b) t ∧ (1 - I.tan (a + b * t) ^ 2 ≠ 0 →
      I.fnDefined .sec (2 * a + 2 * b * t) ∧
        (I.cos (a + b * t) ^ 2)⁻¹ * b * (1 - I.tan (a + b * t) ^ 2)⁻¹ = b * I.fn .sec (2 * a + 2 * b * t)) := by
  have hl : HasDerivAt (fun v => a + b * v) b t := by simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have q := F.sq (a + b * t)
  constructor
  · rw [show (fun v => I.tan (a + b * v)) = fun v => I.sin (a + b * v) * (I.cos (a + b * v))⁻¹ from funext fun v => F.tan_eq _]
    refine (((F.sin _).comp t hl).fun_mul (((F.cos _).comp t hl).fun_inv h0)).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    linear_combination b * q
  · intro h1
    have e2 : I.cos (2 * a + 2 * b * t) = I.cos (a + b * t) ^ 2 - I.sin (a + b * t) ^ 2 := by
      rw [show 2 * a + 2 * b * t = 2 * (a + b * t) by ring, F.cos_two]
      linear_combination -q
    have e1 : 1 - I.tan (a + b * t) ^ 2 = I.cos (2 * a + 2 * b * t) * (I.cos (a + b * t) ^ 2)⁻¹ := by
      rw [e2, F.tan_eq]
      field_simp
    rw [e1] at h1 ⊢
    have h2 := left_ne_zero_of_mul h1
    refine ⟨F.sec_of _ h2, ?_⟩
    rw [F.sec_eq]
    field_simp

/-- `-b csc²(z)/(1 - cot²(z)) = b sec(2 z)`, and the derivative of `cot`. -/
theorem cot_secant (F : FunCalc I) {a b t : 𝕜} (h0 : I.sin (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.sin (a + b * t) ^ 2)⁻¹ * b) t ∧ (1 - I.fn .cot (a + b * t) ^ 2 ≠ 0 →
      I.fnDefined .sec (2 * a + 2 * b * t) ∧
        -(I.sin (a + b * t) ^ 2)⁻¹ * b * (1 - I.fn .cot (a + b * t) ^ 2)⁻¹ = b * I.fn .sec (2 * a + 2 * b * t)) := by
  have hl : HasDerivAt (fun v => a + b * v) b t := by simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have q := F.sq (a + b * t)
  constructor
  · rw [show (fun v => I.fn .cot (a + b * v)) = fun v => I.cos (a + b * v) * (I.sin (a + b * v))⁻¹ from funext fun v => F.cot_eq _]
    refine (((F.cos _).comp t hl).fun_mul (((F.sin _).comp t hl).fun_inv h0)).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    linear_combination -b * q
  · intro h1
    have e2 : I.cos (2 * a + 2 * b * t) = I.cos (a + b * t) ^ 2 - I.sin (a + b * t) ^ 2 := by
      rw [show 2 * a + 2 * b * t = 2 * (a + b * t) by ring, F.cos_two]
      linear_combination -q
    have e1 : 1 - I.fn .cot (a + b * t) ^ 2 = -(I.cos (2 * a + 2 * b * t) * (I.sin (a + b * t) ^ 2)⁻¹) := by
      rw [e2, F.cot_eq]
      field_simp
      ring
    rw [e1] at h1 ⊢
    have h2 := left_ne_zero_of_mul (neg_ne_zero.1 h1)
    refine ⟨F.sec_of _ h2, ?_⟩
    rw [F.sec_eq]
    field_simp

end OSR.Toolkit
