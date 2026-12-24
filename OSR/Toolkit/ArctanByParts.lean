module

public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section

/-!
# Integration by parts with `arctan (c + d T(x))`, where `T` is `tan`, `cot`, `tanh`, or `coth`

With `y = e^(k x + l)` each of these four functions is `ε (y - σ)/(y + σ)` for constants `ε` and `σ = ±1`.
`ExpRatio` says this for `y = e^(2 a + 2 b x)` or `y = e^(2 i a + 2 i b x)`.  `ExpRatio.arctan` gives the derivative of
`arctan (c + d T)` as a sum of two fractions in `y`, and `ExpRatio.arctan_one` gives it as one fraction where `(c - d ε)² = -1`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem tanh_eq_exp_ratio (z : ℂ) : Complex.tanh z = 1 * ((Complex.exp (2 * z) - 1) * (Complex.exp (2 * z) + 1)⁻¹) ∧
    (Complex.cosh z ≠ 0 → Complex.exp (2 * z) + 1 ≠ 0) := by
  have h := Complex.exp_ne_zero z
  have e : Complex.exp (2 * z) = Complex.exp z ^ 2 := by rw [two_mul, Complex.exp_add, sq]
  have c : Complex.exp (2 * z) + 1 = 2 * Complex.exp z * Complex.cosh z := by
    rw [e, Complex.cosh, Complex.exp_neg]
    field_simp
  have s : Complex.exp (2 * z) - 1 = 2 * Complex.exp z * Complex.sinh z := by
    rw [e, Complex.sinh, Complex.exp_neg]
    field_simp
  refine ⟨?_, fun k => by rw [c]; exact mul_ne_zero (mul_ne_zero two_ne_zero h) k⟩
  rw [c, s, Complex.tanh_eq_sinh_div_cosh, mul_inv, div_eq_mul_inv]
  field_simp

theorem coth_eq_exp_ratio (z : ℂ) : FnC.coth z = 1 * ((Complex.exp (2 * z) - -1) * (Complex.exp (2 * z) + -1)⁻¹) ∧
    (Complex.sinh z ≠ 0 → Complex.exp (2 * z) + -1 ≠ 0) := by
  have h := Complex.exp_ne_zero z
  have e : Complex.exp (2 * z) = Complex.exp z ^ 2 := by rw [two_mul, Complex.exp_add, sq]
  have c : Complex.exp (2 * z) - -1 = 2 * Complex.exp z * Complex.cosh z := by
    rw [e, Complex.cosh, Complex.exp_neg]
    field_simp
    ring
  have s : Complex.exp (2 * z) + -1 = 2 * Complex.exp z * Complex.sinh z := by
    rw [e, Complex.sinh, Complex.exp_neg]
    field_simp
    ring
  refine ⟨?_, fun k => by rw [s]; exact mul_ne_zero (mul_ne_zero two_ne_zero h) k⟩
  rw [c, s, show FnC.coth z = Complex.cosh z * (Complex.sinh z)⁻¹ by simp [FnC.coth, div_eq_mul_inv], mul_inv]
  field_simp

theorem tan_exp (z : ℂ) : Complex.tan z = -Complex.I * ((Complex.exp (2 * (z * Complex.I)) - 1) *
    (Complex.exp (2 * (z * Complex.I)) + 1)⁻¹) ∧ (Complex.cos z ≠ 0 → Complex.exp (2 * (z * Complex.I)) + 1 ≠ 0) := by
  obtain ⟨h1, h2⟩ := tanh_eq_exp_ratio (z * Complex.I)
  rw [Complex.cosh_mul_I] at h2
  rw [one_mul, Complex.tanh_mul_I] at h1
  exact ⟨by rw [← h1]; linear_combination Complex.tan z * Complex.I_sq, h2⟩

theorem cot_exp (z : ℂ) : Complex.cot z = Complex.I * ((Complex.exp (2 * (z * Complex.I)) - -1) *
    (Complex.exp (2 * (z * Complex.I)) + -1)⁻¹) ∧ (Complex.sin z ≠ 0 → Complex.exp (2 * (z * Complex.I)) + -1 ≠ 0) := by
  obtain ⟨h1, h2⟩ := coth_eq_exp_ratio (z * Complex.I)
  rw [Complex.sinh_mul_I] at h2
  refine ⟨?_, fun h => h2 (mul_ne_zero h Complex.I_ne_zero)⟩
  rw [one_mul] at h1
  rw [← h1, show FnC.coth (z * Complex.I) = Complex.cosh (z * Complex.I) * (Complex.sinh (z * Complex.I))⁻¹ by
    simp [FnC.coth, div_eq_mul_inv], Complex.cosh_mul_I, Complex.sinh_mul_I, mul_inv, Complex.inv_I, Complex.cot, div_eq_mul_inv]
  linear_combination Complex.cos z * (Complex.sin z)⁻¹ * Complex.I_sq

variable {y w : ℂ → ℂ} {k c d ε σ t : ℂ}

/-- The derivative of `w = c + d ε (y - σ)/(y + σ)` for `y' = k y`. -/
theorem hasDerivAt_exp_ratio (hy : HasDerivAt y (k * y t) t) (h : y t + σ ≠ 0)
    (hw : ∀ v, w v = c + d * (ε * ((y v - σ) * (y v + σ)⁻¹))) :
    HasDerivAt w (2 * d * ε * σ * k * y t * ((y t + σ)⁻¹) ^ 2) t := by
  rw [show w = _ from funext hw]
  refine (((((hy.sub_const σ).fun_mul ((hy.add_const σ).fun_inv h)).const_mul ε).const_mul d).const_add c).congr_deriv ?_
  field_simp
  ring

private theorem one_add_sq_factors (h : y t + σ ≠ 0) (hw : ∀ v, w v = c + d * (ε * ((y v - σ) * (y v + σ)⁻¹)))
    (h1 : 1 + w t ^ 2 ≠ 0) :
    (σ * (1 + Complex.I * (c - d * ε)) + (1 + Complex.I * (c + d * ε)) * y t) *
        (σ * (1 - Complex.I * (c - d * ε)) + (1 - Complex.I * (c + d * ε)) * y t) = (1 + w t ^ 2) * (y t + σ) ^ 2 ∧
      σ * (1 + Complex.I * (c - d * ε)) + (1 + Complex.I * (c + d * ε)) * y t ≠ 0 ∧
      σ * (1 - Complex.I * (c - d * ε)) + (1 - Complex.I * (c + d * ε)) * y t ≠ 0 := by
  have e : (σ * (1 + Complex.I * (c - d * ε)) + (1 + Complex.I * (c + d * ε)) * y t) *
        (σ * (1 - Complex.I * (c - d * ε)) + (1 - Complex.I * (c + d * ε)) * y t) = (1 + w t ^ 2) * (y t + σ) ^ 2 := by
    rw [hw]
    field_simp
    linear_combination -((c - d * ε) * σ + (c + d * ε) * y t) ^ 2 * Complex.I_sq
  have h2 := mul_ne_zero h1 (pow_ne_zero 2 h)
  rw [← e] at h2
  exact ⟨e, left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩

/-- The derivative of `arctan (c + d T)` as a sum of two fractions.  The factor `j` is 1 or `i` in the rules. -/
theorem arctan_exp (h : y t + σ ≠ 0)
    (hw : ∀ v, w v = c + d * (ε * ((y v - σ) * (y v + σ)⁻¹))) (h1 : 1 + w t ^ 2 ≠ 0) {j p q r s : ℂ} (hj : j ≠ 0)
    (hp : p = j * (σ * (1 + Complex.I * (c - d * ε)))) (hq : q = j * (1 + Complex.I * (c + d * ε)))
    (hr : r = j * (σ * (1 - Complex.I * (c - d * ε)))) (hs' : s = j * (1 - Complex.I * (c + d * ε))) :
    p + q * y t ≠ 0 ∧ r + s * y t ≠ 0 ∧
      2 * d * ε * σ * k * y t * ((y t + σ)⁻¹) ^ 2 * (1 + w t ^ 2)⁻¹ =
        -(Complex.I * k * 2⁻¹) * (q * (y t * (p + q * y t)⁻¹) - s * (y t * (r + s * y t)⁻¹)) := by
  obtain ⟨e, a, b⟩ := one_add_sq_factors h hw h1
  have ep : p + q * y t = j * (σ * (1 + Complex.I * (c - d * ε)) + (1 + Complex.I * (c + d * ε)) * y t) := by
    rw [hp, hq]; ring
  have er : r + s * y t = j * (σ * (1 - Complex.I * (c - d * ε)) + (1 - Complex.I * (c + d * ε)) * y t) := by
    rw [hr, hs']; ring
  refine ⟨ep ▸ mul_ne_zero hj a, er ▸ mul_ne_zero hj b, ?_⟩
  rw [ep, er, hq, hs']
  have e2 : 1 + w t ^ 2 = (σ * (1 + Complex.I * (c - d * ε)) + (1 + Complex.I * (c + d * ε)) * y t) *
        (σ * (1 - Complex.I * (c - d * ε)) + (1 - Complex.I * (c + d * ε)) * y t) * ((y t + σ) ^ 2)⁻¹ := by
    rw [e]; field_simp
  have e3 : (1 + Complex.I * (c + d * ε)) * (σ * (1 - Complex.I * (c - d * ε)) + (1 - Complex.I * (c + d * ε)) * y t) -
      (1 - Complex.I * (c + d * ε)) * (σ * (1 + Complex.I * (c - d * ε)) + (1 + Complex.I * (c + d * ε)) * y t) =
      4 * Complex.I * σ * d * ε := by ring
  rw [e2]
  generalize σ * (1 + Complex.I * (c - d * ε)) + (1 + Complex.I * (c + d * ε)) * y t = A at *
  generalize σ * (1 - Complex.I * (c - d * ε)) + (1 - Complex.I * (c + d * ε)) * y t = B at *
  generalize 1 + Complex.I * (c + d * ε) = Q at *
  generalize 1 - Complex.I * (c + d * ε) = R at *
  field_simp
  linear_combination Complex.I * k * y t * e3 + 4 * σ * d * ε * k * y t * Complex.I_sq

/-- The derivative of `arctan (c + d T)` as one fraction where `(c - d ε)² = -1`. -/
theorem arctan_exp_one (hs : σ ^ 2 = 1) (h : y t + σ ≠ 0)
    (hw : ∀ v, w v = c + d * (ε * ((y v - σ) * (y v + σ)⁻¹))) (h1 : 1 + w t ^ 2 ≠ 0) {p q : ℂ} (hc : p ^ 2 = -1)
    (hp : p = c - d * ε) (hq : q = σ * c) :
    p + q * y t ≠ 0 ∧
      2 * d * ε * σ * k * y t * ((y t + σ)⁻¹) ^ 2 * (1 + w t ^ 2)⁻¹ = k * 2⁻¹ * (p + q * y t)⁻¹ := by
  have e : (1 + w t ^ 2) * (y t + σ) ^ 2 = 4 * d * ε * σ * y t * (p + q * y t) := by
    have hd : d * ε = c - p := by rw [hp]; ring
    have h2 : w t = (p * σ + (2 * c - p) * y t) * (y t + σ)⁻¹ := by
      rw [hw, show c + d * (ε * ((y t - σ) * (y t + σ)⁻¹)) = c + d * ε * ((y t - σ) * (y t + σ)⁻¹) by ring, hd]
      field_simp
      ring
    rw [h2, mul_pow, add_mul, one_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ h, one_pow, mul_one, hq,
      show 4 * d * ε * σ * y t * (p + σ * c * y t) = 4 * (d * ε) * σ * y t * (p + σ * c * y t) by ring, hd]
    linear_combination (σ ^ 2 + y t ^ 2 + 2 * σ * y t) * hc - 4 * c * (c - p) * y t ^ 2 * hs
  have h2 := mul_ne_zero h1 (pow_ne_zero 2 h)
  rw [e] at h2
  have h3 := right_ne_zero_of_mul h2
  refine ⟨h3, ?_⟩
  have h4 := left_ne_zero_of_mul h2
  have e2 : 1 + w t ^ 2 = 4 * d * ε * σ * y t * (p + q * y t) * ((y t + σ) ^ 2)⁻¹ := by rw [← e]; field_simp
  rw [e2]
  generalize p + q * y t = A at *
  simp only [mul_ne_zero_iff] at h4
  obtain ⟨⟨⟨⟨-, d0⟩, e0⟩, s0⟩, y0⟩ := h4
  field_simp
  ring

/-- `arctan w` and `arctan (1/w)` off the cut. -/
theorem hasDerivAt_arctan_near {w' : ℂ} (hw : HasDerivAt w w' t) (h : 1 + w t ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => Complex.arctan (w v)) (w' * (1 + w t ^ 2)⁻¹) t :=
  (((ArctanCalc.offLog Ext.none).arctan (w t) h).comp t hw).congr_deriv (by ring)

/-- `T = ε (y - σ)/(y + σ)` with `y' = k y`, near a point where `T` has a value. -/
structure ExpRatio (T y : ℂ → ℂ) (ε σ k t : ℂ) : Prop where
  deriv : HasDerivAt y (k * y t) t
  ne : y t + σ ≠ 0
  eq : ∀ v, T v = ε * ((y v - σ) * (y v + σ)⁻¹)
  sq : σ ^ 2 = 1
  exp_ne : y t ≠ 0
  scale_ne : ε ≠ 0

private theorem hasDerivAt_exp_linear (a b t : ℂ) :
    HasDerivAt (fun v => Complex.exp (a + b * v)) (b * Complex.exp (a + b * t)) t :=
  ((((hasDerivAt_id' t).const_mul b).const_add a).cexp).congr_deriv (by ring)

theorem ExpRatio.tanh {a b t : ℂ} (h : Complex.cosh (a + b * t) ≠ 0) :
    ExpRatio (fun v => Complex.tanh (a + b * v)) (fun v => Complex.exp (2 * a + 2 * b * v)) 1 1 (2 * b) t where
  deriv := hasDerivAt_exp_linear _ _ t
  ne := by rw [show 2 * a + 2 * b * t = 2 * (a + b * t) by ring]; exact (tanh_eq_exp_ratio _).2 h
  eq v := by rw [show 2 * a + 2 * b * v = 2 * (a + b * v) by ring]; exact (tanh_eq_exp_ratio _).1
  sq := one_pow 2
  exp_ne := Complex.exp_ne_zero _
  scale_ne := one_ne_zero

theorem ExpRatio.coth {a b t : ℂ} (h : Complex.sinh (a + b * t) ≠ 0) :
    ExpRatio (fun v => FnC.coth (a + b * v)) (fun v => Complex.exp (2 * a + 2 * b * v)) 1 (-1) (2 * b) t where
  deriv := hasDerivAt_exp_linear _ _ t
  ne := by rw [show 2 * a + 2 * b * t = 2 * (a + b * t) by ring]; exact (coth_eq_exp_ratio _).2 h
  eq v := by rw [show 2 * a + 2 * b * v = 2 * (a + b * v) by ring]; exact (coth_eq_exp_ratio _).1
  sq := neg_one_sq
  exp_ne := Complex.exp_ne_zero _
  scale_ne := one_ne_zero

theorem ExpRatio.tan {a b t : ℂ} (h : Complex.cos (a + b * t) ≠ 0) :
    ExpRatio (fun v => Complex.tan (a + b * v)) (fun v => Complex.exp (2 * Complex.I * a + 2 * Complex.I * b * v))
      (-Complex.I) 1 (2 * Complex.I * b) t where
  deriv := hasDerivAt_exp_linear _ _ t
  ne := by
    rw [show 2 * Complex.I * a + 2 * Complex.I * b * t = 2 * ((a + b * t) * Complex.I) by ring]
    exact (tan_exp _).2 h
  eq v := by
    rw [show 2 * Complex.I * a + 2 * Complex.I * b * v = 2 * ((a + b * v) * Complex.I) by ring]
    exact (tan_exp _).1
  sq := one_pow 2
  exp_ne := Complex.exp_ne_zero _
  scale_ne := neg_ne_zero.2 Complex.I_ne_zero

theorem ExpRatio.cot {a b t : ℂ} (h : Complex.sin (a + b * t) ≠ 0) :
    ExpRatio (fun v => Complex.cot (a + b * v)) (fun v => Complex.exp (2 * Complex.I * a + 2 * Complex.I * b * v))
      Complex.I (-1) (2 * Complex.I * b) t where
  deriv := hasDerivAt_exp_linear _ _ t
  ne := by
    rw [show 2 * Complex.I * a + 2 * Complex.I * b * t = 2 * ((a + b * t) * Complex.I) by ring]
    exact (cot_exp _).2 h
  eq v := by
    rw [show 2 * Complex.I * a + 2 * Complex.I * b * v = 2 * ((a + b * v) * Complex.I) by ring]
    exact (cot_exp _).1
  sq := neg_one_sq
  exp_ne := Complex.exp_ne_zero _
  scale_ne := Complex.I_ne_zero

namespace ExpRatio

variable {T : ℂ → ℂ}

theorem hasDerivAt (R : ExpRatio T y ε σ k t) (c d : ℂ) :
    HasDerivAt (fun v => c + d * T v) (2 * d * ε * σ * k * y t * ((y t + σ)⁻¹) ^ 2) t :=
  hasDerivAt_exp_ratio R.deriv R.ne fun v => by rw [R.eq]

/-- `c + d T` and `1/(c + d T)` are not constant for `d ≠ 0` and `k ≠ 0`. -/
theorem slope_ne (R : ExpRatio T y ε σ k t) {d : ℂ} (hd : d ≠ 0) (hk : k ≠ 0) :
    2 * d * ε * σ * k * y t * ((y t + σ)⁻¹) ^ 2 ≠ 0 := by
  have s0 : σ ≠ 0 := fun h => by simpa [h] using R.sq
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hd) R.scale_ne) s0) hk) R.exp_ne)
    (pow_ne_zero 2 (inv_ne_zero R.ne))

/-- With `d = 0` and `(c - d ε)² = -1` the arctangent has no value. -/
theorem coeff_ne (_ : ExpRatio T y ε σ k t) {w c d : ℂ} (hw : 1 + w ^ 2 ≠ 0) (e : w = c + d * T t) (hc : (c - d * ε) ^ 2 = -1) : d ≠ 0 := fun h =>
  hw (by rw [e, h, zero_mul, add_zero]; rw [h, zero_mul, sub_zero] at hc; rw [hc]; ring)

theorem arctan (R : ExpRatio T y ε σ k t) {c d : ℂ} (h1 : 1 + (c + d * T t) ^ 2 ∈ Complex.slitPlane) {j κ p q r s : ℂ}
    (hj : j ≠ 0) (hκ : κ = -(Complex.I * k * 2⁻¹)) (hp : p = j * (σ * (1 + Complex.I * (c - d * ε))))
    (hq : q = j * (1 + Complex.I * (c + d * ε))) (hr : r = j * (σ * (1 - Complex.I * (c - d * ε))))
    (hs : s = j * (1 - Complex.I * (c + d * ε))) :
    p + q * y t ≠ 0 ∧ r + s * y t ≠ 0 ∧ HasDerivAt (fun v => Complex.arctan (c + d * T v))
      (κ * (q * (y t * (p + q * y t)⁻¹) - s * (y t * (r + s * y t)⁻¹))) t := by
  obtain ⟨a, b, e⟩ := arctan_exp (k := k) R.ne (w := fun v => c + d * T v) (fun v => by rw [R.eq])
    (Complex.slitPlane_ne_zero h1) hj hp hq hr hs
  exact ⟨a, b, hκ ▸ e ▸ hasDerivAt_arctan_near (R.hasDerivAt c d) h1⟩

theorem arctan_one (R : ExpRatio T y ε σ k t) {c d : ℂ} (h1 : 1 + (c + d * T t) ^ 2 ∈ Complex.slitPlane) {κ p q : ℂ}
    (hc : p ^ 2 = -1) (hκ : κ = k * 2⁻¹) (hp : p = c - d * ε) (hq : q = σ * c) :
    p + q * y t ≠ 0 ∧ HasDerivAt (fun v => Complex.arctan (c + d * T v)) (κ * (p + q * y t)⁻¹) t := by
  obtain ⟨a, e⟩ := arctan_exp_one (k := k) R.sq R.ne (w := fun v => c + d * T v) (fun v => by rw [R.eq])
    (Complex.slitPlane_ne_zero h1) hc hp hq
  exact ⟨a, hκ ▸ e ▸ hasDerivAt_arctan_near (R.hasDerivAt c d) h1⟩

end ExpRatio

/-- `arctan (1/w)`, from the derivative `w' (1 + w²)⁻¹` of `arctan w`, also where `arctan w` jumps. -/
theorem hasDerivAt_arctan_inv {w' : ℂ} (hw : HasDerivAt w w' t) (h0 : w t ≠ 0) (h : 1 + (w t)⁻¹ ^ 2 ∈ Complex.slitPlane) :
    1 + w t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => Complex.arctan (w v)⁻¹) (-(w' * (1 + w t ^ 2)⁻¹)) t := by
  have h1 := one_add_sq_ne_of_inv h0 (Complex.slitPlane_ne_zero h)
  refine ⟨h1, (hasDerivAt_arctan_near (hw.fun_inv h0) h).congr_deriv ?_⟩
  have h2 := Complex.slitPlane_ne_zero h
  have h3 : 1 + (w t)⁻¹ ^ 2 = (1 + w t ^ 2) * ((w t) ^ 2)⁻¹ := by field_simp; ring
  rw [h3, mul_inv, inv_inv]
  field_simp

namespace ExpRatio

variable {T : ℂ → ℂ}

theorem arccot (R : ExpRatio T y ε σ k t) {c d : ℂ} (h0 : c + d * T t ≠ 0) (h1 : 1 + (c + d * T t)⁻¹ ^ 2 ∈ Complex.slitPlane)
    {j κ p q r s : ℂ} (hj : j ≠ 0) (hκ : κ = -(Complex.I * k * 2⁻¹)) (hp : p = j * (σ * (1 + Complex.I * (c - d * ε))))
    (hq : q = j * (1 + Complex.I * (c + d * ε))) (hr : r = j * (σ * (1 - Complex.I * (c - d * ε))))
    (hs : s = j * (1 - Complex.I * (c + d * ε))) :
    p + q * y t ≠ 0 ∧ r + s * y t ≠ 0 ∧ HasDerivAt (fun v => Complex.arctan (c + d * T v)⁻¹)
      (-(κ * (q * (y t * (p + q * y t)⁻¹) - s * (y t * (r + s * y t)⁻¹)))) t := by
  obtain ⟨h2, h3⟩ := hasDerivAt_arctan_inv (R.hasDerivAt c d) h0 h1
  obtain ⟨a, b, e⟩ := arctan_exp (k := k) R.ne (w := fun v => c + d * T v) (fun v => by rw [R.eq]) h2 hj hp hq hr hs
  exact ⟨a, b, hκ ▸ e ▸ h3⟩

theorem arccot_one (R : ExpRatio T y ε σ k t) {c d : ℂ} (h0 : c + d * T t ≠ 0)
    (h1 : 1 + (c + d * T t)⁻¹ ^ 2 ∈ Complex.slitPlane) {κ p q : ℂ}
    (hc : p ^ 2 = -1) (hκ : κ = k * 2⁻¹) (hp : p = c - d * ε) (hq : q = σ * c) :
    p + q * y t ≠ 0 ∧ HasDerivAt (fun v => Complex.arctan (c + d * T v)⁻¹) (-(κ * (p + q * y t)⁻¹)) t := by
  obtain ⟨h2, h3⟩ := hasDerivAt_arctan_inv (R.hasDerivAt c d) h0 h1
  obtain ⟨a, e⟩ := arctan_exp_one (k := k) R.sq R.ne (w := fun v => c + d * T v) (fun v => by rw [R.eq]) h2 hc hp hq
  exact ⟨a, hκ ▸ e ▸ h3⟩

end ExpRatio

/-- The cut of `arctan z` is thin where the derivative of `z` is not 0. -/
theorem cutThin_arctan_of_deriv {E : Ext ℂ} {x : String} {cs : List Cond} {F z : Expr}
    (h : ∀ env : String → ℂ, Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env cs → ∀ t : ℂ,
      Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x t) F → ∃ z' : ℂ,
        Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x t) z ∧
        HasDerivAt (fun v => val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x v) z) z' t ∧ z' ≠ 0) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F [.app2 .add (.int 1) (.pow z (.int 2))] :=
  cutThin_of_varies fun env hc t hF e he => by
    obtain rfl := List.mem_singleton.1 he
    have L := Laws.complexWith E
    have h1 := hF.mono fun v hv => h env (L.conds hc) v ((L.read _ _).2.1 hv)
    refine ⟨h1.mono fun v ⟨_, hv, _⟩ => (L.read _ _).2.2 (by simp [Dom, hv]), ?_⟩
    simp only [(L.read _ _).1]
    refine (Varies.one_add_sq (h1.mono fun v ⟨_, _, hv, _⟩ => hv.differentiableAt) fun hn => ?_).congr fun v => by simp [val]
    obtain ⟨z', _, h2, h3⟩ := h1.self_of_nhds
    exact h3 (h2.unique ((hasDerivAt_const t _).congr_of_eventuallyEq hn))

/-- For each choice of the parameters the cut is nowhere dense by other conditions `ds`, or `e` is never on it. -/
theorem cutThin_or {E : Ext ℂ} {x : String} {cs : List Cond} {F e : Expr}
    (h : ∀ env : String → ℂ, Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env cs →
      (∃ ds : List Cond, (∀ c ∈ ds, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) ∧
        CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x ds F [e]) ∨
      ∀ t : ℂ, Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x t) F →
        Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x t) e ∧
          val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x t) e ∈ Complex.slitPlane) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F [e] := fun env hc t hF => by
  have L := Laws.complexWith E
  obtain ⟨ds, hd, hT⟩ | h := h env (L.conds hc)
  · exact hT env hd t hF
  · refine (hF.mono fun v hv => (definedF_cutAway_complex F [e]).2 ⟨hv, fun d hd => ?_⟩).eventually_nhds.frequently
    obtain rfl := List.mem_singleton.1 hd
    obtain ⟨h1, h2⟩ := h v ((L.read _ _).2.1 hv)
    exact ⟨(L.read _ _).2.2 h1, by rw [(L.read _ _).1]; exact h2⟩

/-- A number that is greater than 0 over ℂ is off the branch cut. -/
theorem slitPlane_of_gt {E : Ext ℂ} {u : ℂ} (h : (Interp.complex.withExt E).lt 0 u) : u ∈ Complex.slitPlane :=
  .inl (by simpa using h.2.2)

end OSR.Toolkit
