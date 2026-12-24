module

public import OSR.Toolkit.InverseTangentSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LinearCombinationRoots

@[expose] public section

/-! # The square root of a quadratic polynomial, for Euler's substitutions

`quadratic_root` gives the value and the strict derivative of `R = √(a + b x + c x²)` at a point
around which `R` has a value.  `euler_first`, `euler_second`, and `euler_third` are the algebra of
the substitutions `y = (R - √a)/x`, `y = √c x + R`, and `y = 2 c R/(b - √D + 2 c x)`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem quadratic_root {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Q : RootEdge I) {a b c t : 𝕜} (hd : b ^ 2 - 4 * a * c ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * v + c * v ^ 2) 2) :
    I.root (a + b * t + c * t ^ 2) 2 ^ 2 = a + b * t + c * t ^ 2 ∧
      I.root (a + b * t + c * t ^ 2) 2 ≠ 0 ∧
      HasStrictDerivAt (fun v => I.root (a + b * v + c * v ^ 2) 2)
        ((b + 2 * c * t) * (2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) t := by
  have h0 := Q.quadratic a b c t h hd
  have h1 := h.self_of_nhds
  have h2 := L.root_sq _ h1
  have h3 : I.root (a + b * t + c * t ^ 2) 2 ≠ 0 := fun h => h0 (by rw [← h2, h]; simp)
  refine ⟨h2, h3, ?_⟩
  have hq : HasStrictDerivAt (fun v : 𝕜 => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
    have := ((hasStrictDerivAt_id t).const_mul b).const_add a |>.add
      (((hasStrictDerivAt_id t).fun_pow 2).const_mul c)
    exact this.congr_deriv (by simp; ring)
  have hr : HasStrictDerivAt (fun u => I.root u 2)
      (2⁻¹ * (I.root (a + b * t + c * t ^ 2) 2 * (a + b * t + c * t ^ 2)⁻¹))
      (a + b * t + c * t ^ 2) := by
    have h4 := L.deriv_root (hasDerivAt_id' (a + b * t + c * t ^ 2)) h1 h0
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (f' := fun u => 2⁻¹ * (I.root u 2 * u⁻¹)) ?_ ?_
    · filter_upwards [h4.2, eventually_ne_nhds h0] with u h5 h6
      simpa using (L.deriv_root (hasDerivAt_id' u) h5 h6).1
    · exact continuousAt_const.mul (h4.1.continuousAt.mul (continuousAt_id.inv₀ h0))
  refine (hr.comp t hq).congr_deriv ?_
  generalize I.root (a + b * t + c * t ^ 2) 2 = R at *
  rw [← h2]
  field_simp

section
variable {𝕜 : Type} [Field 𝕜] {a b c x R : 𝕜}

theorem euler_first [CharZero 𝕜] {s : 𝕜} (hd : b ^ 2 - 4 * a * c ≠ 0) (hs : s ^ 2 = a)
    (hR : R ^ 2 = a + b * x + c * x ^ 2) (h0 : R ≠ 0) (hx : x ≠ 0) {y : 𝕜}
    (hy : y = (-1 * s + R) * x⁻¹) : c + -1 * y ^ 2 ≠ 0 ∧
      (-1 * b + 2 * s * y) * (c + -1 * y ^ 2)⁻¹ = x ∧
      (c * s + -1 * (b * y) + s * y ^ 2) * (c + -1 * y ^ 2)⁻¹ = R ∧
      2 * (R * (c + -1 * y ^ 2)⁻¹ *
        ((b + 2 * c * x) * (2 * R)⁻¹ * x⁻¹ + (-1 * s + R) * -(x ^ 2)⁻¹)) = 1 := by
  have e : R = s + x * y := by rw [hy]; field_simp; ring
  have e1 : x * (c + -1 * y ^ 2) = -1 * b + 2 * s * y := by
    refine mul_left_cancel₀ hx ?_
    rw [e] at hR
    linear_combination -hR + hs
  have w0 : c + -1 * y ^ 2 ≠ 0 := fun h => hd (by
    rw [h, mul_zero] at e1
    linear_combination (b + 2 * s * y) * e1 + 4 * c * hs - 4 * s ^ 2 * h)
  have e2 : (c + -1 * y ^ 2) * x ^ 2 = -2 * a - b * x + 2 * s * R := by
    have : x * y = R - s := by rw [e]; ring
    linear_combination -(x * y + R - s) * this - hR - hs
  refine ⟨w0, ?_, ?_, ?_⟩
  · rw [← e1, mul_inv_cancel_right₀ w0]
  · rw [mul_inv_eq_iff_eq_mul₀ w0, e]; linear_combination -y * e1
  · have e3 : 2 * (R * (c + -1 * y ^ 2)⁻¹ *
        ((b + 2 * c * x) * (2 * R)⁻¹ * x⁻¹ + (-1 * s + R) * -(x ^ 2)⁻¹)) =
        (b * x + 2 * c * x ^ 2 + 2 * s * R - 2 * R ^ 2) * ((c + -1 * y ^ 2) * x ^ 2)⁻¹ := by
      generalize c + -1 * y ^ 2 = w at *
      field_simp
      ring
    rw [e3, mul_inv_eq_one₀ (mul_ne_zero w0 (pow_ne_zero 2 hx)), e2, hR]
    ring

theorem euler_second [CharZero 𝕜] {k : 𝕜} (hd : b ^ 2 - 4 * a * c ≠ 0) (hk : k ^ 2 = c)
    (hR : R ^ 2 = a + b * x + c * x ^ 2) (h0 : R ≠ 0) {y : 𝕜}
    (hy : y = k * x + R) : b + 2 * k * y ≠ 0 ∧
      (-1 * a + y ^ 2) * (b + 2 * k * y)⁻¹ = x ∧
      (a * k + b * y + k * y ^ 2) * (b + 2 * k * y)⁻¹ = R ∧
      2 * (R * (b + 2 * k * y)⁻¹ * (k + (b + 2 * c * x) * (2 * R)⁻¹)) = 1 := by
  have e : R = y - k * x := by rw [hy]; ring
  have e1 : x * (b + 2 * k * y) = -1 * a + y ^ 2 := by
    rw [e] at hR
    linear_combination -hR + x ^ 2 * hk
  have w0 : b + 2 * k * y ≠ 0 := fun h => hd (by
    rw [h, mul_zero] at e1
    linear_combination (b - 2 * k * y) * h - 4 * k ^ 2 * e1 + 4 * a * hk)
  refine ⟨w0, ?_, ?_, ?_⟩
  · rw [← e1, mul_inv_cancel_right₀ w0]
  · rw [mul_inv_eq_iff_eq_mul₀ w0, e]; linear_combination k * e1
  · have e2 : b + 2 * k * y = b + 2 * c * x + 2 * k * R := by
      rw [e]; linear_combination 2 * x * hk
    have e3 : k + (b + 2 * c * x) * (2 * R)⁻¹ = (b + 2 * k * y) * (2 * R)⁻¹ := by
      rw [e2]; field_simp; ring
    rw [e3]
    generalize b + 2 * k * y = w at *
    field_simp

theorem euler_third [CharZero 𝕜] {D : 𝕜} (hD : D ≠ 0) (hs : D ^ 2 = b ^ 2 + -1 * (4 * a * c))
    (hc : c ≠ 0) (hR : R ^ 2 = a + b * x + c * x ^ 2) (h0 : R ≠ 0) {y : 𝕜}
    (hy : y = 2 * c * R * (b + -1 * D + 2 * c * x)⁻¹) :
    b + -1 * D + 2 * c * x ≠ 0 ∧ c + -1 * y ^ 2 ≠ 0 ∧
      -1 * (b * c + c * D + (-1 * b + D) * y ^ 2) * (2 * c * (c + -1 * y ^ 2))⁻¹ = x ∧
      -1 * D * y * (c + -1 * y ^ 2)⁻¹ = R ∧
      2 * (R * (c + -1 * y ^ 2)⁻¹ * (2 * c * ((b + 2 * c * x) * (2 * R)⁻¹) *
        (b + -1 * D + 2 * c * x)⁻¹ + 2 * c * R *
          (-(2 * c) * ((b + -1 * D + 2 * c * x) ^ 2)⁻¹))) = 1 := by
  obtain ⟨p, hp⟩ : ∃ p, p = b + -1 * D + 2 * c * x := ⟨_, rfl⟩
  have e : 4 * c * R ^ 2 = p * (p + 2 * D) := by
    rw [hp]; linear_combination 4 * c * hR + hs
  have p0 : p ≠ 0 := fun h => by
    rw [h, zero_mul] at e
    exact mul_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero 2 h0) e
  rw [← hp] at hy ⊢
  have ey : y * p = 2 * c * R := by rw [hy]; field_simp
  have e1 : (c + -1 * y ^ 2) * p = -2 * c * D := by
    refine mul_right_cancel₀ p0 ?_
    linear_combination -(y * p + 2 * c * R) * ey - c * e
  have w0 : c + -1 * y ^ 2 ≠ 0 := fun h => by
    rw [h, zero_mul] at e1
    exact mul_ne_zero (mul_ne_zero (by norm_num) hc) hD e1.symm
  have hx : 2 * c * x = p - b + D := by rw [hp]; ring
  refine ⟨p0, w0, ?_, ?_, ?_⟩
  · rw [mul_inv_eq_iff_eq_mul₀ (mul_ne_zero (mul_ne_zero two_ne_zero hc) w0)]
    linear_combination -(c + -1 * y ^ 2) * hx - e1
  · rw [mul_inv_eq_iff_eq_mul₀ w0]
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hc) ?_
    linear_combination (c + -1 * y ^ 2) * ey - y * e1
  · have e3 : 2 * c * ((b + 2 * c * x) * (2 * R)⁻¹) * p⁻¹ + 2 * c * R * (-(2 * c) * (p ^ 2)⁻¹) =
        -c * D * (R * p)⁻¹ := by
      rw [show b + 2 * c * x = p + D by rw [hp]; ring]
      field_simp
      linear_combination -e
    rw [e3]
    have e4 : 2 * (R * (c + -1 * y ^ 2)⁻¹ * (-c * D * (R * p)⁻¹)) =
        -2 * c * D * ((c + -1 * y ^ 2) * p)⁻¹ := by
      generalize c + -1 * y ^ 2 = w at *
      field_simp
    rw [e4, e1]
    exact mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hc) hD)
end

end OSR.Toolkit
