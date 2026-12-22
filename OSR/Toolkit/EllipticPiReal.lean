module

public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Sums of an arctangent and an elliptic integral of the third kind, over ℝ

The antiderivative of `(A + B x²)/((d + e x²) √(a + b x² + c x⁴))` with `c A² = a B²` (RUBI
section 1.2.2.7), with `q² = B/A` and `q⁴ = c/a`. -/

namespace OSR.Toolkit

open OSR.Heads Filter Topology

variable {a b c d e q K m t : ℝ} {A : ℝ → ℝ}

/-- The parameter `n` of the elliptic integral is less than 1. -/
theorem piSum_param (hq : 0 < q) (d0 : d ≠ 0) (e0 : e ≠ 0) (hne : e + d * q ^ 2 ≠ 0)
    (h : 0 < d * e) : -((e + -(d * q ^ 2)) ^ 2 * ((q ^ 2)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹)))) < 1 := by
  have h1 : 1 - -((e + -(d * q ^ 2)) ^ 2 * ((q ^ 2)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹)))) =
      (e + d * q ^ 2) ^ 2 / (4 * q ^ 2 * (d * e)) := by field_simp; ring
  have : 0 < (e + d * q ^ 2) ^ 2 / (4 * q ^ 2 * (d * e)) := by positivity
  linarith

/-- If `a + b x² + c x⁴ > 0` at `x = 1/q`, then `d e > 0`. -/
theorem piSum_mul_pos (ha : 0 < a) (hq : 0 < q) (hc : c = a * q ^ 4) (d0 : d ≠ 0) (e0 : e ≠ 0)
    (hA : 0 < a + b * q⁻¹ ^ 2 + c * q⁻¹ ^ 4) (hK : 0 < -b + c * d * e⁻¹ + a * e * d⁻¹) :
    0 < d * e := by
  have h1 : a + b * q⁻¹ ^ 2 + c * q⁻¹ ^ 4 + (-b + c * d * e⁻¹ + a * e * d⁻¹) * q⁻¹ ^ 2 =
      a * (e + d * q ^ 2) ^ 2 / (q ^ 2 * (d * e)) := by rw [hc]; field_simp; ring
  have h2 : 0 < a * (e + d * q ^ 2) ^ 2 / (q ^ 2 * (d * e)) := by rw [← h1]; positivity
  by_contra hn
  exact absurd h2 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q) (not_lt.1 hn))))

theorem piSum_quad (hc : c = a * q ^ 4) (d0 : d ≠ 0) (e0 : e ≠ 0) (v : ℝ) :
    a + b * v ^ 2 + c * v ^ 4 + (-b + c * d * e⁻¹ + a * e * d⁻¹) * v ^ 2 =
      a * ((d + e * v ^ 2) * (e + d * q ^ 4 * v ^ 2)) / (d * e) := by
  rw [hc]; field_simp; ring

private theorem hasDerivAt_ratio (hA : ∀ v, a + b * v ^ 2 + c * v ^ 4 = A v) (hp : 0 < A t) :
    HasDerivAt (fun v => K * v * (√(A v))⁻¹) (K * (a - c * t ^ 4) / (√(A t) * A t)) t := by
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact ((((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a |>.fun_add
      (((hasDerivAt_id' t).fun_pow 4).const_mul c)).congr_deriv (by simp; ring)
  refine (((hasDerivAt_id' t).const_mul K).fun_mul
    ((dA.sqrt hp.ne').fun_inv (Real.sqrt_pos.2 hp).ne')).congr_deriv ?_
  have q1 := Real.sq_sqrt hp.le
  have r1 := Real.sqrt_pos.2 hp
  have h2 := hA t
  generalize √(A t) = X at *
  rw [← q1] at h2 ⊢
  field_simp
  linear_combination (-2) * K * h2

private theorem piSum_ell (ha : 0 < a) (hq : 0 < q) (hm : m < 1) (d0 : d ≠ 0) (e0 : e ≠ 0)
    (hn : -((e + -(d * q ^ 2)) ^ 2 * ((q ^ 2)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹)))) < 1) (hp : 0 < A t)
    (hE : A t = a * ((1 + (q * t) ^ 2) ^ 2 - 4 * m * (q * t) ^ 2)) :
    HasDerivAt (fun v => realEllipticPi (-((e + -(d * q ^ 2)) ^ 2 * ((q ^ 2)⁻¹ *
      (e⁻¹ * (d⁻¹ * 4⁻¹))))) (2 * Real.arctan (q * v)) m)
      (2 * q * √a * (1 + (q * t) ^ 2) ^ 2 * (d * e) /
        (√(A t) * ((d + e * t ^ 2) * (e + d * q ^ 4 * t ^ 2)))) t := by
  refine (two_arctan_Pi ha hp hm hn hE).2.congr_deriv ?_
  rw [show (1 + (q * t) ^ 2) ^ 2 - 4 * -((e + -(d * q ^ 2)) ^ 2 * ((q ^ 2)⁻¹ *
    (e⁻¹ * (d⁻¹ * 4⁻¹)))) * (q * t) ^ 2 =
    (d + e * t ^ 2) * (e + d * q ^ 4 * t ^ 2) / (d * e) by field_simp; ring]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

theorem piSum_arctan (ha : 0 < a) (hq : 0 < q) (hm : m < 1) (hc : c = a * q ^ 4) (d0 : d ≠ 0)
    (e0 : e ≠ 0)
    (hn : -((e + -(d * q ^ 2)) ^ 2 * ((q ^ 2)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹)))) < 1)
    (hA : ∀ v, a + b * v ^ 2 + c * v ^ 4 = A v) (hp : 0 < A t) (hK0 : 0 < K)
    (hK : K ^ 2 = -b + c * d * e⁻¹ + a * e * d⁻¹)
    (hE : A t = a * ((1 + (q * t) ^ 2) ^ 2 - 4 * m * (q * t) ^ 2)) (C : ℝ) :
    HasDerivAt (fun v => C * (e - q ^ 2 * d) / (2 * d * e * K) * Real.arctan (K * v * (√(A v))⁻¹) +
      C * (q ^ 2 * d + e) / (4 * d * e * q * √a) *
        realEllipticPi (-((e + -(d * q ^ 2)) ^ 2 * ((q ^ 2)⁻¹ *
          (e⁻¹ * (d⁻¹ * 4⁻¹))))) (2 * Real.arctan (q * v)) m)
      (C * (1 + q ^ 2 * t ^ 2) * ((√(A t))⁻¹ * (d + e * t ^ 2)⁻¹)) t := by
  have h1 := piSum_quad (b := b) hc d0 e0 t
  rw [hA, ← hK] at h1
  have h2 : 0 < A t + K ^ 2 * t ^ 2 := by positivity
  have h3 : (d + e * t ^ 2) * (e + d * q ^ 4 * t ^ 2) ≠ 0 := fun h => by
    rw [h1, h] at h2; simp at h2
  refine (((hasDerivAt_ratio (K := K) hA hp).arctan.const_mul _).fun_add
    ((piSum_ell ha hq hm d0 e0 hn hp hE).const_mul _)).congr_deriv ?_
  have q1 := Real.sq_sqrt hp.le
  have r1 := Real.sqrt_pos.2 hp
  have r2 := Real.sqrt_pos.2 ha
  rw [show 1 + (K * t * (√(A t))⁻¹) ^ 2 = (A t + K ^ 2 * t ^ 2) / A t by
    rw [mul_pow, inv_pow, q1]; field_simp, h1, hc]
  have n1 := left_ne_zero_of_mul h3
  have n2 := right_ne_zero_of_mul h3
  generalize √(A t) = X at *
  generalize √a = Y at *
  generalize hD : d + e * t ^ 2 = D at *
  generalize hF : e + d * q ^ 4 * t ^ 2 = F at *
  field_simp
  rw [← hF]; ring

theorem piSum_arctanh (ha : 0 < a) (hq : 0 < q) (hm : m < 1) (hc : c = a * q ^ 4) (hde : 0 < d * e)
    (hn : -((e + -(d * q ^ 2)) ^ 2 * ((q ^ 2)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹)))) < 1)
    (hA : ∀ v, a + b * v ^ 2 + c * v ^ 4 = A v) (hp : 0 < A t) (hK0 : 0 < K)
    (hK : K ^ 2 = b + -(c * d * e⁻¹) + -(a * e * d⁻¹))
    (hE : A t = a * ((1 + (q * t) ^ 2) ^ 2 - 4 * m * (q * t) ^ 2)) (C : ℝ) :
    (-1 < K * t * (√(A t))⁻¹ ∧ K * t * (√(A t))⁻¹ < 1) ∧
    HasDerivAt (fun v => C * (e - q ^ 2 * d) / (2 * d * e * K) * Real.artanh (K * v * (√(A v))⁻¹) +
      C * (q ^ 2 * d + e) / (4 * d * e * q * √a) *
        realEllipticPi (-((e + -(d * q ^ 2)) ^ 2 * ((q ^ 2)⁻¹ *
          (e⁻¹ * (d⁻¹ * 4⁻¹))))) (2 * Real.arctan (q * v)) m)
      (C * (1 + q ^ 2 * t ^ 2) * ((√(A t))⁻¹ * (d + e * t ^ 2)⁻¹)) t := by
  have d0 : d ≠ 0 := left_ne_zero_of_mul hde.ne'
  have e0 : e ≠ 0 := right_ne_zero_of_mul hde.ne'
  have h1 := piSum_quad (b := b) hc d0 e0 t
  rw [hA, show -b + c * d * e⁻¹ + a * e * d⁻¹ = -K ^ 2 by rw [hK]; ring] at h1
  have h5 : a * ((d + e * t ^ 2) * (e + d * q ^ 4 * t ^ 2)) / (d * e) =
      a * (d * e + (e ^ 2 + (d * q ^ 2) ^ 2) * t ^ 2 + d * e * (q ^ 2 * t ^ 2) ^ 2) / (d * e) := by
    ring
  have h2 : 0 < A t + -K ^ 2 * t ^ 2 := by rw [h1, h5]; positivity
  have h3 : (d + e * t ^ 2) * (e + d * q ^ 4 * t ^ 2) ≠ 0 := fun h => by
    rw [h1, h] at h2; simp at h2
  have q1 := Real.sq_sqrt hp.le
  have r1 := Real.sqrt_pos.2 hp
  have r2 := Real.sqrt_pos.2 ha
  have h4 : 1 - (K * t * (√(A t))⁻¹) ^ 2 = (A t + -K ^ 2 * t ^ 2) / A t := by
    rw [mul_pow, inv_pow, q1]; field_simp; ring
  have h6 : |K * t * (√(A t))⁻¹| < 1 := (sq_lt_one_iff_abs_lt_one _).1 (by
    have : 0 < 1 - (K * t * (√(A t))⁻¹) ^ 2 := by rw [h4]; positivity
    linarith)
  refine ⟨abs_lt.1 h6, (((HasDerivAt.comp (h := fun v => K * v * (√(A v))⁻¹) (h₂ := Real.artanh) t
    (OSR.Toolkit.hasDerivAt_artanh_of_mem (abs_lt.1 h6).1 (abs_lt.1 h6).2) (hasDerivAt_ratio (K := K) hA hp)).const_mul _).fun_add
    ((piSum_ell ha hq hm d0 e0 hn hp hE).const_mul _)).congr_deriv ?_⟩
  rw [h4, h1, hc]
  have n1 := left_ne_zero_of_mul h3
  have n2 := right_ne_zero_of_mul h3
  generalize √(A t) = X at *
  generalize √a = Y at *
  generalize hD : d + e * t ^ 2 = D at *
  generalize hF : e + d * q ^ 4 * t ^ 2 = F at *
  field_simp
  rw [← hF]; ring

end OSR.Toolkit
