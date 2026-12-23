module

public import OSR.Toolkit.ArctanPolyLog

@[expose] public section

/-!
# `(a + b arctan(c x))^n/(d + e x)` over ℂ

With `w` one of `2/(1 - i c x)` and `2 c (d + e x)/((c d + i e)(1 - i c x))`, the quotient `(1 - w)'/(1 - w)`
is twice `i` times the derivative of `arctan(c x)`. So the terms with `Li_s(1 - w)` cancel each other in the
derivative of RUBI's results, up to `(a + b arctan(c x))^n (ln w)'`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {I : Interp ℂ} {L : ℂ → ℂ → ℂ} {D : Set ℂ} {t : ℂ} {f w : ℂ → ℂ} {a b δ l : ℂ}

/-- `Li_{s+1}(1 - w)' = 2 i δ Li_s(1 - w)`. -/
theorem PolyLogCalc.arctan_step (pl : PolyLogCalc I L D) (s : ℂ)
    (hw : HasDerivAt w (-(2 * Complex.I * δ * (1 + -w t))) t) (h0 : 1 + -w t ≠ 0)
    (hD : 1 + -w t ∈ D) :
    HasDerivAt (fun v => L s (1 + -w v)) (L (s - 1) (1 + -w t) * (2 * Complex.I * δ)) t :=
  ((pl.deriv s _ hD h0).comp t (hw.fun_neg.const_add 1)).congr_deriv (by field_simp)

theorem PolyLogCalc.arctan_sq (pl : PolyLogCalc I L D) (hf : HasDerivAt f δ t)
    (hw : HasDerivAt w (-(2 * Complex.I * δ * (1 + -w t))) t) (h0 : 1 + -w t ≠ 0)
    (hD : 1 + -w t ∈ D) (hl : HasDerivAt (fun v => I.ln (w v)) l t) :
    HasDerivAt (fun v => (a + b * f v) ^ 2 * I.ln (w v) -
        Complex.I * b * (a + b * f v) * L 2 (1 + -w v) + b ^ 2 * 2⁻¹ * L 3 (1 + -w v))
      ((a + b * f t) ^ 2 * l) t := by
  have hF := (hf.const_mul b).const_add a
  have h2 := pl.arctan_step 2 hw h0 hD
  have h3 := pl.arctan_step 3 hw h0 hD
  rw [show (2 : ℂ) - 1 = 1 by norm_num, pl.one _ hD, show 1 - (1 + -w t) = w t by ring] at h2
  rw [show (3 : ℂ) - 1 = 2 by norm_num] at h3
  refine ((((hF.fun_pow 2).fun_mul hl).fun_sub ((hF.const_mul (Complex.I * b)).fun_mul h2)).fun_add
    (h3.const_mul (b ^ 2 * 2⁻¹))).congr_deriv ?_
  push_cast
  linear_combination 2 * b * δ * (a + b * f t) * I.ln (w t) * Complex.I_sq

theorem PolyLogCalc.arctan_cube (pl : PolyLogCalc I L D) (hf : HasDerivAt f δ t)
    (hw : HasDerivAt w (-(2 * Complex.I * δ * (1 + -w t))) t) (h0 : 1 + -w t ≠ 0)
    (hD : 1 + -w t ∈ D) (hl : HasDerivAt (fun v => I.ln (w v)) l t) :
    HasDerivAt (fun v => (a + b * f v) ^ 3 * I.ln (w v) -
        3 * 2⁻¹ * Complex.I * b * (a + b * f v) ^ 2 * L 2 (1 + -w v) +
        3 * 2⁻¹ * b ^ 2 * (a + b * f v) * L 3 (1 + -w v) +
        3 * 4⁻¹ * Complex.I * b ^ 3 * L 4 (1 + -w v))
      ((a + b * f t) ^ 3 * l) t := by
  have hF := (hf.const_mul b).const_add a
  have h2 := pl.arctan_step 2 hw h0 hD
  have h3 := pl.arctan_step 3 hw h0 hD
  have h4 := pl.arctan_step 4 hw h0 hD
  rw [show (2 : ℂ) - 1 = 1 by norm_num, pl.one _ hD, show 1 - (1 + -w t) = w t by ring] at h2
  rw [show (3 : ℂ) - 1 = 2 by norm_num] at h3
  rw [show (4 : ℂ) - 1 = 3 by norm_num] at h4
  refine (((((hF.fun_pow 3).fun_mul hl).fun_sub (((hF.fun_pow 2).const_mul
    (3 * 2⁻¹ * Complex.I * b)).fun_mul h2)).fun_add ((hF.const_mul (3 * 2⁻¹ * b ^ 2)).fun_mul
    h3)).fun_add (h4.const_mul (3 * 4⁻¹ * Complex.I * b ^ 3))).congr_deriv ?_
  push_cast
  linear_combination (3 * b * δ * (a + b * f t) ^ 2 * I.ln (w t) +
    3 * 2⁻¹ * b ^ 3 * δ * L 3 (1 + -w t)) * Complex.I_sq

/-- `2/(1 - i z)` is off the cut of `ln` where `arctan(z)` is off its cut. -/
theorem two_div_mem_slitPlane {z : ℂ} (h : 1 + z ^ 2 ∈ Complex.slitPlane)
    (h0 : 1 + -(Complex.I * z) ≠ 0) : 2 * (1 + -(Complex.I * z))⁻¹ ∈ Complex.slitPlane := by
  by_contra hn
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hn
  obtain ⟨r, hr⟩ : ∃ r : ℝ, 2 * (1 + -(Complex.I * z))⁻¹ = r :=
    ⟨_, Complex.ext rfl (by rw [hn.2, Complex.ofReal_im])⟩
  rw [hr, Complex.ofReal_re] at hn
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact mul_ne_zero two_ne_zero (inv_ne_zero h0) (by simpa using hr)
  have hr1 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0
  have h1 : Complex.I * z = 1 - 2 / r := by
    field_simp at hr ⊢
    linear_combination hr
  have h2 : 1 + z ^ 2 = ((1 - (1 - 2 / r) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← h1]
    linear_combination z ^ 2 * Complex.I_sq
  rw [h2, Complex.ofReal_mem_slitPlane] at h
  have h3 : 2 / r < 0 := div_neg_of_pos_of_neg two_pos (lt_of_le_of_ne hn.1 hr0)
  nlinarith

variable {c d e : ℂ}

/-- The two values of `w`, with the derivatives that the results need. -/
theorem arctan_w1 (h : 1 + c ^ 2 * t ^ 2 ≠ 0) (h0 : 1 + -(Complex.I * c * t) ≠ 0) :
    HasDerivAt (fun v => 2 * (1 + -(Complex.I * c * v))⁻¹) (-(2 * Complex.I *
      (c * (1 + c ^ 2 * t ^ 2)⁻¹) * (1 + -(2 * (1 + -(Complex.I * c * t))⁻¹)))) t := by
  have h1 : 1 + c ^ 2 * t ^ 2 = (1 + -(Complex.I * c * t)) * (1 + Complex.I * c * t) := by
    linear_combination c ^ 2 * t ^ 2 * Complex.I_sq
  have h2 : 1 + Complex.I * c * t ≠ 0 := fun h2 => h (by rw [h1, h2, mul_zero])
  refine (((((hasDerivAt_id' t).const_mul (Complex.I * c)).fun_neg.const_add 1).fun_inv
    h0).const_mul 2).congr_deriv ?_
  rw [h1]
  field_simp
  ring

theorem arctan_w2_sub (h0 : 1 + -(Complex.I * c * t) ≠ 0) (hk : c * d + Complex.I * e ≠ 0) :
    1 + -(2 * c * (d + e * t) * ((c * d + Complex.I * e) * (1 + -(Complex.I * c * t)))⁻¹) =
      -((c * d - Complex.I * e) * (1 + Complex.I * c * t)) *
        ((c * d + Complex.I * e) * (1 + -(Complex.I * c * t)))⁻¹ := by
  have h4 : ∀ x y z : ℂ, y ≠ 0 → y - x = z → 1 + -(x * y⁻¹) = z * y⁻¹ := fun x y z hy h => by
    rw [← h, sub_mul, mul_inv_cancel₀ hy]; ring
  exact h4 _ _ _ (mul_ne_zero hk h0) (by linear_combination -(2 * c * e * t) * Complex.I_sq)

theorem arctan_w2 (h : 1 + c ^ 2 * t ^ 2 ≠ 0) (h0 : 1 + -(Complex.I * c * t) ≠ 0)
    (hk : c * d + Complex.I * e ≠ 0) :
    HasDerivAt (fun v => 2 * c * (d + e * v) * ((c * d + Complex.I * e) *
      (1 + -(Complex.I * c * v)))⁻¹) (-(2 * Complex.I * (c * (1 + c ^ 2 * t ^ 2)⁻¹) *
        (1 + -(2 * c * (d + e * t) * ((c * d + Complex.I * e) * (1 + -(Complex.I * c * t)))⁻¹)))) t := by
  have h1 : 1 + c ^ 2 * t ^ 2 = (1 + -(Complex.I * c * t)) * (1 + Complex.I * c * t) := by
    linear_combination c ^ 2 * t ^ 2 * Complex.I_sq
  have h2 : 1 + Complex.I * c * t ≠ 0 := fun h2 => h (by rw [h1, h2, mul_zero])
  rw [arctan_w2_sub h0 hk, h1]
  refine ((((hasDerivAt_id' t).const_mul e).const_add d |>.const_mul (2 * c)).fun_mul
    (((((hasDerivAt_id' t).const_mul (Complex.I * c)).fun_neg.const_add 1).const_mul
      (c * d + Complex.I * e)).fun_inv (mul_ne_zero hk h0))).congr_deriv ?_
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + -(Complex.I * c * t) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + Complex.I * c * t := ⟨_, rfl⟩
  obtain ⟨k, hk'⟩ : ∃ k, k = c * d + Complex.I * e := ⟨_, rfl⟩
  rw [← hA] at h0
  rw [← hB] at h2
  rw [← hk'] at hk
  rw [← hA, ← hB, ← hk']
  field_simp
  rw [hA]
  linear_combination c * e * Complex.I_sq

theorem one_add_I_mul_ne (h : 1 + c ^ 2 * t ^ 2 ≠ 0) :
    1 + -(Complex.I * c * t) ≠ 0 ∧ 1 + Complex.I * c * t ≠ 0 :=
  ⟨fun h1 => h (by linear_combination (1 + Complex.I * c * t) * h1 + c ^ 2 * t ^ 2 * Complex.I_sq),
    fun h1 => h (by
      linear_combination (1 + -(Complex.I * c * t)) * h1 + c ^ 2 * t ^ 2 * Complex.I_sq)⟩

theorem arctan_w1_ne (h : 1 + c ^ 2 * t ^ 2 ≠ 0) : 1 + -(2 * (1 + -(Complex.I * c * t))⁻¹) ≠ 0 := by
  obtain ⟨h0, h2⟩ := one_add_I_mul_ne h
  intro h1
  field_simp at h1
  exact h2 (by linear_combination -h1)

theorem arctan_w2_ne (h : 1 + c ^ 2 * t ^ 2 ≠ 0) (hk : c ^ 2 * d ^ 2 + e ^ 2 ≠ 0) :
    1 + -(2 * c * (d + e * t) * ((c * d + Complex.I * e) * (1 + -(Complex.I * c * t)))⁻¹) ≠ 0 := by
  obtain ⟨h0, h2⟩ := one_add_I_mul_ne h
  have h3 : c * d + Complex.I * e ≠ 0 := fun h => hk (by
    linear_combination (c * d - Complex.I * e) * h + e ^ 2 * Complex.I_sq)
  have h4 : c * d - Complex.I * e ≠ 0 := fun h => hk (by
    linear_combination (c * d + Complex.I * e) * h + e ^ 2 * Complex.I_sq)
  rw [arctan_w2_sub h0 h3]
  exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero h4 h2)) (inv_ne_zero (mul_ne_zero h3 h0))

/-- `(ln w₂)' - (ln w₁)' = e/(d + e x)`. -/
theorem arctan_ln_sub (h : 1 + c ^ 2 * t ^ 2 ≠ 0) (hk : c * d + Complex.I * e ≠ 0) (hc : c ≠ 0)
    (hd : d + e * t ≠ 0) :
    (2 * c * (d + e * t) * ((c * d + Complex.I * e) * (1 + -(Complex.I * c * t)))⁻¹)⁻¹ *
        (-(2 * Complex.I * (c * (1 + c ^ 2 * t ^ 2)⁻¹) *
          (1 + -(2 * c * (d + e * t) *
            ((c * d + Complex.I * e) * (1 + -(Complex.I * c * t)))⁻¹)))) -
      (2 * (1 + -(Complex.I * c * t))⁻¹)⁻¹ * (-(2 * Complex.I *
        (c * (1 + c ^ 2 * t ^ 2)⁻¹) * (1 + -(2 * (1 + -(Complex.I * c * t))⁻¹)))) =
      e * (d + e * t)⁻¹ := by
  obtain ⟨h0, h2⟩ := one_add_I_mul_ne h
  rw [(arctan_w1 h h0).unique ((((((hasDerivAt_id' t).const_mul (Complex.I * c)).fun_neg.const_add
      1).fun_inv h0).const_mul 2)),
    (arctan_w2 h h0 hk).unique ((((hasDerivAt_id' t).const_mul e).const_add d |>.const_mul
      (2 * c)).fun_mul (((((hasDerivAt_id' t).const_mul (Complex.I * c)).fun_neg.const_add
        1).const_mul (c * d + Complex.I * e)).fun_inv (mul_ne_zero hk h0)))]
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + -(Complex.I * c * t) := ⟨_, rfl⟩
  obtain ⟨k, hk'⟩ : ∃ k, k = c * d + Complex.I * e := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = d + e * t := ⟨_, rfl⟩
  rw [← hA] at h0
  rw [← hk'] at hk
  rw [← hg] at hd
  rw [← hA, ← hk', ← hg]
  field_simp
  ring

end OSR.Toolkit
