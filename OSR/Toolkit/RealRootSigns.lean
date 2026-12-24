module

public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! Square roots and powers over ℝ where the sign of a constant factor matters. -/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower
open scoped Topology

/-- If `a r = v > 0`, then `√|r| / √v` is the constant `1 / √|a|`. -/
theorem sqrt_abs_ratio {a r v : ℝ} (hv : 0 < v) (h : a * r = v) :
    √|r| * (√v)⁻¹ = (√|a|)⁻¹ ∧ √|r| ≠ 0 := by
  have h1 : √|a| * √|r| = √v := by
    rw [← Real.sqrt_mul (abs_nonneg a), ← abs_mul, h, abs_of_pos hv]
  have h2 : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  rw [← h1] at h2 ⊢
  have h3 := left_ne_zero_of_mul h2
  have h4 := right_ne_zero_of_mul h2
  exact ⟨by field_simp, h4⟩

theorem arg_pos_of_sqrt_ne {v : ℝ} (h : √v ≠ 0) : 0 < v := Real.sqrt_ne_zero'.1 h

theorem real_root_two (u : ℝ) : Interp.real.root u 2 = √u := by
  simp [Interp.real]

theorem real_rootDefined_two (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue_real_two]

theorem real_abs (u : ℝ) : Interp.real.fn .abs u = |u| := rfl

theorem real_abs_defined (u : ℝ) : Interp.real.fnDefined .abs u ↔ True := Iff.rfl

theorem real_lt (u v : ℝ) : Interp.real.lt u v ↔ u < v := Iff.rfl

/-- `√(r v) / √v = √r`. -/
theorem sqrt_mul_ratio {r v : ℝ} (hr : 0 < r) (hv : 0 < v) :
    √(r * v) * (√v)⁻¹ = √r ∧ √(r * v) ≠ 0 ∧ 0 ≤ r * v := by
  refine ⟨?_, (Real.sqrt_pos.2 (mul_pos hr hv)).ne', (mul_pos hr hv).le⟩
  rw [Real.sqrt_mul hr.le, mul_inv_cancel_right₀ (Real.sqrt_pos.2 hv).ne']

/-- A linear function that is nonnegative around a point is positive there, unless it is zero. -/
theorem linear_pos_of_near {a b t : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (hn : ∀ᶠ w in 𝓝 t, 0 ≤ a + b * w) :
    0 < a + b * t := by
  by_cases hb : b = 0
  · subst hb
    have := hn.self_of_nhds
    simp only [zero_mul, add_zero, ne_eq, not_true_eq_false, or_false] at h this ⊢
    exact lt_of_le_of_ne this (Ne.symm h)
  · have := RealRule.above (r := -a) hb (hn.mono fun w hw => by linarith)
    linarith

theorem mul_inv_pos_of_mul_pos {u v : ℝ} (h : 0 < u * v) : 0 < u * v⁻¹ := by
  have hv := right_ne_zero_of_mul h.ne'
  have e : u * v⁻¹ = u * v * (v⁻¹) ^ 2 := by field_simp
  rw [e]
  exact mul_pos h (by positivity)

/-- The derivative of `√(g + h x) / √(a + b x)`. -/
theorem hasStrictDerivAt_sqrt_ratio {a b g h v : ℝ} (hp : 0 < a + b * v) (hs : 0 < g + h * v) :
    HasStrictDerivAt (fun x => √(g + h * x) * (√(a + b * x))⁻¹)
      ((h * a - b * g) * (2 * (a + b * v) * √(a + b * v) * √(g + h * v))⁻¹) v := by
  have lin : ∀ p q : ℝ, HasStrictDerivAt (fun x => p + q * x) q v := fun p q => by
    simpa using ((hasStrictDerivAt_id v).const_mul q).const_add p
  have h1 := (Real.sqrt_pos.2 hp).ne'
  have h2 := (Real.sqrt_pos.2 hs).ne'
  refine (((lin g h).sqrt hs.ne').mul ((hasStrictDerivAt_inv h1).comp v ((lin a b).sqrt hp.ne'))).congr_deriv ?_
  simp only [Function.comp_apply]
  have e1 := Real.sq_sqrt hp.le
  have e2 := Real.sq_sqrt hs.le
  have e3 : h * a - b * g = h * √(a + b * v) ^ 2 - b * √(g + h * v) ^ 2 := by rw [e1, e2]; ring
  rw [e3]
  generalize √(a + b * v) = P at *
  generalize √(g + h * v) = R at *
  field_simp
  linear_combination (-(h * P ^ 2 - b * R ^ 2)) * e1

/-- `(e x) ^ m = e ^ m x ^ m` with `e > 0`, wherever `(e x) ^ m` is defined. -/
theorem rpow_mul_pos_left {e x m : ℝ} (he : 0 < e)
    (h : 0 < e * x ∨ e * x ≠ 0 ∧ ∃ k : ℤ, m = k) :
    (0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, m = k) ∧ (e * x) ^ m = e ^ m * x ^ m ∧ x ^ m ≠ 0 := by
  have h1 : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, m = k :=
    h.imp (fun h => (pos_iff_pos_of_mul_pos h).1 he) fun h => ⟨right_ne_zero_of_mul h.1, h.2⟩
  exact ⟨h1, (RealRule.mul_rpow (.inl he) h1).2, PowerAlg.real.ne_zero _ _ h1⟩

/-- `√(1 - q x) √(1 + q x) = √(a + b x²) / √a`, where `q = √(-b / a)`. -/
theorem sqrt_factor {a b q x : ℝ} (ha : 0 < a) (hq : q * q = -1 * b * a⁻¹)
    (h : 0 < a + b * x ^ 2) :
    0 < 1 + -1 * q * x ∧ 0 < 1 + q * x ∧
      √a * (√(1 + -1 * q * x) * √(1 + q * x)) = √(a + b * x ^ 2) := by
  have e : a * ((1 + -1 * q * x) * (1 + q * x)) = a + b * x ^ 2 := by
    have : a * ((1 + -1 * q * x) * (1 + q * x)) = a - a * (q * q) * x ^ 2 := by ring
    rw [this, hq]
    field_simp
    ring
  have hp : 0 < (1 + -1 * q * x) * (1 + q * x) := by
    rw [← e] at h
    exact (pos_iff_pos_of_mul_pos h).1 ha
  have h1 : 0 < 1 + -1 * q * x := by
    by_contra hh
    have h2 : 0 < 1 + q * x := by linarith
    exact absurd ((pos_iff_pos_of_mul_pos hp).2 h2) hh
  refine ⟨h1, (pos_iff_pos_of_mul_pos hp).1 h1, ?_⟩
  rw [← Real.sqrt_mul h1.le, ← Real.sqrt_mul ha.le, e]

/-- `√(A q / (B p)) = √α √q / √p` for `α = A / B > 0`. -/
theorem sqrt_scaled_ratio {A B p q α : ℝ} (hα : 0 < α) (eα : α = A * B⁻¹) (hp : 0 < p)
    (hq : 0 < q) : 0 < A * q * (B * p)⁻¹ ∧
      √(A * q * (B * p)⁻¹) = √α * √q * (√p)⁻¹ := by
  have e : A * q * (B * p)⁻¹ = α * q * p⁻¹ := by rw [eα, mul_inv]; ring
  have := inv_pos.2 hp
  rw [e, Real.sqrt_mul (mul_pos hα hq).le, Real.sqrt_mul hα.le, Real.sqrt_inv]
  exact ⟨by positivity, rfl⟩

/-- The square of `√s / √p`. -/
theorem sqrt_ratio_sq {p s : ℝ} (hp : 0 < p) (hs : 0 < s) : (√s * (√p)⁻¹) ^ 2 = s * p⁻¹ := by
  rw [mul_pow, inv_pow, Real.sq_sqrt hs.le, Real.sq_sqrt hp.le]

/-- `(a xⁿ) ^ p = |a| ^ p |x| ^ (n p)`, where `p` is not an integer. -/
theorem rpow_monomial {a x n p : ℝ} (hp : ¬ ∃ k : ℤ, p = k)
    (hx : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n = k)
    (h : 0 < a * x ^ n ∨ a * x ^ n ≠ 0 ∧ ∃ k : ℤ, p = k) :
    a ≠ 0 ∧ 0 < |x| ∧ (a * x ^ n) ^ p = |a| ^ p * |x| ^ (n * p) := by
  have h1 := RealRule.pos_of_not_int hp h
  have ha := left_ne_zero_of_mul h1.ne'
  have hx0 : 0 < |x| := abs_pos.2 (hx.elim (fun h => h.ne') fun h => h.1)
  refine ⟨ha, hx0, ?_⟩
  have e : |x ^ n| = |x| ^ n := by
    rcases hx with hx | ⟨-, k, rfl⟩
    · rw [abs_of_pos (Real.rpow_pos_of_pos hx n), abs_of_pos hx]
    · rw [Real.rpow_intCast, Real.rpow_intCast, abs_zpow]
  rw [← abs_of_pos h1, abs_mul, e, Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hx0.le _),
    Real.rpow_mul hx0.le]

theorem sqrt_withExt (E : Ext ℝ) (u : ℝ) :
    (Interp.real.withExt E).root u 2 = √u := rfl

theorem rootDefined_withExt (E : Ext ℝ) (u : ℝ) :
    (Interp.real.withExt E).rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.withExt, Interp.real, intValue_real_two]

theorem three_halves_ne_int : ¬ ∃ k : ℤ, (3 : ℝ) * 2⁻¹ = k := by
  rintro ⟨k, h⟩
  have : (3 : ℝ) = 2 * k := by linarith
  have : (3 : ℤ) = 2 * k := by exact_mod_cast this
  omega

/-- `∫ √(b x² + c x⁴) dx = (b x² + c x⁴) ^ (3/2) / (3 c x³)`, where the radicand is positive. -/
theorem hasDerivAt_three_halves {b c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0)
    (h : 0 < b * t ^ 2 + c * t ^ 4) :
    HasDerivAt (fun x => (b * x ^ 2 + c * x ^ 4) ^ ((3 : ℝ) * 2⁻¹) * (3 * c * x ^ 3)⁻¹)
      √(b * t ^ 2 + c * t ^ 4) t := by
  have d : HasDerivAt (fun x => b * x ^ 2 + c * x ^ 4) (b * (2 * t) + c * (4 * t ^ 3)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul b).add ((hasDerivAt_pow 4 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have d3 : HasDerivAt (fun x => 3 * c * x ^ 3) (3 * c * (3 * t ^ 2)) t := by
    refine ((hasDerivAt_pow 3 t).const_mul (3 * c)).congr_deriv ?_
    push_cast
    ring
  have h0 : 3 * c * t ^ 3 ≠ 0 := by positivity
  refine ((d.rpow_const (p := 3 * 2⁻¹) (.inl h.ne')).mul (d3.inv h0)).congr_deriv ?_
  have e1 : (3 : ℝ) * 2⁻¹ - 1 = 1 / 2 := by norm_num
  have e2 : (b * t ^ 2 + c * t ^ 4) ^ ((3 : ℝ) * 2⁻¹) =
      (b * t ^ 2 + c * t ^ 4) * √(b * t ^ 2 + c * t ^ 4) := by
    rw [show (3 : ℝ) * 2⁻¹ = 1 + 1 / 2 by norm_num, Real.rpow_add h, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  simp only [Pi.inv_apply]
  rw [e1, e2, ← Real.sqrt_eq_rpow]
  generalize √(b * t ^ 2 + c * t ^ 4) = q
  field_simp
  ring

/-- Where `b v² + c v⁴ ≥ 0` for all `v` around `t ≠ 0`, with `c ≠ 0`, it is positive at `t`. -/
theorem quartic_pos_of_near {b c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, 0 ≤ b * v ^ 2 + c * v ^ 4) : 0 < b * t ^ 2 + c * t ^ 4 := by
  refine lt_of_le_of_ne h.self_of_nhds fun h0 => ?_
  have d : HasDerivAt (fun x => b * x ^ 2 + c * x ^ 4) (b * (2 * t) + c * (4 * t ^ 3)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul b).add ((hasDerivAt_pow 4 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have hm : IsLocalMin (fun x => b * x ^ 2 + c * x ^ 4) t := by
    filter_upwards [h] with v hv
    rw [← h0]
    exact hv
  have h1 := hm.hasDerivAt_eq_zero d
  have h2 : b * t ^ 2 = -(c * t ^ 4) := by linarith
  have h3 : 2 * c * t ^ 4 = 0 := by linear_combination t * h1 - 2 * h2
  exact absurd h3 (by positivity)

end OSR.Toolkit
