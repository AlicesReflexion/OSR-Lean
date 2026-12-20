module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import OSR.Interp
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The principal complex arctangent away from its two imaginary-axis cuts. -/

namespace OSR

open Complex

/-- The logarithm in Mathlib's arctangent definition avoids its cut exactly
off the imaginary rays starting at `I` and `-I`, including the endpoints. -/
theorem arctan_log_mem_slitPlane_iff (z : ℂ) :
    (1 + z * I) / (1 - z * I) ∈ slitPlane ↔
      z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1) := by
  by_cases hx : z.re = 0
  · have hzI : z * I = -(z.im : ℂ) := by
      apply Complex.ext <;> simp [hx]
    rw [hzI]
    simp only [← sub_eq_add_neg, sub_neg_eq_add, hx, ne_eq, not_true_eq_false, false_or]
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_add, ← ofReal_div, ofReal_mem_slitPlane,
      div_pos_iff]
    constructor
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      exact Or.inl ⟨by linarith, by linarith⟩
  · refine iff_of_true (mem_slitPlane_iff.mpr (Or.inr ?_)) (Or.inl hx)
    have hd : 1 - z * I ≠ 0 := by
      intro he
      apply hx
      simpa [mul_I_im] using congrArg (fun w : ℂ => -w.im) he
    have him : ((1 + z * I) / (1 - z * I)).im = 2 * z.re / normSq (1 - z * I) := by
      rw [Complex.div_im]
      simp only [add_im, sub_im, add_re, sub_re, one_im, one_re, mul_I_re, mul_I_im]
      ring
    rw [him]
    exact div_ne_zero (mul_ne_zero (by norm_num) hx) (normSq_pos.mpr hd).ne'

/-- Derivative of Mathlib's principal complex arctangent on the cut complement. -/
theorem hasStrictDerivAt_complexArctan {z : ℂ}
    (hz : z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1)) :
    HasStrictDerivAt Complex.arctan (1 / (1 + z ^ 2)) z := by
  have hlog := (arctan_log_mem_slitPlane_iff z).mpr hz
  obtain ⟨hp, hm⟩ := div_ne_zero_iff.mp (slitPlane_ne_zero hlog)
  have hnum : HasStrictDerivAt (fun w : ℂ => 1 + w * I) I z := by
    simpa using (((hasStrictDerivAt_id z).mul_const I).const_add 1)
  have hden : HasStrictDerivAt (fun w : ℂ => 1 - w * I) (-I) z := by
    simpa using (((hasStrictDerivAt_id z).mul_const I).const_sub 1)
  have hprod : (1 + z * I) * (1 - z * I) = 1 + z ^ 2 := by
    ring_nf
    simp [I_sq]
  have hdiff := ((hnum.div hden hm).clog hlog).const_mul (-I / 2)
  unfold Complex.arctan
  convert hdiff using 1
  rw [← hprod]
  have htop : I * (1 - z * I) - (1 + z * I) * -I = 2 * I := by ring
  dsimp
  rw [htop]
  field_simp
  ring_nf
  simp [I_sq]

/-! Mathematica's principal arctangent `OSR.FnC.arctan`, the complex interpretation of
`transc1#arctan`. -/

/-- Off the two imaginary-axis cuts both logarithms of `FnC.arctan` are analytic. -/
theorem fnArctan_slitPlane {z : ℂ} (hz : z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1)) :
    1 - I * z ∈ slitPlane ∧ 1 + I * z ∈ slitPlane := by
  simp only [mem_slitPlane_iff, sub_re, add_re, one_re, mul_re, I_re, I_im, sub_im, add_im, one_im,
    mul_im, zero_mul, one_mul, zero_sub, zero_add, sub_zero, add_zero]
  rcases hz with h | ⟨h₁, h₂⟩
  · exact ⟨Or.inr (neg_ne_zero.mpr h), Or.inr h⟩
  · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩

theorem hasStrictDerivAt_fnArctan {z : ℂ} (h₁ : 1 - I * z ∈ slitPlane) (h₂ : 1 + I * z ∈ slitPlane) :
    HasStrictDerivAt FnC.arctan (1 / (1 + z ^ 2)) z := by
  have hm : HasStrictDerivAt (fun w : ℂ => 1 - I * w) (-I) z := by
    simpa using ((hasStrictDerivAt_id z).const_mul I).const_sub 1
  have hp : HasStrictDerivAt (fun w : ℂ => 1 + I * w) I z := by
    simpa using ((hasStrictDerivAt_id z).const_mul I).const_add 1
  have h := ((hm.clog h₁).sub (hp.clog h₂)).const_mul (I / 2)
  have a0 := slitPlane_ne_zero h₁
  have b0 := slitPlane_ne_zero h₂
  have hprod : (1 - I * z) * (1 + I * z) = 1 + z ^ 2 := by
    linear_combination (-z ^ 2) * I_sq
  have hq : 1 + z ^ 2 ≠ 0 := by rw [← hprod]; exact mul_ne_zero a0 b0
  have hI : I / 2 * (-2 * I) = 1 := by
    rw [show I / 2 * (-2 * I) = -(I * I) by ring, I_mul_I, neg_neg]
  have e : I / 2 * (-I / (1 - I * z) - I / (1 + I * z)) = 1 / (1 + z ^ 2) := by
    rw [div_sub_div _ _ a0 b0, show -I * (1 + I * z) - (1 - I * z) * I = -2 * I by ring,
      mul_div_assoc', hI, hprod]
  unfold FnC.arctan
  convert h using 1
  exact e.symm

/-- Derivative of `FnC.arctan` off its cuts. -/
theorem hasStrictDerivAt_fnArctan_of_off_cuts {z : ℂ} (hz : z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1)) :
    HasStrictDerivAt FnC.arctan (1 / (1 + z ^ 2)) z :=
  hasStrictDerivAt_fnArctan (fnArctan_slitPlane hz).1 (fnArctan_slitPlane hz).2

/-- `tan (arctan z) = z` away from `±i`. -/
theorem tan_fnArctan {z : ℂ} (h₁ : z ≠ I) (h₂ : z ≠ -I) : Complex.tan (FnC.arctan z) = z := by
  have z₁ : 1 + z * I ≠ 0 := by
    contrapose h₁
    rw [add_eq_zero_iff_neg_eq, ← div_eq_iff I_ne_zero, div_I, neg_one_mul, neg_neg] at h₁
    exact h₁.symm
  have z₂ : 1 - z * I ≠ 0 := by
    contrapose h₂
    rw [sub_eq_zero, ← div_eq_iff I_ne_zero, div_I, one_mul] at h₂
    exact h₂.symm
  unfold Complex.tan Complex.sin Complex.cos
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ two_ne_zero, ← div_mul_eq_mul_div,
    ← mul_div_mul_right _ _ (exp_ne_zero (FnC.arctan z * I)), sub_mul, add_mul,
    ← exp_add, neg_mul, neg_add_cancel, exp_zero, ← exp_add, ← two_mul]
  have key : exp (2 * (FnC.arctan z * I)) = (1 + z * I) / (1 - z * I) := by
    have : 2 * (FnC.arctan z * I) = log (1 + z * I) - log (1 - z * I) := by
      unfold FnC.arctan
      rw [show I * z = z * I from mul_comm _ _]
      ring_nf; simp [I_sq]
    rw [this, exp_sub, exp_log z₁, exp_log z₂]
  rw [key, ← mul_div_mul_right _ _ z₂, sub_mul, add_mul, div_mul_cancel₀ _ z₂, one_mul,
    show _ / _ * I = -(I * I) * z by ring, I_mul_I, neg_neg, one_mul]

/-- Where `1 ± i z` have positive real parts, `FnC.arctan` is Mathlib's arctangent. -/
theorem fnArctan_eq_arctan {z : ℂ} (h₁ : 0 < (1 + z * I).re) (h₂ : 0 < (1 - z * I).re) :
    FnC.arctan z = Complex.arctan z := by
  have n₁ : 1 + z * I ≠ 0 := fun h => by simp [h] at h₁
  have n₂ : 1 - z * I ≠ 0 := fun h => by simp [h] at h₂
  have a₁ : |arg (1 + z * I)| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₁)
  have a₂ : |arg (1 - z * I)| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₂)
  have hπ₂ : arg (1 - z * I) ≠ Real.pi := by
    intro h; rw [h, abs_of_pos Real.pi_pos] at a₂; linarith [Real.pi_pos]
  have hsplit : log ((1 + z * I) / (1 - z * I)) = log (1 + z * I) - log (1 - z * I) := by
    have hc : arg (1 + z * I) + arg (1 - z * I)⁻¹ ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [arg_inv, if_neg hπ₂]
      have := abs_lt.mp a₁; have := abs_lt.mp a₂
      constructor <;> linarith [Real.pi_pos]
    rw [div_eq_mul_inv, (log_mul_eq_add_log_iff n₁ (inv_ne_zero n₂)).mpr hc, log_inv _ hπ₂,
      ← sub_eq_add_neg]
  unfold FnC.arctan Complex.arctan
  rw [hsplit, show I * z = z * I from mul_comm _ _]
  ring

/-- On the reals `FnC.arctan` is the real arctangent. -/
theorem ofReal_arctan_fnArctan (x : ℝ) : (Real.arctan x : ℂ) = FnC.arctan x := by
  rw [Complex.ofReal_arctan, fnArctan_eq_arctan] <;> simp

end OSR
