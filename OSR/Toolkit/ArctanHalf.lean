module

public import OSR.Toolkit.ConjugatePowers

@[expose] public section

/-!
# `arctan (v ± √(v² + 1))` over ℂ

`arctan (v + s √(v² + 1)) = π s/4 + arctan(v)/2` and `arctan (1/(v + s √(v² + 1))) = π s/4 - arctan(v)/2` for `s = ±1`, wherever
the square root has a value and `v² + 1 ≠ 0`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- The arctangent as a logarithm of `(1 + i z)/(1 - i z)`, where that is `s i e^l`. -/
private theorem arctan_of_exp {z l s : ℂ} (hs : s ^ 2 = 1) (hl : |l.im| < Real.pi / 2) (hz : 1 - z * Complex.I ≠ 0)
    (h : 1 + z * Complex.I = s * Complex.I * Complex.exp l * (1 - z * Complex.I)) :
    Complex.arctan z = Real.pi * s * 4⁻¹ + -(Complex.I * 2⁻¹) * l := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hl
  have e : (1 + z * Complex.I) / (1 - z * Complex.I) = Complex.exp (s * (Real.pi / 2 * Complex.I) + l) := by
    rw [h, Complex.exp_add, mul_div_cancel_right₀ _ hz]
    congr 1
    rcases mul_self_eq_one_iff.1 ((sq s).symm.trans hs) with rfl | rfl
    · rw [one_mul, one_mul, Complex.exp_pi_div_two_mul_I]
    · rw [neg_one_mul, neg_one_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hi : (s * (Real.pi / 2 * Complex.I) + l).im = s.re * (Real.pi / 2) + l.im := by
    rcases mul_self_eq_one_iff.1 ((sq s).symm.trans hs) with rfl | rfl <;> simp
  have hb : -Real.pi < (s * (Real.pi / 2 * Complex.I) + l).im ∧ (s * (Real.pi / 2 * Complex.I) + l).im ≤ Real.pi := by
    rw [hi]
    rcases mul_self_eq_one_iff.1 ((sq s).symm.trans hs) with rfl | rfl <;> simp <;> constructor <;> linarith
  rw [Complex.arctan, e, Complex.log_exp hb.1 hb.2]
  linear_combination -(s * Real.pi * 4⁻¹) * Complex.I_sq

theorem arctan_add_root {v s : ℂ} (hs : s ^ 2 = 1) (h : v ^ 2 + 1 ∈ Complex.slitPlane) :
    v ≠ Complex.I ∧ v ≠ -Complex.I ∧
      Complex.arctan (v + s * FnC.sqrt (v ^ 2 + 1)) = Real.pi * s * 4⁻¹ + 2⁻¹ * Complex.arctan v ∧
      Complex.arctan (v + s * FnC.sqrt (v ^ 2 + 1))⁻¹ = Real.pi * s * 4⁻¹ - 2⁻¹ * Complex.arctan v := by
  obtain ⟨A, B, hA, hB⟩ : ∃ A B : ℂ, A = 1 + v * Complex.I ∧ B = 1 - v * Complex.I := ⟨_, _, rfl, rfl⟩
  have hAB : A * B = v ^ 2 + 1 := by rw [hA, hB]; linear_combination -v ^ 2 * Complex.I_sq
  obtain ⟨sA, sB, -, hd⟩ := slitPlane_conjugate (u := A) (v := B) (by rw [hA, hB]; ring) (hAB ▸ h)
  have A0 := Complex.slitPlane_ne_zero sA
  have B0 := Complex.slitPlane_ne_zero sB
  have J := PowerIdentities.offLog Ext.none
  have e1 : FnC.sqrt (v ^ 2 + 1) = A ^ (2⁻¹ : ℂ) * B ^ (2⁻¹ : ℂ) := by
    have h1 := (J.conj 1 (v * Complex.I) 2⁻¹ J.one (.inl (hA ▸ sA)) (.inl (hB ▸ sB))).2
    rw [← hA, ← hB, hAB] at h1
    exact h1
  obtain ⟨l, hl⟩ : ∃ l, l = 2⁻¹ * (Complex.log A - Complex.log B) := ⟨_, rfl⟩
  have e2 : A ^ (2⁻¹ : ℂ) = Complex.exp l * B ^ (2⁻¹ : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero A0, Complex.cpow_def_of_ne_zero B0, ← Complex.exp_add, hl]
    congr 1
    ring
  have e3 : B ^ (2⁻¹ : ℂ) * B ^ (2⁻¹ : ℂ) = B := by
    rw [← Complex.cpow_add _ _ B0]
    norm_num
  have e4 : FnC.sqrt (v ^ 2 + 1) = Complex.exp l * B := by rw [e1, e2, mul_assoc, e3]
  have e5 : Complex.exp l * Complex.exp l * B = A := by
    rw [← Complex.exp_add, show l + l = Complex.log A - Complex.log B by rw [hl]; ring, Complex.exp_sub, Complex.exp_log A0,
      Complex.exp_log B0]
    field_simp
  have hi : |l.im| < Real.pi / 2 := by
    have : l.im = 2⁻¹ * (Complex.arg A - Complex.arg B) := by
      rw [hl, ← Complex.log_im, ← Complex.log_im, ← Complex.sub_im]
      simp
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    linarith [abs_lt.2 hd]
  have ha : Complex.arctan v = -(Complex.I * 2⁻¹) * (2 * l) := by
    have hb : -Real.pi < (2 * l).im ∧ (2 * l).im ≤ Real.pi := by
      obtain ⟨h1, h2⟩ := abs_lt.1 hi
      have : (2 * l).im = 2 * l.im := by simp
      rw [this]
      constructor <;> linarith
    rw [Complex.arctan, ← hA, ← hB, show A / B = Complex.exp (2 * l) by
      rw [two_mul, Complex.exp_add, ← e5]; field_simp, Complex.log_exp hb.1 hb.2]
    ring
  have x0 := Complex.exp_ne_zero l
  have hv : v = -(Complex.I * 2⁻¹) * (A - B) := by rw [hA, hB]; linear_combination v * Complex.I_sq
  have hAB2 : A + B = 2 := by rw [hA, hB]; ring
  generalize hx : Complex.exp l = x at *
  have hz : (v + s * FnC.sqrt (v ^ 2 + 1)) * Complex.I = 2⁻¹ * (A - B) + s * x * B * Complex.I := by
    rw [e4]
    nth_rewrite 1 [hv]
    linear_combination -(2⁻¹ * (A - B)) * Complex.I_sq
  have f1 : 1 + (v + s * FnC.sqrt (v ^ 2 + 1)) * Complex.I = x * B * (x + s * Complex.I) := by
    rw [hz]; linear_combination -(1 / 2) * hAB2 - e5
  have f2 : 1 - (v + s * FnC.sqrt (v ^ 2 + 1)) * Complex.I = B * (1 - s * Complex.I * x) := by
    rw [hz]; linear_combination -(1 / 2) * hAB2
  have f3 : x + s * Complex.I = s * Complex.I * (1 - s * Complex.I * x) := by
    linear_combination -x * hs + s ^ 2 * x * Complex.I_sq
  have f4 : 1 - s * Complex.I * x ≠ 0 := by
    intro h0
    have h1 : x ^ 2 = -1 := by linear_combination (1 + s * Complex.I * x) * h0 + x ^ 2 * Complex.I ^ 2 * hs + x ^ 2 * Complex.I_sq
    have h2 : A + B = 0 := by rw [← e5]; linear_combination B * h1
    rw [hAB2] at h2
    exact two_ne_zero h2
  have f5 : 1 + (v + s * FnC.sqrt (v ^ 2 + 1)) * Complex.I =
      s * Complex.I * x * (1 - (v + s * FnC.sqrt (v ^ 2 + 1)) * Complex.I) := by rw [f1, f2, f3]; ring
  have f6 : 1 - (v + s * FnC.sqrt (v ^ 2 + 1)) * Complex.I ≠ 0 := f2 ▸ mul_ne_zero B0 f4
  have f7 : v + s * FnC.sqrt (v ^ 2 + 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero, sub_zero, mul_one] at f5
    exact f4 (by rw [← f5, sub_self])
  refine ⟨fun k => A0 (by rw [hA, k]; linear_combination Complex.I_sq), fun k => B0 (by rw [hB, k]; linear_combination Complex.I_sq),
    ?_, ?_⟩
  · rw [arctan_of_exp hs hi f6 (hx.symm ▸ f5), ha]
    ring
  · have s0 : s ≠ 0 := fun h0 => by simp [h0] at hs
    generalize v + s * FnC.sqrt (v ^ 2 + 1) = z at *
    have g1 : 1 - z⁻¹ * Complex.I = z⁻¹ * s * x * (1 - z * Complex.I) := by
      field_simp
      linear_combination -Complex.I * f5 + (z - s * x * (1 - z * Complex.I)) * Complex.I_sq
    have g2 : 1 + z⁻¹ * Complex.I = z⁻¹ * Complex.I * (1 - z * Complex.I) := by
      field_simp
      linear_combination z * Complex.I_sq
    rw [arctan_of_exp hs (l := -l) (by rwa [Complex.neg_im, abs_neg])
      (g1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero f7) s0) x0) f6) (by
        rw [g1, g2, Complex.exp_neg, hx]
        field_simp
        linear_combination -hs), ha]
    ring

end OSR.Toolkit
