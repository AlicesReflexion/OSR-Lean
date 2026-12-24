module

public import OSR.Semantics
public import OSR.FractionalPower.ComplexArccosh
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.EllipticPiComplex

@[expose] public section

/-!
# The inverse functions and the square root over ℂ: the properties of the dictionaries

Obligations of the registry (`OSR/Semantics.lean`) for `transc1#arcsin`, `arccos`, `arcsinh`,
`arccosh`, `arctanh`, `arctan`, and `arith1#root` over ℂ: the CMPs of the content dictionary off the
branch cuts, and the agreement with the real functions.  No rule imports this module, so a change
here checks no rule again.
-/

namespace OSR.MappingEvidence

open Complex OSR

/-! ### Square root -/

/-- On the nonnegative reals the principal square root is the real one. -/
theorem root_ofReal {x : ℝ} (h : 0 ≤ x) : FnC.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [FnC.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow h]
  norm_num

theorem sqrt_sq (z : ℂ) : FnC.sqrt z ^ 2 = z := OSR.Registry.complex_root_cmp z

theorem arg_lt_of_re_pos {w : ℂ} (hw : 0 < w.re) : -(Real.pi / 2) < w.arg ∧ w.arg < Real.pi / 2 :=
  abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))

theorem sqrt_eq_of_sq {w z : ℂ} (hw : 0 < w.re) (h : w ^ 2 = z) : FnC.sqrt z = w := by
  have h0 : w ≠ 0 := fun h0 => by simp [h0] at hw
  have h1 := sqrt_sq z
  rw [← h] at h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · rw [← h, h2]
  · have h3 : z ∈ slitPlane := by
      rw [← h, Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, pow_ne_zero 2 h0⟩
      have ha := arg_lt_of_re_pos hw
      rw [sq, Complex.arg_mul h0 h0 ⟨by linarith, by linarith⟩]
      linarith
    have h4 := Toolkit.sqrt_pos_re h3
    rw [← h, h2, Complex.neg_re] at h4
    linarith

/-! ### `arcsin` and `arccos` -/

theorem arcsin_cmp1 (z : ℂ) : FnC.arcsin z = -I * log (FnC.sqrt (1 - z ^ 2) + I * z) := by
  rw [FnC.arcsin, add_comm]

/-- The complex function extends the real one. -/
theorem arcsin_ofReal {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    FnC.arcsin (x : ℂ) = (Real.arcsin x : ℂ) := by
  have hs : (1 : ℂ) - (x : ℂ) ^ 2 = ((1 - x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hc : FnC.sqrt (1 - (x : ℂ) ^ 2) = Complex.cos (Real.arcsin x : ℝ) := by
    rw [hs, root_ofReal (by nlinarith), ← Real.cos_arcsin, Complex.ofReal_cos]
  have hx : Complex.sin (Real.arcsin x : ℝ) = (x : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_arcsin h1 h2]
  have hp := Real.pi_pos
  have h3 := Real.neg_pi_div_two_le_arcsin x
  have h4 := Real.arcsin_le_pi_div_two x
  have he : I * (x : ℂ) + FnC.sqrt (1 - (x : ℂ) ^ 2) = exp ((Real.arcsin x : ℝ) * I) := by
    rw [hc, Complex.exp_mul_I, hx]; ring
  rw [FnC.arcsin, he, Complex.log_exp (by simp; linarith) (by simp; linarith)]
  linear_combination (-(Real.arcsin x : ℂ)) * I_sq

theorem arcsin_cmp2 {x : ℝ} (h1 : -(Real.pi / 2) ≤ x) (h2 : x ≤ Real.pi / 2) :
    FnC.arcsin (Complex.sin x) = x := by
  rw [← Complex.ofReal_sin, arcsin_ofReal (Real.neg_one_le_sin x) (Real.sin_le_one x),
    Real.arcsin_sin h1 h2]

/-- The complex function extends the real one. -/
theorem arccos_ofReal {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    FnC.arccos (x : ℂ) = (Real.arccos x : ℂ) := by
  rw [FnC.arccos, arcsin_ofReal h1 h2, Real.arccos]; push_cast; ring

theorem arccos_cmp2 {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ Real.pi) :
    FnC.arccos (Complex.cos x) = x := by
  rw [← Complex.ofReal_cos, arccos_ofReal (Real.neg_one_le_cos x) (Real.cos_le_one x),
    Real.arccos_cos h1 h2]

theorem arcsin_argument_mul (z : ℂ) :
    (I * z + FnC.sqrt (1 - z ^ 2)) * (FnC.sqrt (1 - z ^ 2) - I * z) = 1 := by
  linear_combination sqrt_sq (1 - z ^ 2) - z ^ 2 * I_sq

/-- Off the cuts, `i z + √(1 - z²)` has a positive real part. -/
theorem arcsin_argument_re {z : ℂ} (h : 1 - z ^ 2 ∈ slitPlane) :
    0 < (I * z + FnC.sqrt (1 - z ^ 2)).re := by
  have h1 := Toolkit.arcsin_strip h
  have hr : (FnC.arcsin z).re = arg (I * z + FnC.sqrt (1 - z ^ 2)) := by
    rw [FnC.arcsin, ← Complex.log_im, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  rw [hr, Complex.abs_arg_lt_pi_div_two_iff] at h1
  exact h1.resolve_right (left_ne_zero_of_mul_eq_one (arcsin_argument_mul z))

theorem arccos_cmp1 {z : ℂ} (h : 1 - z ^ 2 ∈ slitPlane) :
    FnC.arccos z = -I * log (z + I * FnC.sqrt (1 - z ^ 2)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = I * z + FnC.sqrt (1 - z ^ 2) := ⟨_, rfl⟩
  have hp : 0 < w.re := hw ▸ arcsin_argument_re h
  have h0 : w ≠ 0 := fun h0 => by simp [h0] at hp
  have ha := arg_lt_of_re_pos hp
  have hpi := Real.pi_pos
  have hinv : FnC.sqrt (1 - z ^ 2) - I * z = w⁻¹ :=
    eq_inv_of_mul_eq_one_right (hw ▸ arcsin_argument_mul z)
  have hm : z + I * FnC.sqrt (1 - z ^ 2) = I * w⁻¹ := by
    rw [← hinv]; linear_combination z * I_sq
  have hl : log (I * w⁻¹) = log I + log w⁻¹ := by
    refine (Complex.log_mul_eq_add_log_iff I_ne_zero (inv_ne_zero h0)).2 ?_
    rw [Complex.arg_I, Complex.arg_inv, ite_eq_right (by linarith)]
    constructor <;> linarith
  rw [hm, hl, Complex.log_inv _ (by linarith), Complex.log_I, FnC.arccos, FnC.arcsin, ← hw]
  linear_combination ((Real.pi : ℂ) / 2) * I_sq

/-! ### `arcsinh` -/

theorem arcsinh_cmp1 (z : ℂ) : FnC.arcsinh z = log (z + FnC.sqrt (1 + z ^ 2)) := by
  rw [FnC.arcsinh, add_comm (z ^ 2)]

/-- The complex function extends the real one. -/
theorem arcsinh_ofReal (x : ℝ) : FnC.arcsinh (x : ℂ) = (Real.arsinh x : ℂ) := by
  have h1 : (x : ℂ) ^ 2 + 1 = ((1 + x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : 0 ≤ x + √(1 + x ^ 2) := by
    have := Real.abs_le_sqrt (show x ^ 2 ≤ 1 + x ^ 2 by linarith)
    linarith [neg_abs_le x]
  rw [FnC.arcsinh, h1, root_ofReal (by positivity), Real.arsinh, Complex.ofReal_log h2]
  push_cast; rfl

theorem arcsinh_cmp2 {z : ℂ} (h : z ^ 2 + 1 ∈ slitPlane) :
    FnC.arcsinh z = -I * FnC.arcsin (I * z) := by
  have e : 1 - (I * z) ^ 2 = z ^ 2 + 1 := by linear_combination (-z ^ 2) * I_sq
  have hp := arcsin_argument_re (z := I * z) (e ▸ h)
  have ha := arg_lt_of_re_pos hp
  have hinv := eq_inv_of_mul_eq_one_right (arcsin_argument_mul (I * z))
  have hm : z + FnC.sqrt (z ^ 2 + 1) = (I * (I * z) + FnC.sqrt (1 - (I * z) ^ 2))⁻¹ := by
    rw [← hinv, e]; linear_combination z * I_sq
  rw [FnC.arcsinh, hm, Complex.log_inv _ (by linarith [Real.pi_pos]), FnC.arcsin]
  linear_combination (-log (I * (I * z) + FnC.sqrt (1 - (I * z) ^ 2))) * I_sq

/-! ### `arctanh` -/

/-- The logarithm of a quotient whose terms have arguments less than `π` apart. -/
theorem log_div_of_arg {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h1 : v.arg ≠ Real.pi)
    (h2 : |u.arg - v.arg| < Real.pi) : log (u / v) = log u - log v := by
  obtain ⟨h3, h4⟩ := abs_lt.1 h2
  rw [div_eq_mul_inv, (Complex.log_mul_eq_add_log_iff hu (inv_ne_zero hv)).2, Complex.log_inv _ h1,
    sub_eq_add_neg]
  rw [Complex.arg_inv, ite_eq_right h1]
  constructor <;> linarith

/-- `1 + z` and `1 - z` are not on opposite rays from `0`, unless `z` is on a cut. -/
theorem arg_one_add_sub_lt {z : ℂ} (h1 : 1 + z ∈ slitPlane) (h2 : 1 - z ∈ slitPlane) :
    |(1 + z).arg - (1 - z).arg| < Real.pi := by
  -- `(1 + z) + (1 - z) = 2` is on the ray between them
  have n1 := slitPlane_ne_zero h1
  have n2 := slitPlane_ne_zero h2
  have p1 := Complex.arg_mem_Ioc (1 + z)
  have p2 := Complex.arg_mem_Ioc (1 - z)
  have q1 := (Complex.mem_slitPlane_iff_arg.1 h1).1
  have q2 := (Complex.mem_slitPlane_iff_arg.1 h2).1
  obtain ⟨a, ha⟩ : ∃ a, a = (1 + z).arg := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (1 - z).arg := ⟨_, rfl⟩
  have r1 : 0 < ‖1 + z‖ := norm_pos_iff.2 n1
  have r2 : 0 < ‖1 - z‖ := norm_pos_iff.2 n2
  have hs1 : ‖1 + z‖ * Real.sin a = z.im := by rw [ha, Complex.norm_mul_sin_arg]; simp
  have hs2 : ‖1 - z‖ * Real.sin b = -z.im := by rw [hb, Complex.norm_mul_sin_arg]; simp
  have hc1 : ‖1 + z‖ * Real.cos a = 1 + z.re := by rw [ha, Complex.norm_mul_cos_arg]; simp
  have hc2 : ‖1 - z‖ * Real.cos b = 1 - z.re := by rw [hb, Complex.norm_mul_cos_arg]; simp
  have hs : ‖1 + z‖ * ‖1 - z‖ * Real.sin (a - b) = 2 * z.im := by
    rw [Real.sin_sub]
    linear_combination ‖1 - z‖ * Real.cos b * hs1 - ‖1 + z‖ * Real.cos a * hs2 + z.im * hc2 + z.im * hc1
  rw [← ha] at p1 q1 ⊢
  rw [← hb] at p2 q2 ⊢
  have p1' := lt_of_le_of_ne p1.2 q1
  have p2' := lt_of_le_of_ne p2.2 q2
  by_contra hc
  rcases le_abs.1 (not_lt.1 hc) with hc | hc
  · -- `a > 0 > b`, so `z.im > 0`, but the sine of `a - b` is not positive
    have ha0 : 0 < a := by linarith [p2.1]
    have h3 := Real.sin_pos_of_pos_of_lt_pi ha0 p1'
    have h4 : Real.sin (a - b) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [p2.1]) (by linarith)
    nlinarith [mul_pos r1 h3, mul_nonneg (mul_pos r1 r2).le (neg_nonneg.2 h4)]
  · have hb0 : 0 < b := by linarith [p1.1]
    have h3 := Real.sin_pos_of_pos_of_lt_pi hb0 p2'
    have h4 : 0 ≤ Real.sin (a - b) := by
      rw [← Real.sin_add_two_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [p1.1]) (by linarith)
    nlinarith [mul_pos r2 h3, mul_nonneg (mul_pos r1 r2).le h4]

/-- Off the cuts the two logarithms of the definition are one (DLMF 4.37.24). -/
theorem arctanh_log {z : ℂ} (h1 : 1 + z ∈ slitPlane) (h2 : 1 - z ∈ slitPlane) :
    FnC.arctanh z = 1 / 2 * log ((1 + z) / (1 - z)) := by
  rw [log_div_of_arg (slitPlane_ne_zero h1) (slitPlane_ne_zero h2)
    (Complex.mem_slitPlane_iff_arg.1 h2).1 (arg_one_add_sub_lt h1 h2), FnC.arctanh]
  ring

theorem arctanh_cmp2 {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    FnC.arctanh (x : ℂ) = 1 / 2 * log ((1 + x) / (1 - x)) :=
  arctanh_log (.inl (by simp; linarith)) (.inl (by simp; linarith))

/-- The complex function extends the real one. -/
theorem arctanh_ofReal {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    FnC.arctanh (x : ℂ) = (Real.artanh x : ℂ) := by
  have h : (0 : ℝ) ≤ (1 + x) / (1 - x) := div_nonneg (by linarith) (by linarith)
  rw [arctanh_cmp2 h1 h2, Real.artanh_eq_half_log (Set.mem_Icc.2 ⟨h1.le, h2.le⟩)]
  push_cast [Complex.ofReal_log h]
  rfl

theorem arctanh_cmp1 {z : ℂ} (h1 : 1 + z ∈ slitPlane) (h2 : 1 - z ∈ slitPlane) :
    FnC.arctanh z = -I * Complex.arctan (I * z) := by
  have e1 : 1 + I * z * I = 1 - z := by linear_combination z * I_sq
  have e2 : 1 - I * z * I = 1 + z := by linear_combination (-z) * I_sq
  have hn : log ((1 - z) / (1 + z)) = log (1 - z) - log (1 + z) :=
    log_div_of_arg (slitPlane_ne_zero h2) (slitPlane_ne_zero h1)
      (Complex.mem_slitPlane_iff_arg.1 h1).1 (by rw [abs_sub_comm]; exact arg_one_add_sub_lt h1 h2)
  rw [Complex.arctan, e1, e2, hn, FnC.arctanh]
  linear_combination (-(1 / 2) * (log (1 - z) - log (1 + z))) * I_sq

/-! ### `arccosh` -/

theorem arccosh_cmp1 {z : ℂ} (h : z - 1 ∈ slitPlane) :
    FnC.arccosh z = 2 * log (FnC.sqrt ((z + 1) / 2) + FnC.sqrt ((z - 1) / 2)) := by
  have hz : z + 1 ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff] at h ⊢
    simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero] at h ⊢
    exact h.imp_left fun h => by linarith
  have half : ∀ w : ℂ, w ∈ slitPlane → w / 2 ∈ slitPlane := fun w hw => by
    rw [Complex.mem_slitPlane_iff] at hw ⊢
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im]
    exact hw.imp (fun h => by linarith) fun h => by simpa using h
  obtain ⟨a, ha⟩ : ∃ a, a = FnC.sqrt ((z + 1) / 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = FnC.sqrt ((z - 1) / 2) := ⟨_, rfl⟩
  have a1 : 0 < a.re := ha ▸ Toolkit.sqrt_pos_re (half _ hz)
  have b1 : 0 < b.re := hb ▸ Toolkit.sqrt_pos_re (half _ h)
  have a2 : a ^ 2 = (z + 1) / 2 := ha ▸ sqrt_sq _
  have b2 : b ^ 2 = (z - 1) / 2 := hb ▸ sqrt_sq _
  have r2 : (0 : ℝ) < √2 := by positivity
  have s2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have p1 : FnC.sqrt (z + 1) = (√2 : ℝ) * a :=
    sqrt_eq_of_sq (by rw [Complex.re_ofReal_mul]; positivity) (by rw [mul_pow, s2, a2]; ring)
  have p2 : FnC.sqrt (z - 1) = (√2 : ℝ) * b :=
    sqrt_eq_of_sq (by rw [Complex.re_ofReal_mul]; positivity) (by rw [mul_pow, s2, b2]; ring)
  have hs : z + FnC.sqrt (z - 1) * FnC.sqrt (z + 1) = (a + b) * (a + b) := by
    rw [p1, p2]; linear_combination a * b * s2 - a2 - b2
  have hr : 0 < (a + b).re := by simpa using add_pos a1 b1
  have h0 : a + b ≠ 0 := fun h0 => by simp [h0] at hr
  have har := arg_lt_of_re_pos hr
  rw [FnC.arccosh, ← ha, ← hb, hs,
    (Complex.log_mul_eq_add_log_iff h0 h0).2 ⟨by linarith, by linarith⟩]
  ring

/-- CMP 2 of `transc1#arccosh`, `arccosh z = i (π - arccos z)`, contradicts CMP 1: with
`cosh (arccosh z) = z` and `cos (arccos z) = z` it gives `z = -z`.  So it holds at no `z ≠ 0`. -/
theorem arccosh_cmp2_false {z a c : ℂ} (h0 : z ≠ 0) (ha : Complex.cosh a = z)
    (hc : Complex.cos c = z) : a ≠ I * (Real.pi - c) := fun h => by
  have h1 : Complex.cosh (I * (Real.pi - c)) = -z := by
    rw [mul_comm, Complex.cosh_mul_I, Complex.cos_pi_sub, hc]
  rw [h, h1] at ha
  exact h0 (by linear_combination (-1 / 2 : ℂ) * ha)

/-! ### `arctan` -/

/-- Off the cuts Mathlib's function is the one of CMP 1. -/
theorem arctan_cmp1 {z : ℂ} (h : 1 + z ^ 2 ∈ slitPlane) :
    Complex.arctan z = I / 2 * log ((1 - I * z) / (1 + I * z)) := by
  have hm := (Toolkit.arctan_argument_mem h).2
  have e : (1 - I * z) / (1 + I * z) = ((1 + z * I) / (1 - z * I))⁻¹ := by
    rw [inv_div, mul_comm I z]
  rw [e, Complex.log_inv _ (Complex.mem_slitPlane_iff_arg.1 hm).1, Complex.arctan]
  ring

/-- On both cuts, `z = i y` with `|y| > 1`, the value of CMP 1 is Mathlib's minus `π`. -/
theorem arctan_cmp1_on_cut {y : ℝ} (h : 1 < |y|) :
    I / 2 * log ((1 - I * (y * I)) / (1 + I * (y * I))) = Complex.arctan (y * I) - Real.pi := by
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - y) / (1 + y) := ⟨_, rfl⟩
  have hy : r < 0 := by
    rw [hr]
    rcases lt_abs.1 h with h | h
    · exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    · exact div_neg_of_pos_of_neg (by linarith) (by linarith)
  have e1 : (1 + (y * I) * I) / (1 - (y * I) * I) = (r : ℂ) := by
    rw [hr, mul_assoc, I_mul_I]; push_cast; ring
  have e2 : (1 - I * (y * I)) / (1 + I * (y * I)) = ((r⁻¹ : ℝ) : ℂ) := by
    rw [mul_comm I, ← inv_div, e1, Complex.ofReal_inv]
  have l : ∀ s : ℝ, s < 0 → log (s : ℂ) = (Real.log s : ℂ) + Real.pi * I := fun s hs => by
    rw [Complex.log, Complex.arg_ofReal_of_neg hs, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  rw [e2, Complex.arctan, e1, l _ (inv_neg''.2 hy), l _ hy, Real.log_inv]
  push_cast
  linear_combination (Real.pi : ℂ) * I_sq

theorem arctan_cmp2 {x : ℝ} (h1 : -(Real.pi / 2) < x) (h2 : x < Real.pi / 2) :
    Complex.arctan (Complex.tan x) = x := by
  rw [← Complex.ofReal_tan, ← Complex.ofReal_arctan, Real.arctan_tan h1 h2]

end OSR.MappingEvidence
