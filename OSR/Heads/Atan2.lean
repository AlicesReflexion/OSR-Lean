module

public import OSR.HeadSemantics
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

/-!
# `Atan2`

`Atan2[x, y]` (Mathematica's `ArcTan[x, y]`, `x` first): the angle `θ` with
`x = r cos θ`, `y = r sin θ`, `r = √(x² + y²)`.

Over ℝ it is the angle of the point `(x, y)` in `(-π, π]`, defined for `(x, y) ≠ (0, 0)`.
Over ℂ it is `-i log ((x + i y) / √(x² + y²))` with the principal logarithm and square root,
defined where `x² + y² ≠ 0`.  RUBI uses it only for a constant phase, so its cuts, where the principal
values are kept, never matter to a derivative.  `complexAtan2_ofReal` says that the complex function
extends the real one.

Convention: Mathematica's `ArcTan[x, y]` (reference.wolfram.com/language/ref/ArcTan.html).
Checked numerically with Wolfram Engine 15.0: `ArcTan[x, y]` minus the formula is below `1e-15` at
`(x, y) = (1, 2), (-1.3, 0.4), (-1, -2), (-2, 0), (0, -1.5), (0.7, -0.2), (1.2+0.8i, -0.3+0.5i),
(-1.1-0.6i, 2+0.1i), (0.4i, 1.7-i), (-2+0.3i, -0.5i)`; `ArcTan[0, 0]` is `Indeterminate`.
-/

namespace OSR.Heads

/-- The angle of the point `(x, y)`. -/
noncomputable def realAtan2 (x y : ℝ) : ℝ := Complex.arg ⟨x, y⟩

/-- `√(x² + y²)`, principal. -/
noncomputable def complexRadius (x y : ℂ) : ℂ := FnC.sqrt (x ^ 2 + y ^ 2)

/-- `-i log ((x + i y) / √(x² + y²))`. -/
noncomputable def complexAtan2 (x y : ℂ) : ℂ :=
  -Complex.I * Complex.log ((x + Complex.I * y) / complexRadius x y)

theorem complexRadius_sq (x y : ℂ) : complexRadius x y ^ 2 = x ^ 2 + y ^ 2 := by
  simp [complexRadius, FnC.sqrt]

theorem sqrt_mul_cos_realAtan2 {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    √(x ^ 2 + y ^ 2) * Real.cos (realAtan2 x y) = x := by
  have h0 : (⟨x, y⟩ : ℂ) ≠ 0 := by
    rintro h'
    simp [Complex.ext_iff] at h'
    simp [h'] at h
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  rw [realAtan2, Complex.cos_arg h0, hn, mul_div_cancel₀]
  rw [← hn]; exact norm_ne_zero_iff.2 h0

theorem sqrt_mul_sin_realAtan2 {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    √(x ^ 2 + y ^ 2) * Real.sin (realAtan2 x y) = y := by
  have h0 : (⟨x, y⟩ : ℂ) ≠ 0 := by
    rintro h'
    simp [Complex.ext_iff] at h'
    simp [h'] at h
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  rw [realAtan2, Complex.sin_arg, hn, mul_div_cancel₀]
  rw [← hn]; exact norm_ne_zero_iff.2 h0

/-- `(x + i y)/r` and its inverse `(x - i y)/r` are the exponentials of the angle. -/
theorem exp_complexAtan2 {x y : ℂ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    complexRadius x y * Complex.exp (complexAtan2 x y * Complex.I) = x + Complex.I * y ∧
    complexRadius x y * Complex.exp (-complexAtan2 x y * Complex.I) = x - Complex.I * y := by
  have hr : complexRadius x y ≠ 0 := fun h' => h (by rw [← complexRadius_sq, h']; simp)
  have hf : (x + Complex.I * y) * (x - Complex.I * y) = x ^ 2 + y ^ 2 := by
    linear_combination -y ^ 2 * Complex.I_sq
  have h1 : x + Complex.I * y ≠ 0 := left_ne_zero_of_mul (hf ▸ h)
  have e : complexAtan2 x y * Complex.I =
      Complex.log ((x + Complex.I * y) / complexRadius x y) := by
    rw [complexAtan2]
    linear_combination -Complex.log ((x + Complex.I * y) / complexRadius x y) * Complex.I_sq
  rw [neg_mul, Complex.exp_neg, e, Complex.exp_log (div_ne_zero h1 hr)]
  refine ⟨by field_simp, ?_⟩
  field_simp
  rw [complexRadius_sq, ← hf]

theorem radius_mul_cos_complexAtan2 {x y : ℂ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    complexRadius x y * Complex.cos (complexAtan2 x y) = x := by
  rw [Complex.cos]
  linear_combination ((exp_complexAtan2 h).1 + (exp_complexAtan2 h).2) / 2

theorem radius_mul_sin_complexAtan2 {x y : ℂ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    complexRadius x y * Complex.sin (complexAtan2 x y) = y := by
  rw [Complex.sin]
  linear_combination ((exp_complexAtan2 h).2 - (exp_complexAtan2 h).1) * Complex.I / 2
    - y * Complex.I_sq

/-- The complex function extends the real one. -/
theorem complexAtan2_ofReal {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    complexAtan2 x y = realAtan2 x y := by
  have h0 : (⟨x, y⟩ : ℂ) ≠ 0 := by
    rintro h'
    simp [Complex.ext_iff] at h'
    simp [h'] at h
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  have hr : complexRadius x y = (‖(⟨x, y⟩ : ℂ)‖ : ℂ) := by
    have h2 : ((2⁻¹ : ℝ) : ℂ) = 2⁻¹ := by push_cast; rfl
    rw [complexRadius, FnC.sqrt, hn, Real.sqrt_eq_rpow, one_div, ← h2,
      Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  have hz : (x : ℂ) + Complex.I * y = ⟨x, y⟩ := by
    rw [mul_comm, ← Complex.mk_eq_add_mul_I]
  have hu : (⟨x, y⟩ : ℂ) / (‖(⟨x, y⟩ : ℂ)‖ : ℂ) =
      Complex.exp (Complex.arg ⟨x, y⟩ * Complex.I) := by
    rw [div_eq_iff (by simpa using h0)]
    rw [mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
  rw [complexAtan2, hr, hz, hu, Complex.log_exp (by simpa using Complex.neg_pi_lt_arg _)
    (by simpa using Complex.arg_le_pi _), realAtan2]
  linear_combination -(Complex.arg ⟨x, y⟩ : ℂ) * Complex.I_sq

/-- RUBI's `Atan2[x, y]`. -/
noncomputable def atan2 : HeadSem where
  sym := ⟨"rubi1", "Atan2"⟩
  real := some (.point (fun xs => match xs with | [x, y] => realAtan2 x y | _ => 0)
    (fun xs => match xs with | [x, y] => x ^ 2 + y ^ 2 ≠ 0 | _ => False))
  complex := some (.point (fun xs => match xs with | [x, y] => complexAtan2 x y | _ => 0)
    (fun xs => match xs with | [x, y] => x ^ 2 + y ^ 2 ≠ 0 | _ => False))

end OSR.Heads
