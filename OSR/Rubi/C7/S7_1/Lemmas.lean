module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.SymDeriv
public import OSR.Toolkit.Lp66Cx6
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.1: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_1

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp66Cx6_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec239_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec239_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem hasDerivAt_lin (a b t : ℝ) : HasDerivAt (fun w => a + b * w) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

/-- `arsinh (c x)` has derivative `c / sqrt(1 + c^2 x^2)`. -/
theorem integrationRec239_hasDerivAt_arsinh_mul (c t : ℝ) :
    HasDerivAt (fun w => Real.arsinh (c * w)) (c * (Real.sqrt (1 + c ^ 2 * t ^ 2))⁻¹) t := by
  have h := (Real.hasDerivAt_arsinh (c * t)).comp t ((hasDerivAt_id' t).const_mul c)
  refine h.congr_deriv ?_
  rw [mul_pow]; ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec240_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec240_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

/-- `arsinh (c x)` has derivative `c / sqrt(1 + c^2 x^2)`. -/
theorem integrationRec240_hasDerivAt_arsinh_mul (c t : ℝ) :
    HasDerivAt (fun w => Real.arsinh (c * w)) (c * (Real.sqrt (1 + c ^ 2 * t ^ 2))⁻¹) t := by
  have h := (Real.hasDerivAt_arsinh (c * t)).comp t ((hasDerivAt_id' t).const_mul c)
  refine h.congr_deriv ?_
  rw [mul_pow]; ring

/-- With `e = c^2 d` and `d ≥ 0`, `sqrt(d + e x^2) = sqrt d sqrt(1 + c^2 x^2)`. -/
theorem sqrt_factor {c d e : ℝ} (hrel : e = c ^ 2 * d) (hd : 0 ≤ d) (w : ℝ) :
    Real.sqrt (d + e * w ^ 2) = Real.sqrt d * Real.sqrt (1 + c ^ 2 * w ^ 2) := by
  rw [← Real.sqrt_mul hd, hrel]
  congr 1
  ring

end

end OSR.Rubi.S7_1
