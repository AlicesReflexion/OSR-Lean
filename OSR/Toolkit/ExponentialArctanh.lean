module

public import OSR.Toolkit.ExponentialPowerQuadratic
public import OSR.Toolkit.LinearCombinationFunctions

@[expose] public section
noncomputable section

/-! # `arctanh(a x)` and `arctanh(1/(a x))` have the derivative `a c/(c + d x²)` for `d = -a² c` -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem hasDerivAt_arctanh_quadratic (A : InvCalc I) {a c d t : 𝕜} (hd : a ^ 2 * c + d = 0)
    (h : I.fnDefined .arctanh (a * t)) (u0 : c + d * t ^ 2 ≠ 0) :
    HasDerivAt (fun v => I.fn .arctanh (a * v)) (a * c * (c + d * t ^ 2)⁻¹) t := by
  obtain rfl : d = -(a ^ 2 * c) := by linear_combination hd
  exact ((A.arctanh_at _ h).comp t (by simpa using (hasDerivAt_id' t).const_mul a)).congr_deriv (by
    have e : c + -(a ^ 2 * c) * t ^ 2 = c * (1 + -(a * t) ^ 2) := by ring
    rw [e] at u0 ⊢
    have c0 := left_ne_zero_of_mul u0
    have h1 := right_ne_zero_of_mul u0
    generalize 1 + -(a * t) ^ 2 = z at h1 ⊢
    field_simp)

theorem hasDerivAt_arctanh_inv_quadratic (A : InvCalc I) {a c d t : 𝕜} (hd : a ^ 2 * c + d = 0) (w0 : a * t ≠ 0)
    (h : I.fnDefined .arctanh (a * t)⁻¹) (u0 : c + d * t ^ 2 ≠ 0) :
    HasDerivAt (fun v => I.fn .arctanh (a * v)⁻¹) (a * c * (c + d * t ^ 2)⁻¹) t := by
  obtain rfl : d = -(a ^ 2 * c) := by linear_combination hd
  exact ((A.arctanh_at _ h).comp t ((by simpa using (hasDerivAt_id' t).const_mul a :
    HasDerivAt (fun v => a * v) a t).fun_inv w0)).congr_deriv (by
    have e : c + -(a ^ 2 * c) * t ^ 2 = c * (1 + -(a * t) ^ 2) := by ring
    have e2 : 1 + -(a * t)⁻¹ ^ 2 = -(1 + -(a * t) ^ 2) * ((a * t) ^ 2)⁻¹ := by
      generalize a * t = w at w0 ⊢
      field_simp
      ring
    rw [e] at u0 ⊢
    rw [e2]
    have c0 := left_ne_zero_of_mul u0
    have z0 := right_ne_zero_of_mul u0
    generalize 1 + -(a * t) ^ 2 = z at z0 ⊢
    generalize a * t = w at w0 ⊢
    field_simp)

end OSR.Toolkit
