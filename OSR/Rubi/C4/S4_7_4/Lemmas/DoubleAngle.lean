module

public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-! # Section 4.7.4: products of powers of `cos u` or `sin u` and `sin 2u`, and `cos u + sin u + √sin 2u`

Here `u = a + b x`, and `2u` is written `2 a + 2 b x`. -/

namespace OSR.Rubi.S4_7_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The derivative of `X^r Y^(p + 1)`. -/
theorem hasDerivAt_pow_mul_pow (L : Laws I P) {X Y : 𝕜 → 𝕜} {X' Y' r p t : 𝕜} (hX : HasDerivAt X X' t)
    (hY : HasDerivAt Y Y' t) (h1 : P.powDefined (X t) r) (h2 : P.powDefined (Y t) p) :
    P.powDefined (Y t) (p + 1) ∧ HasDerivAt (fun v => P.pow (X v) r * P.pow (Y v) (p + 1))
      (P.pow (X t) r * P.pow (Y t) p * (r * X' * (X t)⁻¹ * Y t + (p + 1) * Y')) t := by
  have x0 := L.pow.ne_zero _ _ h1
  have y0 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (Y t) (p + 1) := by simpa using L.pow.shift_defined _ _ 1 h2
  refine ⟨h3, (((SlopeAt.of_deriv hX x0).pow L h1).mul ((SlopeAt.of_deriv hY y0).pow L h3)).2.congr_deriv ?_⟩
  have h4 : P.pow (Y t) (p + 1) = P.pow (Y t) p * Y t := by simpa using L.pow.pow_add_int (Y t) p 1 y0
  beta_reduce
  rw [h4]
  field_simp

/-- The parameters of `rule8`–`rule11`: the second angle is twice the first. -/
theorem double_angle [CharZero 𝕜] {a b c d : 𝕜} (h1 : b * c + -1 * a * d = 0) (h2 : d * b⁻¹ = 2) :
    b ≠ 0 ∧ c = 2 * a ∧ d = 2 * b := by
  have b0 : b ≠ 0 := by
    rintro rfl
    simp at h2
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  exact ⟨b0, mul_left_cancel₀ b0 (by rw [hd] at h1; linear_combination h1), hd⟩

/-- `sin 2u` and `cos 2u`. -/
theorem double_angle_values (F : FunCalc I) (a b t : 𝕜) :
    I.sin (2 * a + 2 * b * t) = 2 * I.sin (a + b * t) * I.cos (a + b * t) ∧
      I.cos (2 * a + 2 * b * t) = 1 - 2 * I.sin (a + b * t) ^ 2 := by
  rw [show 2 * a + 2 * b * t = 2 * (a + b * t) by ring]
  exact ⟨F.sin_two _, F.cos_two _⟩

/-- The derivative of `e sin u`. -/
theorem hasDerivAt_mul_sin (F : FunCalc I) (e a b t : 𝕜) :
    HasDerivAt (fun v => e * I.sin (a + b * v)) (e * (I.cos (a + b * t) * b)) t :=
  ((F.sin _).comp t (by simpa using ((hasDerivAt_id' t).const_mul b).const_add a)).const_mul e

/-- The derivative of `e cos u`. -/
theorem hasDerivAt_mul_cos (F : FunCalc I) (e a b t : 𝕜) :
    HasDerivAt (fun v => e * I.cos (a + b * v)) (e * (-I.sin (a + b * t) * b)) t :=
  ((F.cos _).comp t (by simpa using ((hasDerivAt_id' t).const_mul b).const_add a)).const_mul e

/-- `W = cos u + sin u + √sin 2u` is not `0`, and has the slope `b (cos u - sin u) W/√sin 2u`, with `u = a + b x`. -/
theorem hasDerivAt_cos_add_sin_add_root (L : Laws I P) (ic : InvCalc I) {a b t : 𝕜}
    (h : I.rootDefined (I.sin (2 * a + 2 * b * t)) 2) (h0 : I.root (I.sin (2 * a + 2 * b * t)) 2 ≠ 0) :
    I.cos (a + b * t) + I.sin (a + b * t) + I.root (I.sin (2 * a + 2 * b * t)) 2 ≠ 0 ∧
      HasDerivAt (fun v => I.cos (a + b * v) + I.sin (a + b * v) + I.root (I.sin (2 * a + 2 * b * v)) 2)
        (b * (I.cos (a + b * t) - I.sin (a + b * t)) * (I.root (I.sin (2 * a + 2 * b * t)) 2)⁻¹ *
          (I.cos (a + b * t) + I.sin (a + b * t) + I.root (I.sin (2 * a + 2 * b * t)) 2)) t := by
  have h1 := (ic.root _ h (L.of_root_ne h h0)).comp t
    (((L.fn.sin _).comp t (by simpa using ((hasDerivAt_id' t).const_mul (2 * b)).const_add (2 * a))) :
      HasDerivAt (fun v => I.sin (2 * a + 2 * b * v)) (I.cos (2 * a + 2 * b * t) * (2 * b)) t)
  have h2 : HasDerivAt (fun v => a + b * v) b t := by simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have h3 := L.root_sq _ h
  obtain ⟨h4, h5⟩ := double_angle_values L.fn a b t
  have h6 := L.fn.sq (a + b * t)
  have h7 := L.fn.half
  have h8 : (2 : 𝕜) ≠ 0 := fun h => by simp [h] at h7
  constructor
  · intro h9
    refine one_ne_zero (α := 𝕜) ?_
    linear_combination (I.cos (a + b * t) + I.sin (a + b * t) - I.root (I.sin (2 * a + 2 * b * t)) 2) * h9 + h3 + h4 - h6
  · refine ((((L.fn.cos _).comp t h2).fun_add ((L.fn.sin _).comp t h2)).fun_add h1).congr_deriv ?_
    rw [h5]
    generalize I.root (I.sin (2 * a + 2 * b * t)) 2 = r at *
    generalize I.sin (a + b * t) = s at *
    generalize I.cos (a + b * t) = k at *
    field_simp
    linear_combination -b * h6

/-- The derivative of `arcsin (cos u - sin u)`, with `u = a + b x`. -/
theorem hasDerivAt_arcsin_difference (F : FunCalc I) (ic : InvCalc I) {a b t : 𝕜}
    (h : I.fnDefined .arcsin (I.cos (a + b * t) + -1 * I.sin (a + b * t))) (h0 : I.sin (2 * a + 2 * b * t) ≠ 0) :
    HasDerivAt (fun v => I.fn .arcsin (I.cos (a + b * v) + -1 * I.sin (a + b * v)))
      (-(b * (I.cos (a + b * t) + I.sin (a + b * t)) * (I.root (I.sin (2 * a + 2 * b * t)) 2)⁻¹)) t := by
  have h2 : HasDerivAt (fun v => a + b * v) b t := by simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have e : 1 - (I.cos (a + b * t) + -1 * I.sin (a + b * t)) ^ 2 = I.sin (2 * a + 2 * b * t) := by
    rw [(double_angle_values F a b t).1]
    linear_combination -F.sq (a + b * t)
  have h3 := (ic.arcsin _ h (e ▸ h0)).comp t (((F.cos _).comp t h2).fun_add (((F.sin _).comp t h2).const_mul (-1)))
  rw [e] at h3
  exact h3.congr_deriv (by ring)

/-- The zeros of `cos u - sin u` are isolated. -/
theorem cos_sub_sin_isolated [CharZero 𝕜] (F : FunCalc I) {a b t : 𝕜} (hb : b ≠ 0) :
    ∀ᶠ v in 𝓝[≠] t, I.cos (a + b * v) - I.sin (a + b * v) ≠ 0 := by
  have h2 : HasDerivAt (fun v => a + b * v) b t := by simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  refine eventually_ne_zero_of_hasDerivAt (((F.cos _).comp t h2).fun_sub ((F.sin _).comp t h2)) fun h0 h1 => ?_
  replace h0 : I.cos (a + b * t) - I.sin (a + b * t) = 0 := h0
  have h3 : b * (I.cos (a + b * t) + I.sin (a + b * t)) = 0 := by linear_combination -h1
  have h4 := (mul_eq_zero.1 h3).resolve_left hb
  have h5 := F.sq (a + b * t)
  refine one_ne_zero (α := 𝕜) (mul_left_cancel₀ (two_ne_zero (α := 𝕜)) ?_)
  linear_combination -2 * h5 + (I.cos (a + b * t) + I.sin (a + b * t)) * h4 + (I.cos (a + b * t) - I.sin (a + b * t)) * h0

end OSR.Rubi.S4_7_4
