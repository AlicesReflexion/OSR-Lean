module

public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Section 4.1.6: the slopes of `a + b cos θ + c sin θ` and of its logarithm, with `θ = d + e x`

`T = b cos θ + c sin θ` and `S = c cos θ - b sin θ` have the derivatives `e S` and `-e T`, and
`S² + T² = b² + c²`. -/

namespace OSR.Rubi.S4_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {a b c d e t : 𝕜}

private theorem hasDerivAt_angle : HasDerivAt (fun v => d + e * v) e t := by
  simpa using ((hasDerivAt_id' t).const_mul e).const_add d

/-- The derivative of `a + T`. -/
theorem hasDerivAt_cosine_add_sine (F : FunCalc I) :
    HasDerivAt (fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
      (e * (c * I.cos (d + e * t) + -1 * b * I.sin (d + e * t))) t :=
  ((((F.cos _).comp t hasDerivAt_angle).const_mul b).const_add a |>.add
    (((F.sin _).comp t hasDerivAt_angle).const_mul c)).congr_deriv (by ring)

/-- The derivative of `S`. -/
theorem hasDerivAt_cosine_sub_sine (F : FunCalc I) :
    HasDerivAt (fun v => c * I.cos (d + e * v) + -1 * b * I.sin (d + e * v))
      (-(e * (b * I.cos (d + e * t) + c * I.sin (d + e * t)))) t :=
  ((((F.cos _).comp t hasDerivAt_angle).const_mul c).add
    (((F.sin _).comp t hasDerivAt_angle).const_mul (-1 * b))).congr_deriv (by ring)

/-- `S² + T² = b² + c²`. -/
theorem cosine_sine_sq (F : FunCalc I) (u : 𝕜) :
    (c * I.cos u + -1 * b * I.sin u) ^ 2 + (b * I.cos u + c * I.sin u) ^ 2 = b ^ 2 + c ^ 2 := by
  linear_combination (b ^ 2 + c ^ 2) * F.sq u

/-- The zeros of `S` are isolated. -/
theorem cosine_sub_sine_isolated (F : FunCalc I) (he : e ≠ 0) (h : b ^ 2 + c ^ 2 ≠ 0) :
    ∀ᶠ v in 𝓝[≠] t, c * I.cos (d + e * v) + -1 * b * I.sin (d + e * v) ≠ 0 :=
  eventually_ne_zero_of_hasDerivAt (hasDerivAt_cosine_sub_sine F) fun h0 => by
    have h1 := cosine_sine_sq (b := b) (c := c) F (d + e * t)
    rw [h0] at h1
    refine neg_ne_zero.2 (mul_ne_zero he fun h2 => h ?_)
    rw [← h1, h2]
    ring

/-- Where `a² = b² + c²`, the zeros of `a + T` are isolated. -/
theorem cosine_add_sine_isolated (F : FunCalc I) (he : e ≠ 0) (ha : a ^ 2 = b ^ 2 + c ^ 2) (h : a ≠ 0) :
    ∀ᶠ v in 𝓝[≠] t, a + b * I.cos (d + e * v) + c * I.sin (d + e * v) ≠ 0 :=
  (cosine_sub_sine_isolated F he (ha ▸ pow_ne_zero 2 h)).mono fun v hv h0 => hv (by
    have h1 := cosine_sine_sq (b := b) (c := c) F (d + e * v)
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    linear_combination h1 - ha + (a - (b * I.cos (d + e * v) + c * I.sin (d + e * v))) * h0)

/-- The logarithmic part of `∫ (A + B cos θ + C sin θ)/(a + b cos θ + c sin θ)`. -/
theorem hasDerivAt_log_form (F : FunCalc I) {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : LogOn g S) {A B C : 𝕜}
    (hN : b ^ 2 + c ^ 2 ≠ 0) (he : e ≠ 0) (hS : S (a + b * I.cos (d + e * t) + c * I.sin (d + e * t))) :
    HasDerivAt (fun v => (b * B + c * C) * v * (b ^ 2 + c ^ 2)⁻¹ +
        (c * B + -1 * b * C) * g (a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) *
          (e * (b ^ 2 + c ^ 2))⁻¹)
      ((A + B * I.cos (d + e * t) + C * I.sin (d + e * t)) *
          (a + b * I.cos (d + e * t) + c * I.sin (d + e * t))⁻¹ -
        (A * (b ^ 2 + c ^ 2) + -1 * a * (b * B + c * C)) * (b ^ 2 + c ^ 2)⁻¹ *
          (a + b * I.cos (d + e * t) + c * I.sin (d + e * t))⁻¹) t := by
  have q0 := G.ne _ hS
  have h1 := G.comp (hasDerivAt_cosine_add_sine F) hS
  refine ((((hasDerivAt_id' t).const_mul (b * B + c * C)).mul_const (b ^ 2 + c ^ 2)⁻¹).add
    ((h1.const_mul (c * B + -1 * b * C)).mul_const (e * (b ^ 2 + c ^ 2))⁻¹)).congr_deriv ?_
  generalize I.cos (d + e * t) = x at *
  generalize I.sin (d + e * t) = y at *
  field_simp
  ring

/-- The derivative of `-2 S/(e √(a + T))`, where `a² = b² + c²`. -/
theorem hasDerivAt_root_form {P : PowerExt I} (L : Laws I P) (ic : InvCalc I) (he : e ≠ 0)
    (ha : a ^ 2 = b ^ 2 + c ^ 2) (h : I.rootDefined (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) 2)
    (h0 : a + b * I.cos (d + e * t) + c * I.sin (d + e * t) ≠ 0) :
    HasDerivAt (fun v => -2 * (c * I.cos (d + e * v) + -1 * b * I.sin (d + e * v)) *
        (e * I.root (a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) 2)⁻¹)
      (I.root (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) 2) t := by
  have r0 := L.root_ne h h0
  have h1 := (ic.root _ h h0).comp t (hasDerivAt_cosine_add_sine L.fn)
  have h2 := ((hasDerivAt_cosine_sub_sine (b := b) (c := c) (d := d) (e := e) (t := t) L.fn).const_mul (-2)).fun_mul
    ((h1.const_mul e).fun_inv (mul_ne_zero he r0))
  refine h2.congr_deriv ?_
  have h3 := cosine_sine_sq (b := b) (c := c) L.fn (d + e * t)
  have h4 := L.root_sq _ h
  have h5 := L.fn.half
  have h6 : (2 : 𝕜) ≠ 0 := fun h => by simp [h] at h5
  simp only [Function.comp_apply]
  generalize I.root (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) 2 = r at *
  generalize I.cos (d + e * t) = x at *
  generalize I.sin (d + e * t) = y at *
  field_simp
  linear_combination h3 - ha + (-(r ^ 2) - a + b * x + c * y) * h4

/-- The derivative of `(a sin θ - c)/(c e S)`, where `a² = b² + c²`. -/
theorem hasDerivAt_quotient_form (F : FunCalc I) (he : e ≠ 0) (hc : c ≠ 0) (ha : a ^ 2 = b ^ 2 + c ^ 2)
    (h0 : a + b * I.cos (d + e * t) + c * I.sin (d + e * t) ≠ 0)
    (h1 : c * I.cos (d + e * t) + -1 * b * I.sin (d + e * t) ≠ 0) :
    HasDerivAt (fun v => -1 * (c + -1 * a * I.sin (d + e * v)) *
        (c * e * (c * I.cos (d + e * v) + -1 * b * I.sin (d + e * v)))⁻¹)
      (a + b * I.cos (d + e * t) + c * I.sin (d + e * t))⁻¹ t := by
  have h2 := ((((F.sin _).comp t (hasDerivAt_angle (d := d) (e := e))).const_mul (-1 * a)).const_add c).const_mul (-1)
  have h3 := ((hasDerivAt_cosine_sub_sine (b := b) (c := c) (d := d) (e := e) (t := t) F).const_mul (c * e)).fun_inv
    (mul_ne_zero (mul_ne_zero hc he) h1)
  refine (h2.fun_mul h3).congr_deriv ?_
  have h4 := F.sq (d + e * t)
  have h5 := cosine_sine_sq (b := b) (c := c) F (d + e * t)
  simp only [Function.comp_apply]
  clear h2 h3
  generalize I.cos (d + e * t) = x at *
  generalize I.sin (d + e * t) = y at *
  generalize hS : c * x + -1 * b * y = s at *
  generalize hQ : a + b * x + c * y = q at *
  field_simp
  subst hS hQ
  linear_combination (a + b * x + c * y) * a * c * h4 + c * ha - c * h5

end OSR.Rubi.S4_1_6
