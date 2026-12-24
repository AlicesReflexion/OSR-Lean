module

public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.General
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! Derivatives over ℝ of `ln |u|` for the rules with inverse functions. -/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower

/-- `arcsin (cos u - sin u)` where `sin 2u > 0`. -/
theorem hasDerivAt_arcsin_cos_sub_sin {u : ℝ} (h : 0 < Real.sin (2 * u)) :
    HasDerivAt (fun v => Real.arcsin (Real.cos v - Real.sin v))
      (-(Real.cos u + Real.sin u) * (√(Real.sin (2 * u)))⁻¹) u := by
  have e : 1 - (Real.cos u - Real.sin u) ^ 2 = Real.sin (2 * u) := by
    rw [Real.sin_two_mul]
    linear_combination -Real.sin_sq_add_cos_sq u
  have h1 : Real.cos u - Real.sin u ≠ -1 := fun k => by rw [k] at e; norm_num at e; linarith
  have h2 : Real.cos u - Real.sin u ≠ 1 := fun k => by rw [k] at e; norm_num at e; linarith
  refine ((Real.hasDerivAt_arcsin h1 h2).comp u
    ((Real.hasDerivAt_cos u).sub (Real.hasDerivAt_sin u))).congr_deriv ?_
  rw [e]
  ring

/-- `log |cos u + sin u + √(sin 2u)|` where `sin 2u > 0`. -/
theorem hasDerivAt_log_cos_add_sin {u : ℝ} (h : 0 < Real.sin (2 * u)) :
    Real.cos u + Real.sin u + √(Real.sin (2 * u)) ≠ 0 ∧
    HasDerivAt (fun v => Real.log (Real.cos v + Real.sin v + √(Real.sin (2 * v))))
      ((Real.cos u - Real.sin u) * (√(Real.sin (2 * u)))⁻¹) u := by
  have hq := Real.sqrt_pos.2 h
  have hs := Real.sq_sqrt h.le
  have e : (Real.cos u + Real.sin u) ^ 2 = 1 + Real.sin (2 * u) := by
    rw [Real.sin_two_mul]
    linear_combination Real.sin_sq_add_cos_sq u
  have hc : Real.cos (2 * u) =
      (Real.cos u - Real.sin u) * (Real.cos u + Real.sin u) := by
    rw [Real.cos_two_mul']
    ring
  have h0 : Real.cos u + Real.sin u + √(Real.sin (2 * u)) ≠ 0 := fun k => by
    have : Real.cos u + Real.sin u = -√(Real.sin (2 * u)) := by linarith
    rw [this, neg_sq, hs] at e
    linarith
  refine ⟨h0, ?_⟩
  have d2 : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by simpa using (hasDerivAt_id' u).const_mul 2
  refine ((((Real.hasDerivAt_cos u).add (Real.hasDerivAt_sin u)).add
    (((Real.hasDerivAt_sin (2 * u)).comp u d2).sqrt h.ne')).log h0).congr_deriv ?_
  simp only [Function.comp_apply, Pi.add_apply]
  rw [hc]
  have hq0 := hq.ne'
  generalize √(Real.sin (2 * u)) = q at *
  field_simp
  ring

/-- `arctan (c x / √Q)` with `Q = a - c² x²`. -/
theorem hasDerivAt_arctan_ratio {a b c t : ℝ} (hb : b + c ^ 2 = 0) (h : 0 < a + b * t ^ 2) :
    HasDerivAt (fun x => Real.arctan (c * x * (√(a + b * x ^ 2))⁻¹))
      (c * (√(a + b * t ^ 2))⁻¹) t := by
  have hq := Real.sqrt_pos.2 h
  have hs := Real.sq_sqrt h.le
  have dQ : HasDerivAt (fun x => a + b * x ^ 2) (b * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul b).const_add a).congr_deriv ?_
    push_cast
    ring
  have dn : HasDerivAt (fun x => c * x) c t := by simpa using (hasDerivAt_id' t).const_mul c
  refine ((dn.mul ((dQ.sqrt h.ne').inv hq.ne')).arctan).congr_deriv ?_
  have h0 := hq.ne'
  have ha : a = √(a + b * t ^ 2) ^ 2 + c ^ 2 * t ^ 2 := by rw [hs]; linear_combination -t ^ 2 * hb
  have hp : √(a + b * t ^ 2) ^ 2 + (c * t) ^ 2 ≠ 0 := by positivity
  simp only [Pi.mul_apply, Pi.inv_apply]
  obtain rfl : b = -c ^ 2 := by linear_combination hb
  generalize √(a + -c ^ 2 * t ^ 2) = q at *
  field_simp

/-- `arctan (1 / (c x / √Q))` with `Q = a - c² x²`. -/
theorem hasDerivAt_arctan_inv_ratio {a b c t : ℝ} (hb : b + c ^ 2 = 0) (h : 0 < a + b * t ^ 2)
    (h0 : c * t * (√(a + b * t ^ 2))⁻¹ ≠ 0) :
    HasDerivAt (fun x => Real.arctan (c * x * (√(a + b * x ^ 2))⁻¹)⁻¹)
      (-(c * (√(a + b * t ^ 2))⁻¹)) t := by
  have d := hasDerivAt_arctan_ratio hb h
  have hc : ContinuousAt (fun x => c * x * (√(a + b * x ^ 2))⁻¹) t := by
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.inv₀ (by fun_prop) (Real.sqrt_pos.2 h).ne')
  rcases lt_or_gt_of_ne h0 with hn | hp
  · refine (d.const_sub (-(Real.pi / 2))).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (eventually_lt_nhds hn)] with x hx
    exact Real.arctan_inv_of_neg hx
  · refine (d.const_sub (Real.pi / 2)).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (eventually_gt_nhds hp)] with x hx
    exact Real.arctan_inv_of_pos hx

/-- `artanh (c x / √Q)` with `Q = a + c² x²`. -/
theorem hasDerivAt_artanh_ratio {a b c t : ℝ} (hb : b = c ^ 2) (h : 0 < a + b * t ^ 2)
    (h1 : -1 < c * t * (√(a + b * t ^ 2))⁻¹) (h2 : c * t * (√(a + b * t ^ 2))⁻¹ < 1) :
    HasDerivAt (fun x => Real.artanh (c * x * (√(a + b * x ^ 2))⁻¹))
      (c * (√(a + b * t ^ 2))⁻¹) t := by
  have hq := Real.sqrt_pos.2 h
  have hs := Real.sq_sqrt h.le
  have dQ : HasDerivAt (fun x => a + b * x ^ 2) (b * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul b).const_add a).congr_deriv ?_
    push_cast
    ring
  have dn : HasDerivAt (fun x => c * x) c t := by simpa using (hasDerivAt_id' t).const_mul c
  refine ((hasDerivAt_artanh_of_mem h1 h2).comp t
    (dn.mul ((dQ.sqrt h.ne').inv hq.ne'))).congr_deriv ?_
  have h0 := hq.ne'
  have h3 : 1 - (c * t * (√(a + b * t ^ 2))⁻¹) ^ 2 ≠ 0 := by nlinarith
  have h4 : √(a + b * t ^ 2) ^ 2 - c ^ 2 * t ^ 2 ≠ 0 := fun k => h3 (by
    have : 1 - (c * t * (√(a + b * t ^ 2))⁻¹) ^ 2 =
        (√(a + b * t ^ 2) ^ 2 - c ^ 2 * t ^ 2) * (√(a + b * t ^ 2))⁻¹ ^ 2 := by
      linear_combination -(√(a + b * t ^ 2) * (√(a + b * t ^ 2))⁻¹ + 1) * mul_inv_cancel₀ h0
    rw [this, k, zero_mul])
  simp only [Pi.mul_apply, Pi.inv_apply]
  subst hb
  generalize √(a + c ^ 2 * t ^ 2) = q at *
  field_simp
  ring

/-! ### Rules over ℝ with `ln |u|` -/

section
open OSR OSR.Calculus OSR.FractionalPower
variable {A : String → ℝ} (e : Expr)

theorem def_ln : DefinedF Interp.real PowerExt.real A (.app1 .ln e) ↔
    DefinedF Interp.real PowerExt.real A e ∧ 0 < evalF Interp.real PowerExt.real A e := Iff.rfl

theorem def_abs : DefinedF Interp.real PowerExt.real A (.app1 .abs e) ↔
    DefinedF Interp.real PowerExt.real A e := and_iff_left trivial

theorem eval_ln_abs (u : ℝ) : Interp.real.ln u = Real.log u ∧ Interp.real.fn .abs u = |u| :=
  ⟨rfl, rfl⟩

end

/-- The four logarithms of 7.3.1 #157: with `g = -c² f`, and `w = 1/(c x)` in `(-1, 1)`. -/
theorem four_logs {c f g x : ℝ} (hg : c ^ 2 * f + g = 0) (hx : c * x ≠ 0)
    (h : 0 < f + g * x ^ 2) (h1 : -1 < (c * x)⁻¹) (h2 : (c * x)⁻¹ < 1) :
    Real.log (f + g * x ^ 2) - Real.log (c ^ 2 * x ^ 2) - Real.log (1 - (c * x)⁻¹) -
      Real.log (1 + (c * x)⁻¹) = Real.log (-f) := by
  have p1 : 0 < 1 - (c * x)⁻¹ := by linarith
  have p2 : 0 < 1 + (c * x)⁻¹ := by linarith
  have p3 : 0 < c ^ 2 * x ^ 2 := by rw [← mul_pow]; positivity
  have e : f + g * x ^ 2 = -f * (c ^ 2 * x ^ 2 * (1 - (c * x)⁻¹) * (1 + (c * x)⁻¹)) := by
    have : c ^ 2 * x ^ 2 * (1 - (c * x)⁻¹) * (1 + (c * x)⁻¹) = c ^ 2 * x ^ 2 - 1 := by
      have k := mul_inv_cancel₀ hx
      linear_combination -(c * x * (c * x)⁻¹ + 1) * k
    rw [this]
    linear_combination x ^ 2 * hg
  have p4 : 0 < c ^ 2 * x ^ 2 * (1 - (c * x)⁻¹) * (1 + (c * x)⁻¹) := by positivity
  have p5 : 0 < -f := by
    rw [e] at h
    exact (pos_iff_pos_of_mul_pos h).2 p4
  rw [e, Real.log_mul p5.ne' p4.ne', Real.log_mul (mul_pos p3 p1).ne' p2.ne',
    Real.log_mul p3.ne' p1.ne']
  ring

end OSR.Toolkit
