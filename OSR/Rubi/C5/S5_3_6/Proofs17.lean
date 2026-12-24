module

public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Rubi.C5.S5_3_6.Stated2
public import OSR.Toolkit.ConjugatePowers
public import OSR.Toolkit.ExponentialPowerQuadratic
public import OSR.Toolkit.LocallyConstantOffCut
public import OSR.Toolkit.LocallyConstantPowers
public import OSR.Toolkit.LocallyConstantScale

@[expose] public section

/-! # Rubi section 5.3.6: factors taken out of the integral over ℝ, with absolute values

Over ℝ a power of `x` has a value for `x > 0` only, unless the exponent is an integer.  The forms `rule<n>_real_form` have absolute
values in the result and in the remaining integral, and hold for `x < 0` too. -/

namespace OSR.Rubi.S5_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

variable {𝕜 : Type} [Field 𝕜] {x y z : 𝕜}

private theorem mul_ratio_cancel (hx : x ≠ 0) (hz : z ≠ 0) {u e : 𝕜} : 0 + x * y * z⁻¹ * (u * x⁻¹ * z * e) = u * y * e := by
  field_simp; ring

private theorem ratio_mul_cancel (hx : x ≠ 0) (hz : z ≠ 0) {u e : 𝕜} : 0 + y * (x * z)⁻¹ * (u * x * z * e) = u * y * e := by
  field_simp; ring

private theorem ratio_cancel (hz : z ≠ 0) {u e : 𝕜} : 0 + y * z⁻¹ * (u * z * e) = u * y * e := by field_simp; ring

private theorem ratio_cancel₁ (hz : z ≠ 0) {e : 𝕜} : 0 + y * z⁻¹ * (z * e) = y * e := by field_simp; ring

/-- `|x|` for `x`, and the absolute value of the other new base. -/
def rule10_real_form : CRule := {rule10 with
  id := rule10.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.pow (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app1 .abs (.var "x")) (.var "p")) (.int (-1)))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  offCutComplex := []}

/-- The heads `rule10_real_form` uses. -/
noncomputable def rule10_real_form.heads : List OSR.HeadSem := []

/-- `|x|` for `x`. -/
def rule36_real_form : CRule := {rule36 with
  id := rule36.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  offCutComplex := []}

/-- The heads `rule36_real_form` uses. -/
noncomputable def rule36_real_form.heads : List OSR.HeadSem := []

/-- `|x|` for `x`, and the absolute value of the other new base. -/
def rule51_real_form : CRule := {rule51 with
  id := rule51.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  offCutComplex := []}

/-- The heads `rule51_real_form` uses. -/
noncomputable def rule51_real_form.heads : List OSR.HeadSem := []

/-- `|x|` for `x`. -/
def rule66_real_form : CRule := {rule66 with
  id := rule66.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  offCutComplex := []}

/-- The heads `rule66_real_form` uses. -/
noncomputable def rule66_real_form.heads : List OSR.HeadSem := []

theorem rule10_real_form_v2fractional_real : CRule.HoldsFX rule10_real_form.heads rule10_real_form .real := by
  refine ⟨by simp [Supported, rule10_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.realWith E
  simp only [rule10_real_form, rule10] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, t0, hU⟩, hA⟩ := ht
  have dz := hc
  have sX := slope_id t0
  have z0 : 1 + env "c" * t * (env "d")⁻¹ ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" + env "d" * t⁻¹ = env "d" * (t⁻¹ * (1 + env "c" * t * (env "d")⁻¹)) by
      field_simp
      ring, h]; ring)
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + env "c" * v * (env "d")⁻¹) (hasDerivAt_linear_over _ _ _) z0
  have sU : SlopeAt (fun v => env "c" + env "d" * v⁻¹) _ t := ((SlopeAt.const dz t).mul (sX.inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have dZ : (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs (1 + env "c" * t * (env "d")⁻¹)) (env "p") := .inl (abs_pos.2 z0)
  have dX : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  have X0 := L.pow_ne (dX (env "p"))
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v) (env "p") * (PowerExt.realWith E).pow (env "c" + env "d" * v⁻¹) (env "p") * ((PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs (1 + env "c" * v * (env "d")⁻¹)) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.deriv_mul_ratio (sX.abs E) sU (sZ.abs E) (dX _) hU dZ (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, absDefined_real, *]
  · simp [-mul_inv_rev, -one_mul, absDefined_real, *]
  · exact mul_ratio_cancel X0 Z0

theorem rule51_real_form_v2fractional_real : CRule.HoldsFX rule51_real_form.heads rule51_real_form .real := by
  refine ⟨by simp [Supported, rule51_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.realWith E
  simp only [rule51_real_form, rule51] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hU⟩, w0, hA⟩ := ht
  have dz := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have sX := slope_id t0
  have z0 : 1 + env "c" * (env "d" * t)⁻¹ ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" + env "d" * t = env "d" * (t * (1 + env "c" * (env "d" * t)⁻¹)) by
      field_simp
      ring, h]; ring)
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + env "c" * (env "d" * v)⁻¹) (hasDerivAt_inverse_over _ _ t0) z0
  have sU : SlopeAt (fun v => env "c" + env "d" * v) _ t := ((SlopeAt.const dz t).mul (sX.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have dZ : (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs (1 + env "c" * (env "d" * t)⁻¹)) (env "p") := .inl (abs_pos.2 z0)
  have dX : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  have X0 := L.pow_ne (dX (env "p"))
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow (env "c" + env "d" * v) (env "p") * ((PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v) (env "p") * ((PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs (1 + env "c" * (env "d" * v)⁻¹)) (env "p")))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.deriv_ratio_mul (sX.abs E) sU (sZ.abs E) (dX _) hU dZ (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, absDefined_real, *]
  · simp [-mul_inv_rev, -one_mul, absDefined_real, *]
  · exact ratio_mul_cancel X0 Z0

theorem rule36_real_form_v2fractional_real : CRule.HoldsFX rule36_real_form.heads rule36_real_form .real := by
  refine ⟨by simp [Supported, rule36_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.realWith E
  simp only [rule36_real_form, rule36] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, q0, hU⟩, hA⟩ := ht
  have hd := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd, h]; ring)
  have sX := slope_id t0
  have z0 : 1 + env "a" ^ 2 * t ^ 2 ≠ 0 := by positivity
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + env "a" ^ 2 * v ^ 2) (hasDerivAt_quadratic _ _ _) z0
  have sU : SlopeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((SlopeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd]
      field_simp
      ring)
  have dZ : (PowerExt.realWith E).powDefined (1 + env "a" ^ 2 * t ^ 2) (env "p") := .inl (by positivity)
  have dX : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  have X0 := L.pow_ne (dX (2 * env "p"))
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v) (2 * env "p") * (PowerExt.realWith E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExt.realWith E).pow (1 + env "a" ^ 2 * v ^ 2) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.deriv_mul_ratio (sX.abs E) sU sZ (dX _) hU dZ (by ring), ?_, ?_, ?_⟩
  · clear hc hd; simp [-mul_inv_rev, -one_mul, absDefined_real, *]
  · clear hc hd; simp [-mul_inv_rev, -one_mul, absDefined_real, *]
  · exact mul_ratio_cancel X0 Z0

theorem rule66_real_form_v2fractional_real : CRule.HoldsFX rule66_real_form.heads rule66_real_form .real := by
  refine ⟨by simp [Supported, rule66_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.realWith E
  simp only [rule66_real_form, rule66] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hU⟩, w0, hA⟩ := ht
  have hd := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have dz : env "d" ≠ 0 := by
    rw [hd]
    refine mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0)) fun h => L.pow.ne_zero _ _ hU ?_
    rw [hd, h]; ring
  have sX := slope_id t0
  have z0 : 1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹ ≠ 0 := by positivity
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) ((hasDerivAt_inverse_square 1 (1 * (env "a" ^ 2)⁻¹) t0).congr_of_eventuallyEq (.of_forall fun v => by simp only [mul_inv]; ring)) z0
  have sU : SlopeAt (fun v => env "c" + env "d" * v ^ 2) _ t := ((SlopeAt.const dz t).mul ((sX.mul sX).mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      have a0 := left_ne_zero_of_mul w0
      rw [hd]
      field_simp
      ring)
  have dZ : (PowerExt.realWith E).powDefined (1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹) (env "p") := .inl (by positivity)
  have dX : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  have X0 := L.pow_ne (dX (2 * env "p"))
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow (env "c" + env "d" * v ^ 2) (env "p") * ((PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v) (2 * env "p") * ((PowerExt.realWith E).pow (1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) (env "p")))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.deriv_ratio_mul (sX.abs E) sU sZ (dX _) hU dZ (by ring), ?_, ?_, ?_⟩
  · clear hc hd; simp [-mul_inv_rev, -one_mul, absDefined_real, *]
  · clear hc hd; simp [-mul_inv_rev, -one_mul, absDefined_real, *]
  · exact ratio_mul_cancel X0 Z0

end OSR.Rubi.S5_3_6
