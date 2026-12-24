module

public import OSR.Rubi.C7.S7_3_6.StatedLocallyConstantFactor
public import OSR.Toolkit.ConjugateQuotient
public import OSR.Toolkit.ExponentialPowerQuadratic
public import OSR.Toolkit.LocallyConstantPowers
public import OSR.Toolkit.ReciprocalQuadratic
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: factors taken out of the integral over ℝ, with absolute values

Over ℝ a power has a value for a positive base only, unless the exponent is an integer.  The forms `rule<n>_real_form` have absolute
values of the bases that can be negative, and hold wherever the integrand has a value. -/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

variable {E : Ext ℝ}

/-- `(u v)^p = u^p v^p` for positive `u` and `v`. -/
private theorem pow_mul_pos {u v p : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (PowerExt.realWith E).pow (u * v) p = (PowerExt.realWith E).pow u p * (PowerExt.realWith E).pow v p :=
  Real.mul_rpow hu.le hv.le

private theorem pow_add_pos {u p q : ℝ} (hu : 0 < u) :
    (PowerExt.realWith E).pow u (p + q) = (PowerExt.realWith E).pow u p * (PowerExt.realWith E).pow u q := Real.rpow_add hu p q

/-- `|w| (1 + 1/w) = |1 + w|` and `|w| (1 - 1/w) = |1 - w|` for `1 + 1/w > 0` and `1 - 1/w > 0`. -/
private theorem abs_factors {w : ℝ} (w0 : w ≠ 0) (h1 : 0 < 1 + w⁻¹) (h2 : 0 < 1 + -w⁻¹) :
    |1 + w| = |w| * (1 + w⁻¹) ∧ |1 - w| = |w| * (1 + -w⁻¹) := by
  have e1 : 1 + w = w * (1 + w⁻¹) := by field_simp; ring
  have e2 : 1 - w = -(w * (1 + -w⁻¹)) := by field_simp; ring
  exact ⟨by rw [e1, abs_mul, abs_of_pos h1], by rw [e2, abs_neg, abs_mul, abs_of_pos h2]⟩

private theorem one_add_inv {w : ℝ} (h : w ≠ 0) : 1 + 1 * w⁻¹ = (1 + w) * w⁻¹ := by field_simp; ring

private theorem pos_of_powDefined {u : ℝ} (h : ∀ p, (PowerExt.realWith E).powDefined u p) : 0 < u :=
  (half_real u).1 (h (1 / 2))

/-- `|x|` for `x`. -/
def rule12_real_form : CRule := {rule12 with
  id := rule12.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))) (.pow (.pow (.app1 .abs (.var "x")) (.var "p")) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule12_real_form` uses. -/
noncomputable def rule12_real_form.heads : List OSR.HeadSem := []

theorem rule12_real_form_v2fractional_real : CRule.HoldsFX rule12_real_form.heads rule12_real_form .real := by
  refine ⟨by simp [Supported, rule12_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule12_real_form, rule12] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, t0, hU⟩, hs⟩ := ht
  obtain ⟨hcd, c0, dz⟩ := hc
  have sX := slope_id t0
  have dX : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  have X0 := fun q => L.pow_ne (dX q)
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have dZ : ∀ q, (PowerExt.realWith E).powDefined (1 + env "c" * t * (env "d")⁻¹) q := by
    have hk : (env "c" - env "a" * env "d") * (env "c" + env "a" * env "d") = 0 := by linear_combination hcd
    rcases mul_eq_zero.1 hk with h | h
    · rw [show 1 + env "c" * t * (env "d")⁻¹ = 1 + env "a" * t by
        rw [show env "c" = env "a" * env "d" by linear_combination h]
        field_simp]
      exact C.left
    · rw [show 1 + env "c" * t * (env "d")⁻¹ = 1 + -(env "a" * t) by
        rw [show env "c" = -(env "a" * env "d") by linear_combination h]
        field_simp]
      exact C.right
  have Z0 := L.pow_ne (dZ (env "p"))
  have X1 := X0 (env "p")
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + env "c" * v * (env "d")⁻¹) (hasDerivAt_linear_over _ _ _) (L.pow.ne_zero _ _ (dZ 1))
  have sU : SlopeAt (fun v => env "c" + env "d" * v⁻¹) _ t := ((SlopeAt.const dz t).mul (sX.inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v) (env "p") * (PowerExt.realWith E).pow (env "c" + env "d" * v⁻¹) (env "p") * ((PowerExt.realWith E).pow (1 + env "c" * v * (env "d")⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, L.deriv_mul_ratio (sX.abs E) sU sZ (dX _) hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · beta_reduce
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs t) (env "p") = Y at X1 ⊢
    generalize (PowerExt.realWith E).pow (1 + env "c" * t * (env "d")⁻¹) (env "p") = Z at Z0 ⊢
    field_simp
    ring

/-- `|x|` for `x`. -/
def rule39_real_form : CRule := {rule39 with
  id := rule39.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.var "n"))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "p"))))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule39_real_form` uses. -/
noncomputable def rule39_real_form.heads : List OSR.HeadSem := []

theorem rule39_real_form_v2fractional_real : CRule.HoldsFX rule39_real_form.heads rule39_real_form .real := by
  refine ⟨by simp [Supported, rule39_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule39_real_form, rule39] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, q0, hU⟩, hs⟩ := ht
  obtain ⟨hd, a0⟩ := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have sX := slope_id t0
  have dX : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  have X0 := fun q => L.pow_ne (dX q)
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have eV : ∀ v, 1 + -1 * env "a" ^ 2 * v ^ 2 = 1 + -(env "a" * v) ^ 2 := fun v => by ring
  have dZ : ∀ q, (PowerExt.realWith E).powDefined (1 + -(env "a" * t) ^ 2) q := fun q => (C.prod q).1
  have Z0 := fun q => L.pow_ne (dZ q)
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = -(env "a" ^ 2 * env "d") by linear_combination hd, h]; ring)
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + -1 * env "a" ^ 2 * v ^ 2) (hasDerivAt_quadratic _ _ _) (by
    simp only [eV]
    exact L.pow.ne_zero _ _ (dZ 1))
  have sU : SlopeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((SlopeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = -(env "a" ^ 2 * env "d") by linear_combination hd]
      field_simp
      ring)
  have hm := L.deriv_mul_ratio (sX.abs E) sU sZ (dX (2 * env "p")) hU (by simpa only [eV] using dZ (env "p")) (by ring)
  simp only [eV] at hm ⊢
  have X1 := X0 (2 * env "p")
  have e1 := C.left_only L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + -(env "n" * 2⁻¹)) (s := env "n") rfl (by ring)
  have e2 : (PowerExt.realWith E).pow (1 + -(env "a" * t) ^ 2) (env "n" * 2⁻¹ + -1 * env "p") = ((PowerExt.realWith E).pow (1 + -(env "a" * t) ^ 2) (env "p" + -(env "n" * 2⁻¹)))⁻¹ := by
    rw [← L.pow_neg (dZ _)]
    congr 1
    ring
  have Z1 := Z0 (env "p")
  have Z2 := Z0 (env "p" + -(env "n" * 2⁻¹))
  have dA := C.left (env "n")
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v) (2 * env "p") * (PowerExt.realWith E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExt.realWith E).pow (1 + -(env "a" * v) ^ 2) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, hm, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · beta_reduce
    rw [X, e2]
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs t) (2 * env "p") = Y at X1 ⊢
    generalize (PowerExt.realWith E).pow (1 + env "a" * t) (env "n" * 2⁻¹) = A1 at *
    generalize ((PowerExt.realWith E).pow (1 + -(env "a" * t)) (env "n" * 2⁻¹))⁻¹ = B1 at *
    generalize (PowerExt.realWith E).pow (1 + -(env "a" * t) ^ 2) (env "p") = Z at *
    generalize (PowerExt.realWith E).pow (1 + -(env "a" * t) ^ 2) (env "p" + -(env "n" * 2⁻¹)) = R at *
    generalize (PowerExt.realWith E).pow (1 + env "a" * t) (env "n") = S at *
    generalize (PowerExt.realWith E).pow (env "c" + env "d" * (t ^ 2)⁻¹) (env "p") = T at *
    field_simp
    linear_combination -(T * (Interp.real.withExt E).ext.fn "u" [t]) * e1

/-- `|x|` for `x`. -/
def rule40_real_form : CRule := {rule40 with
  id := rule40.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  offCutComplex := []}

/-- The heads `rule40_real_form` uses. -/
noncomputable def rule40_real_form.heads : List OSR.HeadSem := []

theorem rule40_real_form_v2fractional_real : CRule.HoldsFX rule40_real_form.heads rule40_real_form .real := by
  refine ⟨by simp [Supported, rule40_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule40_real_form, rule40] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, q0, hU⟩, hs⟩ := ht
  obtain ⟨hd, a0⟩ := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have sX := slope_id t0
  have dX : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  have X0 := fun q => L.pow_ne (dX q)
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have eV : ∀ v, 1 + -1 * env "a" ^ 2 * v ^ 2 = 1 + -(env "a" * v) ^ 2 := fun v => by ring
  have dZ : ∀ q, (PowerExt.realWith E).powDefined (1 + -(env "a" * t) ^ 2) q := fun q => (C.prod q).1
  have Z0 := fun q => L.pow_ne (dZ q)
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = -(env "a" ^ 2 * env "d") by linear_combination hd, h]; ring)
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + -1 * env "a" ^ 2 * v ^ 2) (hasDerivAt_quadratic _ _ _) (by
    simp only [eV]
    exact L.pow.ne_zero _ _ (dZ 1))
  have sU : SlopeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((SlopeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = -(env "a" ^ 2 * env "d") by linear_combination hd]
      field_simp
      ring)
  have hm := L.deriv_mul_ratio (sX.abs E) sU sZ (dX (2 * env "p")) hU (by simpa only [eV] using dZ (env "p")) (by ring)
  simp only [eV] at hm ⊢
  have X1 := X0 (2 * env "p")
  have Z1 := Z0 (env "p")
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v) (2 * env "p") * (PowerExt.realWith E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExt.realWith E).pow (1 + -(env "a" * v) ^ 2) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, hm, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · beta_reduce
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs t) (2 * env "p") = Y at X1 ⊢
    generalize (PowerExt.realWith E).pow (1 + -(env "a" * t) ^ 2) (env "p") = Z at Z1 ⊢
    field_simp
    ring

/-- `|x|` for `x`. -/
def rule76_real_form : CRule := {rule76 with
  id := rule76.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  offCutComplex := []}

/-- The heads `rule76_real_form` uses. -/
noncomputable def rule76_real_form.heads : List OSR.HeadSem := []

theorem rule76_real_form_v2fractional_real : CRule.HoldsFX rule76_real_form.heads rule76_real_form .real := by
  refine ⟨by simp [Supported, rule76_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule76_real_form, rule76] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, a0⟩ := hc
  have t0 := right_ne_zero_of_mul w0
  have sX := slope_id t0
  have dX : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  have X0 := fun q => L.pow_ne (dX q)
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have eV : ∀ v, 1 + -1 * 1 * (env "a" ^ 2 * v ^ 2)⁻¹ = 1 + -(env "a" * v)⁻¹ ^ 2 := fun v => by rw [← mul_pow, inv_pow]; ring
  have dZ : ∀ q, (PowerExt.realWith E).powDefined (1 + -(env "a" * t)⁻¹ ^ 2) q := fun q => (C.prod q).1
  have Z0 := fun q => L.pow_ne (dZ q)
  have dz : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "d" = -(env "a" ^ 2 * env "c") by linear_combination hd, h]; ring)
  have dz1 : env "d" ≠ 0 := fun h => dz (by simpa [h, a0] using hd)
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + -1 * 1 * (env "a" ^ 2 * v ^ 2)⁻¹) ((hasDerivAt_inverse_square 1 (-(env "a" ^ 2)⁻¹) t0).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [mul_inv]
    ring)) (by
    simp only [eV]
    exact L.pow.ne_zero _ _ (dZ 1))
  have sU : SlopeAt (fun v => env "c" + env "d" * v ^ 2) _ t := ((SlopeAt.const dz1 t).mul ((sX.mul sX).mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "d" = -(env "a" ^ 2 * env "c") by linear_combination hd]
      field_simp
      ring)
  have hm := L.deriv_ratio_mul (sX.abs E) sU sZ (dX (2 * env "p")) hU (by simpa only [eV] using dZ (env "p")) (by ring)
  simp only [eV] at hm ⊢
  have X1 := X0 (2 * env "p")
  have Z1 := Z0 (env "p")
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow (env "c" + env "d" * v ^ 2) (env "p") * ((PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v) (2 * env "p") * (PowerExt.realWith E).pow (1 + -(env "a" * v)⁻¹ ^ 2) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, hm, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · beta_reduce
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs t) (2 * env "p") = Y at X1 ⊢
    generalize (PowerExt.realWith E).pow (1 + -(env "a" * t)⁻¹ ^ 2) (env "p") = Z at Z1 ⊢
    field_simp
    ring

/-- Absolute values of `c (a + b x)`, `1 + c (a + b x)`, and `-1 + c (a + b x)`. -/
def rule83_real_form : CRule := {rule83 with
  id := rule83.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app1 .abs (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .abs (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app1 .abs (.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule83_real_form` uses. -/
noncomputable def rule83_real_form.heads : List OSR.HeadSem := []

theorem rule83_real_form_v2fractional_real : CRule.HoldsFX rule83_real_form.heads rule83_real_form .real := by
  refine ⟨by simp [Supported, rule83_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule83_real_form, rule83] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨w0, hs⟩ := ht
  obtain ⟨b0, c0⟩ := hc
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have h1 := pos_of_powDefined C.left
  have h2 := pos_of_powDefined C.right
  obtain ⟨e1, e2⟩ := abs_factors w0 h1 h2
  have n1 : 1 + (env "c" * (env "a" + env "b" * t)) ≠ 0 := fun h => by
    rw [h, abs_zero] at e1
    exact (mul_pos (abs_pos.2 w0) h1).ne e1
  have n2 : 1 - (env "c" * (env "a" + env "b" * t)) ≠ 0 := fun h => by
    rw [h, abs_zero] at e2
    exact (mul_pos (abs_pos.2 w0) h2).ne e2
  have f1 : ∀ v, 1 + env "a" * env "c" + env "b" * env "c" * v = 1 + (env "c" * (env "a" + env "b" * v)) := fun v => by ring
  have f2 : (Interp.real.withExt E).fn .abs (-1 + env "a" * env "c" + env "b" * env "c" * t) = |1 - (env "c" * (env "a" + env "b" * t))| := by
    rw [abs_sub_comm]
    change |_| = |_|
    congr 1
    ring
  have dw : HasDerivAt (fun v => (env "c" * (env "a" + env "b" * v))) (env "c" * env "b") t := by
    simpa using (((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")).const_mul (env "c")
  have sW := SlopeAt.of_deriv dw w0
  have sM := SlopeAt.of_deriv (dw.const_add 1) n1
  have sA : SlopeAt (fun v => 1 + 1 * (env "c" * (env "a" + env "b" * v))⁻¹) _ t := (sM.mul sW.inv).congr
    ((dw.continuousAt.eventually_ne w0).mono fun v v0 => one_add_inv v0)
  simp only [f1, f2, one_mul] at sA ⊢
  have dW : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs (env "c" * (env "a" + env "b" * t))) q := fun q => .inl (abs_pos.2 w0)
  have dM : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs (1 + (env "c" * (env "a" + env "b" * t)))) q := fun q => .inl (abs_pos.2 n1)
  have dN : ∀ q, (PowerExt.realWith E).powDefined |1 - (env "c" * (env "a" + env "b" * t))| q := fun q => .inl (abs_pos.2 n2)
  have W0 := L.pow_ne (dW (env "n" * 2⁻¹))
  have M0 := L.pow_ne (dM (env "n" * 2⁻¹))
  have N0 := L.pow_ne (dN (env "n" * 2⁻¹))
  have dA := C.left (env "n" * 2⁻¹)
  have A0 := L.pow_ne dA
  have B0 := L.pow_ne (C.right (env "n" * 2⁻¹))
  have hN : (PowerExt.realWith E).pow |1 - (env "c" * (env "a" + env "b" * t))| (env "n" * 2⁻¹) = (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs (env "c" * (env "a" + env "b" * t))) (env "n" * 2⁻¹) * (PowerExt.realWith E).pow (1 + -(env "c" * (env "a" + env "b" * t))⁻¹) (env "n" * 2⁻¹) := by
    rw [e2]
    exact pow_mul_pos (abs_pos.2 w0) h2
  replace X := X (env "n")
  clear e1 e2 h1 h2
  rw [hN, X]
  clear hN X
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs (env "c" * (env "a" + env "b" * v))) (env "n" * 2⁻¹) * (PowerExt.realWith E).pow (1 + (env "c" * (env "a" + env "b" * v))⁻¹) (env "n" * 2⁻¹) * ((PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs (1 + (env "c" * (env "a" + env "b" * v)))) (env "n" * 2⁻¹))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, (((((sW.abs E).pow L (dW _)).mul (sA.pow L dA)).mul ((sM.abs E).pow L (dM _)).inv).deriv_zero (by ring)), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · beta_reduce
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs (env "c" * (env "a" + env "b" * t))) (env "n" * 2⁻¹) = W at W0 ⊢
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs (1 + (env "c" * (env "a" + env "b" * t)))) (env "n" * 2⁻¹) = M at M0 ⊢
    field_simp
    ring

/-- Absolute values of `c (a + b x)`, `1 + c (a + b x)`, and `-1 + c (a + b x)`. -/
def rule85_real_form : CRule := {rule85 with
  id := rule85.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app1 .abs (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .mul (.pow (.app1 .abs (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app1 .abs (.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1))))))]
  offCutComplex := []}

/-- The heads `rule85_real_form` uses. -/
noncomputable def rule85_real_form.heads : List OSR.HeadSem := []

theorem rule85_real_form_v2fractional_real : CRule.HoldsFX rule85_real_form.heads rule85_real_form .real := by
  refine ⟨by simp [Supported, rule85_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule85_real_form, rule85] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  obtain ⟨b0, c0⟩ := hc
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have h1 := pos_of_powDefined C.left
  have h2 := pos_of_powDefined C.right
  obtain ⟨e1, e2⟩ := abs_factors w0 h1 h2
  have n1 : 1 + (env "c" * (env "a" + env "b" * t)) ≠ 0 := fun h => by
    rw [h, abs_zero] at e1
    exact (mul_pos (abs_pos.2 w0) h1).ne e1
  have n2 : 1 - (env "c" * (env "a" + env "b" * t)) ≠ 0 := fun h => by
    rw [h, abs_zero] at e2
    exact (mul_pos (abs_pos.2 w0) h2).ne e2
  have f1 : ∀ v, 1 + env "a" * env "c" + env "b" * env "c" * v = 1 + (env "c" * (env "a" + env "b" * v)) := fun v => by ring
  have f2 : (Interp.real.withExt E).fn .abs (-1 + env "a" * env "c" + env "b" * env "c" * t) = |1 - (env "c" * (env "a" + env "b" * t))| := by
    rw [abs_sub_comm]
    change |_| = |_|
    congr 1
    ring
  have dw : HasDerivAt (fun v => (env "c" * (env "a" + env "b" * v))) (env "c" * env "b") t := by
    simpa using (((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")).const_mul (env "c")
  have sW := SlopeAt.of_deriv dw w0
  have sM := SlopeAt.of_deriv (dw.const_add 1) n1
  have sA : SlopeAt (fun v => 1 + 1 * (env "c" * (env "a" + env "b" * v))⁻¹) _ t := (sM.mul sW.inv).congr
    ((dw.continuousAt.eventually_ne w0).mono fun v v0 => one_add_inv v0)
  simp only [f1, f2, one_mul] at sA ⊢
  have dW : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs (env "c" * (env "a" + env "b" * t))) q := fun q => .inl (abs_pos.2 w0)
  have dM : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs (1 + (env "c" * (env "a" + env "b" * t)))) q := fun q => .inl (abs_pos.2 n1)
  have dN : ∀ q, (PowerExt.realWith E).powDefined |1 - (env "c" * (env "a" + env "b" * t))| q := fun q => .inl (abs_pos.2 n2)
  have W0 := L.pow_ne (dW (env "n" * 2⁻¹))
  have M0 := L.pow_ne (dM (env "n" * 2⁻¹))
  have N0 := L.pow_ne (dN (env "n" * 2⁻¹))
  have dA := C.left (env "n" * 2⁻¹)
  have A0 := L.pow_ne dA
  have B0 := L.pow_ne (C.right (env "n" * 2⁻¹))
  have hN : (PowerExt.realWith E).pow |1 - (env "c" * (env "a" + env "b" * t))| (env "n" * 2⁻¹) = (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs (env "c" * (env "a" + env "b" * t))) (env "n" * 2⁻¹) * (PowerExt.realWith E).pow (1 + -(env "c" * (env "a" + env "b" * t))⁻¹) (env "n" * 2⁻¹) := by
    rw [e2]
    exact pow_mul_pos (abs_pos.2 w0) h2
  replace X := X (env "n")
  clear e1 e2 h1 h2
  rw [hN, X]
  clear hN X
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs (env "c" * (env "a" + env "b" * v))) (env "n" * 2⁻¹) * (PowerExt.realWith E).pow (1 + (env "c" * (env "a" + env "b" * v))⁻¹) (env "n" * 2⁻¹) * ((PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs (1 + (env "c" * (env "a" + env "b" * v)))) (env "n" * 2⁻¹))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, (((((sW.abs E).pow L (dW _)).mul (sA.pow L dA)).mul ((sM.abs E).pow L (dM _)).inv).deriv_zero (by ring)), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · beta_reduce
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs (env "c" * (env "a" + env "b" * t))) (env "n" * 2⁻¹) = W at W0 ⊢
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs (1 + (env "c" * (env "a" + env "b" * t)))) (env "n" * 2⁻¹) = M at M0 ⊢
    field_simp
    ring

/-- The factors in front of the integral are the constant `(e/b²)^p` for `|a + b x| > 1`, with absolute values in the integral. -/
def rule86_real_form : CRule := {rule86 with
  id := rule86.id ++ "_real_form"
  result := (.app2 .mul (.pow (.app2 .mul (.var "e") (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.var "e") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))))) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := []}

/-- The heads `rule86_real_form` uses. -/
noncomputable def rule86_real_form.heads : List OSR.HeadSem := []

theorem rule86_real_form_v2fractional_real : CRule.HoldsFX rule86_real_form.heads rule86_real_form .real := by
  refine ⟨by simp [Supported, rule86_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule86_real_form, rule86] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hU⟩, w0, hs⟩ := ht
  obtain ⟨q1, q2, b0⟩ := hc
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have h1 := pos_of_powDefined C.left
  have h2 := pos_of_powDefined C.right
  have h3 := abs_pos.2 w0
  obtain ⟨e1, e2⟩ := abs_factors w0 h1 h2
  have eU : env "c" + env "d" * t + env "e" * t ^ 2 = env "e" * (env "b" ^ 2)⁻¹ *
      (|(env "a" + env "b" * t)| * |(env "a" + env "b" * t)| * ((1 + (env "a" + env "b" * t)⁻¹) * (1 + -(env "a" + env "b" * t)⁻¹))) := by
    rw [abs_mul_abs_self, show (env "a" + env "b" * t) * (env "a" + env "b" * t) * ((1 + (env "a" + env "b" * t)⁻¹) * (1 + -(env "a" + env "b" * t)⁻¹)) = (env "a" + env "b" * t) ^ 2 - 1 by
      field_simp
      ring]
    field_simp
    linear_combination env "b" * t * q1 + q2
  have hV := mul_pos (mul_pos h3 h3) (mul_pos h1 h2)
  have K0 : env "e" * (env "b" ^ 2)⁻¹ ≠ 0 := left_ne_zero_of_mul (eU ▸ L.pow.ne_zero _ _ hU)
  have hK : (∃ k : ℤ, env "p" = k) ∨ (Interp.real.withExt E).lt 0 (env "e" * (env "b" ^ 2)⁻¹) := by
    rcases hU with h | ⟨-, h⟩
    · rw [eU] at h
      exact .inr ((mul_pos_iff_of_pos_right hV).1 h)
    · exact .inl h
  obtain ⟨d1, d2, d3⟩ := L.split_constant J hK K0 eU hU
  have g1 : (Interp.real.withExt E).fn .abs (1 + -1 * env "a" + -1 * env "b" * t) = |(env "a" + env "b" * t)| * (1 + -(env "a" + env "b" * t)⁻¹) := by
    rw [← e2]
    change |_| = |_|
    congr 1
    ring
  have g2 : (Interp.real.withExt E).fn .abs (1 + env "a" + env "b" * t) = |(env "a" + env "b" * t)| * (1 + (env "a" + env "b" * t)⁻¹) := by
    rw [← e1]
    change |_| = |_|
    congr 1
    ring
  have d4 : ∀ q, (PowerExt.realWith E).powDefined (|(env "a" + env "b" * t)| * (1 + -(env "a" + env "b" * t)⁻¹)) q := fun q => .inl (mul_pos h3 h2)
  have d5 : ∀ q, (PowerExt.realWith E).powDefined (|(env "a" + env "b" * t)| * (1 + (env "a" + env "b" * t)⁻¹)) q := fun q => .inl (mul_pos h3 h1)
  have b1 : env "b" ^ 2 ≠ 0 := pow_ne_zero 2 b0
  have d6 := L.pow.ne_zero _ _ (d4 1)
  have d7 := L.pow.ne_zero _ _ (d5 1)
  have eN : env "p" + -1 * env "n" * 2⁻¹ = env "p" + -(env "n" * 2⁻¹) := by ring
  replace X := X (env "n")
  have W0 := L.pow_ne (show (PowerExt.realWith E).powDefined _ (env "n" * 2⁻¹) from .inl h3)
  have B0 := L.pow_ne (C.right (env "n" * 2⁻¹))
  simp only [g1, g2, d3, X, eN]
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow (env "e" * (env "b" ^ 2)⁻¹) (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, *]
  · rw [pow_mul_pos (mul_pos h3 h3) (mul_pos h1 h2), pow_mul_pos h3 h3, pow_mul_pos h1 h2, pow_mul_pos h3 h2, pow_mul_pos h3 h1,
      pow_add_pos h3, pow_add_pos h3, pow_add_pos h1, pow_add_pos h2, L.pow_neg (.inl h3), L.pow_neg (C.right _)]
    generalize (PowerExt.realWith E).pow |(env "a" + env "b" * t)| (env "n" * 2⁻¹) = W at W0 ⊢
    field_simp
    ring

end OSR.Rubi.S7_3_6
