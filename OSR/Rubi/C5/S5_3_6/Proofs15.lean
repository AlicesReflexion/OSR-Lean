module

public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Rubi.C5.S5_3_6.Stated2
public import OSR.Toolkit.ConjugatePowers
public import OSR.Toolkit.ExponentialPowerQuadratic
public import OSR.Toolkit.LocallyConstantOffCut
public import OSR.Toolkit.LocallyConstantPowers
public import OSR.Toolkit.LocallyConstantScale

@[expose] public section

/-! # Rubi section 5.3.6: a constant or a locally constant factor taken out of the integral

The factors are quotients of powers of proportional bases.  Over ℝ a power of `x` has a value for `x > 0` only, unless the exponent is an
integer; the forms `rule<n>_real_form` have absolute values there, and hold for `x < 0` too. -/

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

theorem rule10_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule10.conditions
    rule10.body rule10.offCutComplex :=
  cutThin_cons_of_deriv (cutThin_of_nonzero "c" (cutThin_cons_of_deriv cutThin_nil fun env hc t hF => by
      refine ⟨fun v => env "c" * (env "d")⁻¹, hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rule10] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨hu, v0, hU⟩, hA⟩ := hv
      obtain ⟨z0, dz⟩ := hc
      exact ⟨by simp [*], hasDerivAt_linear_over _ _ _, mul_ne_zero z0 (inv_ne_zero dz)⟩)
      fun env h0 hc v hv e he => by
        have L := Laws.complexWith E
        have hc := L.conds hc
        have hv := (L.read _ _).2.1 hv
        obtain rfl := List.mem_singleton.1 he
        rw [(L.read _ _).1]
        refine (and_congr_left' (L.read _ _).2).2 ?_
        simp only [rule10] at hc hv ⊢
        read_rule at hc hv ⊢
        obtain ⟨⟨hu, v0, hU⟩, hA⟩ := hv
        have dz := hc
        rw [h0]
        simp [*]) fun env hc t hF => ⟨fun _ => 1, .of_forall fun v => by
      read_rule
      exact ⟨hasDerivAt_id' v, one_ne_zero⟩⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex := by
  refine holdsFX_cut_near_rec (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [Supported, rule10.heads])
    rule10_thin fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.complexWith E
  simp only [rule10, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, t0, hU⟩, hA⟩, hsx, hsz⟩ := ht
  have dz := hc
  have sX := slope_id t0
  have z0 : 1 + env "c" * t * (env "d")⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + env "c" * v * (env "d")⁻¹) (hasDerivAt_linear_over _ _ _) z0
  have sU : SlopeAt (fun v => env "c" + env "d" * v⁻¹) _ t := ((SlopeAt.const dz t).mul (sX.inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have dX : ∀ q, (PowerExt.complexWith E).powDefined t q := fun q => .inl hsx
  have dZ : ∀ q, (PowerExt.complexWith E).powDefined (1 + env "c" * t * (env "d")⁻¹) q := fun q => .inl hsz
  have X0 := L.pow_ne (dX (env "p"))
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExt.complexWith E).pow v (env "p") * (PowerExt.complexWith E).pow (env "c" + env "d" * v⁻¹) (env "p") * ((PowerExt.complexWith E).pow (1 + env "c" * v * (env "d")⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.deriv_mul_ratio sX sU sZ (dX _) hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, *]
  · simp [-mul_inv_rev, -one_mul, *]
  · exact mul_ratio_cancel X0 Z0

theorem rule51_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule51.conditions
    rule51.body rule51.offCutComplex :=
  cutThin_cons_of_deriv (cutThin_of_nonzero "c" (cutThin_cons_of_deriv cutThin_nil fun env hc t hF => by
      refine ⟨fun v => -(env "c" * (env "d")⁻¹ * (v ^ 2)⁻¹), hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rule51] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨hu, hU⟩, w0, hA⟩ := hv
      obtain ⟨z0, dz⟩ := hc
      have v0 := right_ne_zero_of_mul w0
      have a0 := left_ne_zero_of_mul w0
      exact ⟨by simp [*], hasDerivAt_inverse_over _ _ v0, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero z0 (inv_ne_zero dz)) (inv_ne_zero (pow_ne_zero 2 v0)))⟩)
      fun env h0 hc v hv e he => by
        have L := Laws.complexWith E
        have hc := L.conds hc
        have hv := (L.read _ _).2.1 hv
        obtain rfl := List.mem_singleton.1 he
        rw [(L.read _ _).1]
        refine (and_congr_left' (L.read _ _).2).2 ?_
        simp only [rule51] at hc hv ⊢
        read_rule at hc hv ⊢
        obtain ⟨⟨hu, hU⟩, w0, hA⟩ := hv
        have dz := hc
        have v0 := right_ne_zero_of_mul w0
        have a0 := left_ne_zero_of_mul w0
        rw [h0]
        simp [*]) fun env hc t hF => ⟨fun _ => 1, .of_forall fun v => by
      read_rule
      exact ⟨hasDerivAt_id' v, one_ne_zero⟩⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex := by
  refine holdsFX_cut_near_rec (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [Supported, rule51.heads])
    rule51_thin fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.complexWith E
  simp only [rule51, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, w0, hA⟩, hsx, hsz⟩ := ht
  have dz := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have sX := slope_id t0
  have z0 : 1 + env "c" * (env "d" * t)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + env "c" * (env "d" * v)⁻¹) (hasDerivAt_inverse_over _ _ t0) z0
  have sU : SlopeAt (fun v => env "c" + env "d" * v) _ t := ((SlopeAt.const dz t).mul (sX.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have dX : ∀ q, (PowerExt.complexWith E).powDefined t q := fun q => .inl hsx
  have dZ : ∀ q, (PowerExt.complexWith E).powDefined (1 + env "c" * (env "d" * t)⁻¹) q := fun q => .inl hsz
  have X0 := L.pow_ne (dX (env "p"))
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExt.complexWith E).pow (env "c" + env "d" * v) (env "p") * ((PowerExt.complexWith E).pow v (env "p") * ((PowerExt.complexWith E).pow (1 + env "c" * (env "d" * v)⁻¹) (env "p")))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.deriv_ratio_mul sX sU sZ (dX _) hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, *]
  · simp [-mul_inv_rev, -one_mul, *]
  · exact ratio_mul_cancel X0 Z0

theorem rule36_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule36.conditions
    rule36.body rule36.offCutComplex :=
  cutThin_cons_of_deriv (cutThin_of_nonzero "a" (cutThin_cons_of_deriv cutThin_nil fun env hc t hF => by
      refine ⟨fun v => 2 * env "a" ^ 2 * v, hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rule36] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨hu, q0, hU⟩, hA⟩ := hv
      have v0 : v ≠ 0 := fun h => q0 (by rw [h]; ring)
      exact ⟨hasDerivAt_quadratic _ _ _, mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc.1)) v0⟩)
      fun env h0 _ v hv e he => by
        have L := Laws.complexWith E
        obtain rfl := List.mem_singleton.1 he
        rw [(L.read _ _).1]
        refine (and_congr_left' (L.read _ _).2).2 ?_
        read_rule
        rw [h0]
        simp) fun env hc t hF => ⟨fun _ => 1, .of_forall fun v => by
      read_rule
      exact ⟨hasDerivAt_id' v, one_ne_zero⟩⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex := by
  refine holdsFX_cut_near_rec (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [Supported, rule36.heads])
    rule36_thin fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.complexWith E
  simp only [rule36, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, q0, hU⟩, hA⟩, hsx, hsz⟩ := ht
  have hd := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd, h]; ring)
  have sX := slope_id t0
  have z0 : 1 + env "a" ^ 2 * t ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + env "a" ^ 2 * v ^ 2) (hasDerivAt_quadratic _ _ _) z0
  have sU : SlopeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((SlopeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd]
      field_simp
      ring)
  have dX : ∀ q, (PowerExt.complexWith E).powDefined t q := fun q => .inl hsx
  have dZ : ∀ q, (PowerExt.complexWith E).powDefined (1 + env "a" ^ 2 * t ^ 2) q := fun q => .inl hsz
  have X0 := L.pow_ne (dX (2 * env "p"))
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExt.complexWith E).pow v (2 * env "p") * (PowerExt.complexWith E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExt.complexWith E).pow (1 + env "a" ^ 2 * v ^ 2) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.deriv_mul_ratio sX sU sZ (dX _) hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · clear hc hd; simp [-mul_inv_rev, -one_mul, *]
  · clear hc hd; simp [-mul_inv_rev, -one_mul, *]
  · exact mul_ratio_cancel X0 Z0

theorem rule54_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule54.conditions
    rule54.body rule54.offCutComplex :=
  cutThin_of_nonzero "d" (cutThin_cons_of_deriv cutThin_nil fun env hc t hF => by
      refine ⟨fun v => -(env "d" * (env "c")⁻¹ * (v ^ 2)⁻¹), hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rule54] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨v0, hU⟩, w0, hA⟩ := hv
      obtain ⟨z0, hp, hc0⟩ := hc
      have v0 := right_ne_zero_of_mul w0
      have a0 := left_ne_zero_of_mul w0
      exact ⟨by simp [*], hasDerivAt_inverse_over _ _ v0, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero z0 (inv_ne_zero hc0)) (inv_ne_zero (pow_ne_zero 2 v0)))⟩)
      fun env h0 hc v hv e he => by
        have L := Laws.complexWith E
        have hc := L.conds hc
        have hv := (L.read _ _).2.1 hv
        obtain rfl := List.mem_singleton.1 he
        rw [(L.read _ _).1]
        refine (and_congr_left' (L.read _ _).2).2 ?_
        simp only [rule54] at hc hv ⊢
        read_rule at hc hv ⊢
        obtain ⟨⟨v0, hU⟩, w0, hA⟩ := hv
        obtain ⟨hp, hc0⟩ := hc
        have v0 := right_ne_zero_of_mul w0
        have a0 := left_ne_zero_of_mul w0
        rw [h0]
        simp [*]

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex := by
  refine holdsFX_cut_near_rec (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [Supported, rule54.heads])
    rule54_thin fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.complexWith E
  simp only [rule54, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨t0, hU⟩, w0, hA⟩, hsz⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have sX := slope_id t0
  have z0 : 1 + env "d" * (env "c" * t)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + env "d" * (env "c" * v)⁻¹) (hasDerivAt_inverse_over _ _ t0) z0
  have sU : SlopeAt (fun v => env "c" + env "d" * v⁻¹) _ t := ((SlopeAt.const hc0 t).mul sZ).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp)
  have dZ : ∀ q, (PowerExt.complexWith E).powDefined (1 + env "d" * (env "c" * t)⁻¹) q := fun q => .inl hsz
  have X0 := t0
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExt.complexWith E).pow (env "c" + env "d" * v⁻¹) (env "p") * ((PowerExt.complexWith E).pow (1 + env "d" * (env "c" * v)⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.deriv_ratio sU sZ hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, *]
  · simp [-mul_inv_rev, -one_mul, *]
  · exact ratio_cancel₁ Z0

theorem rule56_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule56.conditions
    rule56.body rule56.offCutComplex :=
  cutThin_of_nonzero "d" (cutThin_cons_of_deriv cutThin_nil fun env hc t hF => by
      refine ⟨fun v => -(env "d" * (env "c")⁻¹ * (v ^ 2)⁻¹), hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rule56] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨hu, v0, hU⟩, w0, hA⟩ := hv
      obtain ⟨z0, hp, hc0⟩ := hc
      have v0 := right_ne_zero_of_mul w0
      have a0 := left_ne_zero_of_mul w0
      exact ⟨by simp [*], hasDerivAt_inverse_over _ _ v0, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero z0 (inv_ne_zero hc0)) (inv_ne_zero (pow_ne_zero 2 v0)))⟩)
      fun env h0 hc v hv e he => by
        have L := Laws.complexWith E
        have hc := L.conds hc
        have hv := (L.read _ _).2.1 hv
        obtain rfl := List.mem_singleton.1 he
        rw [(L.read _ _).1]
        refine (and_congr_left' (L.read _ _).2).2 ?_
        simp only [rule56] at hc hv ⊢
        read_rule at hc hv ⊢
        obtain ⟨⟨hu, v0, hU⟩, w0, hA⟩ := hv
        obtain ⟨hp, hc0⟩ := hc
        have v0 := right_ne_zero_of_mul w0
        have a0 := left_ne_zero_of_mul w0
        rw [h0]
        simp [*]

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule56_v2fractional_complex : CRule.HoldsFX rule56.heads rule56 .complex := by
  refine holdsFX_cut_near_rec (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [Supported, rule56.heads])
    rule56_thin fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.complexWith E
  simp only [rule56, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, t0, hU⟩, w0, hA⟩, hsz⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have sX := slope_id t0
  have z0 : 1 + env "d" * (env "c" * t)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + env "d" * (env "c" * v)⁻¹) (hasDerivAt_inverse_over _ _ t0) z0
  have sU : SlopeAt (fun v => env "c" + env "d" * v⁻¹) _ t := ((SlopeAt.const hc0 t).mul sZ).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp)
  have dZ : ∀ q, (PowerExt.complexWith E).powDefined (1 + env "d" * (env "c" * t)⁻¹) q := fun q => .inl hsz
  have X0 := t0
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExt.complexWith E).pow (env "c" + env "d" * v⁻¹) (env "p") * ((PowerExt.complexWith E).pow (1 + env "d" * (env "c" * v)⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.deriv_ratio sU sZ hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, *]
  · simp [-mul_inv_rev, -one_mul, *]
  · exact ratio_cancel Z0

theorem rule66_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule66.conditions
    rule66.body rule66.offCutComplex :=
  cutThin_cons_of_deriv (cutThin_cons_of_deriv cutThin_nil fun env hc t hF => by
      refine ⟨fun v => -(2 * (1 * (env "a" ^ 2)⁻¹) * (v ^ 3)⁻¹), hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rule66] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨hu, hU⟩, w0, hA⟩ := hv
      have hd := hc
      have v0 := right_ne_zero_of_mul w0
      have a0 := left_ne_zero_of_mul w0
      exact ⟨by simp [*], (hasDerivAt_inverse_square 1 (1 * (env "a" ^ 2)⁻¹) v0).congr_of_eventuallyEq (.of_forall fun v => by simp only [mul_inv]; ring), neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero one_ne_zero (inv_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0))))) (inv_ne_zero (pow_ne_zero 3 v0)))⟩) fun env hc t hF => ⟨fun _ => 1, .of_forall fun v => by
      read_rule
      exact ⟨hasDerivAt_id' v, one_ne_zero⟩⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule66_v2fractional_complex : CRule.HoldsFX rule66.heads rule66 .complex := by
  refine holdsFX_cut_near_rec (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [Supported, rule66.heads])
    rule66_thin fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.complexWith E
  simp only [rule66, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, w0, hA⟩, hsx, hsz⟩ := ht
  have hd := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have dz : env "d" ≠ 0 := by
    rw [hd]
    refine mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0)) fun h => L.pow.ne_zero _ _ hU ?_
    rw [hd, h]; ring
  have sX := slope_id t0
  have z0 : 1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) ((hasDerivAt_inverse_square 1 (1 * (env "a" ^ 2)⁻¹) t0).congr_of_eventuallyEq (.of_forall fun v => by simp only [mul_inv]; ring)) z0
  have sU : SlopeAt (fun v => env "c" + env "d" * v ^ 2) _ t := ((SlopeAt.const dz t).mul ((sX.mul sX).mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      have a0 := left_ne_zero_of_mul w0
      rw [hd]
      field_simp
      ring)
  have dX : ∀ q, (PowerExt.complexWith E).powDefined t q := fun q => .inl hsx
  have dZ : ∀ q, (PowerExt.complexWith E).powDefined (1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹) q := fun q => .inl hsz
  have X0 := L.pow_ne (dX (2 * env "p"))
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExt.complexWith E).pow (env "c" + env "d" * v ^ 2) (env "p") * ((PowerExt.complexWith E).pow v (2 * env "p") * ((PowerExt.complexWith E).pow (1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) (env "p")))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.deriv_ratio_mul sX sU sZ (dX _) hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · clear hc hd; simp [-mul_inv_rev, -one_mul, *]
  · clear hc hd; simp [-mul_inv_rev, -one_mul, *]
  · exact ratio_mul_cancel X0 Z0

theorem rule71_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule71.conditions
    rule71.body rule71.offCutComplex :=
  cutThin_cons_of_deriv cutThin_nil fun env hc t hF => by
      refine ⟨fun v => -(2 * (1 * (env "a" ^ 2)⁻¹) * (v ^ 3)⁻¹), hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rule71] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨hu, q0, hU⟩, w0, hA⟩ := hv
      have hd := hc
      have v0 := right_ne_zero_of_mul w0
      have a0 := left_ne_zero_of_mul w0
      have v0 : v ≠ 0 := fun h => q0 (by rw [h]; ring)
      exact ⟨by simp [*], (hasDerivAt_inverse_square 1 (1 * (env "a" ^ 2)⁻¹) v0).congr_of_eventuallyEq (.of_forall fun v => by simp only [mul_inv]; ring), neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero one_ne_zero (inv_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0))))) (inv_ne_zero (pow_ne_zero 3 v0)))⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule71_v2fractional_complex : CRule.HoldsFX rule71.heads rule71 .complex := by
  refine holdsFX_cut_near_rec (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [Supported, rule71.heads])
    rule71_thin fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.complexWith E
  simp only [rule71, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, q0, hU⟩, w0, hA⟩, hsz⟩ := ht
  have hd := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "c" ≠ 0 := by
    rw [hd]
    refine mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0)) fun h => L.pow.ne_zero _ _ hU ?_
    rw [hd, h]; ring
  have sX := slope_id t0
  have z0 : 1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) ((hasDerivAt_inverse_square 1 (1 * (env "a" ^ 2)⁻¹) t0).congr_of_eventuallyEq (.of_forall fun v => by simp only [mul_inv]; ring)) z0
  have sU : SlopeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((SlopeAt.const dz t).mul sZ).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      have a0 := left_ne_zero_of_mul w0
      rw [hd]
      field_simp)
  have dZ : ∀ q, (PowerExt.complexWith E).powDefined (1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹) q := fun q => .inl hsz
  have X0 := t0
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExt.complexWith E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExt.complexWith E).pow (1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.deriv_ratio sU sZ hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · clear hc hd; simp [-mul_inv_rev, -one_mul, *]
  · clear hc hd; simp [-mul_inv_rev, -one_mul, *]
  · exact ratio_cancel Z0

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real := by
  refine ⟨by simp [Supported, rule54.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.realWith E
  simp only [rule54] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨t0, hU⟩, w0, hA⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have dZ : (PowerExt.realWith E).powDefined (1 + env "d" * (env "c" * t)⁻¹) (env "p") := (L.split_constant (PowerIdentities.realWith E) (hp.imp_right id) hc0 (V := 1 + env "d" * (env "c" * t)⁻¹)
    (by field_simp) hU).2.1
  have sX := slope_id t0
  have z0 : 1 + env "d" * (env "c" * t)⁻¹ ≠ 0 := L.pow.ne_zero _ _ dZ
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + env "d" * (env "c" * v)⁻¹) (hasDerivAt_inverse_over _ _ t0) z0
  have sU : SlopeAt (fun v => env "c" + env "d" * v⁻¹) _ t := ((SlopeAt.const hc0 t).mul sZ).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp)
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow (env "c" + env "d" * v⁻¹) (env "p") * ((PowerExt.realWith E).pow (1 + env "d" * (env "c" * v)⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.deriv_ratio sU sZ hU dZ (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, absDefined_real, *]
  · simp [-mul_inv_rev, -one_mul, absDefined_real, *]
  · exact ratio_cancel₁ Z0

theorem rule56_v2fractional_real : CRule.HoldsFX rule56.heads rule56 .real := by
  refine ⟨by simp [Supported, rule56.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.realWith E
  simp only [rule56] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, t0, hU⟩, w0, hA⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have dZ : (PowerExt.realWith E).powDefined (1 + env "d" * (env "c" * t)⁻¹) (env "p") := (L.split_constant (PowerIdentities.realWith E) (hp.imp_right id) hc0 (V := 1 + env "d" * (env "c" * t)⁻¹)
    (by field_simp) hU).2.1
  have sX := slope_id t0
  have z0 : 1 + env "d" * (env "c" * t)⁻¹ ≠ 0 := L.pow.ne_zero _ _ dZ
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + env "d" * (env "c" * v)⁻¹) (hasDerivAt_inverse_over _ _ t0) z0
  have sU : SlopeAt (fun v => env "c" + env "d" * v⁻¹) _ t := ((SlopeAt.const hc0 t).mul sZ).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp)
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow (env "c" + env "d" * v⁻¹) (env "p") * ((PowerExt.realWith E).pow (1 + env "d" * (env "c" * v)⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.deriv_ratio sU sZ hU dZ (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, absDefined_real, *]
  · simp [-mul_inv_rev, -one_mul, absDefined_real, *]
  · exact ratio_cancel Z0

theorem rule71_v2fractional_real : CRule.HoldsFX rule71.heads rule71 .real := by
  refine ⟨by simp [Supported, rule71.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := Laws.realWith E
  simp only [rule71] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, q0, hU⟩, w0, hA⟩ := ht
  have hd := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "c" ≠ 0 := by
    rw [hd]
    refine mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0)) fun h => L.pow.ne_zero _ _ hU ?_
    rw [hd, h]; ring
  have sX := slope_id t0
  have z0 : 1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹ ≠ 0 := by positivity
  have sZ := SlopeAt.of_deriv (f := fun v => 1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) ((hasDerivAt_inverse_square 1 (1 * (env "a" ^ 2)⁻¹) t0).congr_of_eventuallyEq (.of_forall fun v => by simp only [mul_inv]; ring)) z0
  have sU : SlopeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((SlopeAt.const dz t).mul sZ).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      have a0 := left_ne_zero_of_mul w0
      rw [hd]
      field_simp)
  have dZ : (PowerExt.realWith E).powDefined (1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹) (env "p") := .inl (by positivity)
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExt.realWith E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExt.realWith E).pow (1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.deriv_ratio sU sZ hU dZ (by ring), ?_, ?_, ?_⟩
  · clear hc hd; simp [-mul_inv_rev, -one_mul, absDefined_real, *]
  · clear hc hd; simp [-mul_inv_rev, -one_mul, absDefined_real, *]
  · exact ratio_cancel Z0

end OSR.Rubi.S5_3_6
