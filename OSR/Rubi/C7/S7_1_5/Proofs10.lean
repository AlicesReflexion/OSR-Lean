module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_1_5.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSplit
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: integration by parts with `√(d + e x²) = √d √(1 + c² x²)` for `d > 0`, and `(d + e x²)^p` as a product with a square root -/

namespace OSR.Rubi.S7_1_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule14.heads : List OSR.HeadSem := []

theorem rule14_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule14] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, hd, hn, b0, c0⟩ := hc
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hx : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hN
  have r0 := ic.root_ne hr z0
  have rs := ic.root_sq _ hr
  obtain ⟨d1, d0⟩ := L.root_of_pos _ hd
  have d2 := ic.root_ne d1 d0
  have ds := ic.root_sq _ d1
  have eY : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by
    rw [he]
    ring
  have Y0 : env "d" * (1 + (env "c" * t) ^ 2) ≠ 0 := mul_ne_zero d0 z0
  have eR : I.root (env "d" + env "e" * t ^ 2) 2 = I.root (env "d") 2 * I.root (1 + (env "c" * t) ^ 2) 2 := by
    rw [eY] at hy ⊢
    rw [← L.pow_half _ Y0, ← L.pow_half _ d0, ← L.pow_half _ z0]
    exact (L.alg.mul_base _ _ _ (.inr hd) (L.root_pow _ _ hy Y0) (L.root_pow _ _ hr z0)).2
  obtain ⟨x1, x2⟩ := InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨w1, w2⟩ := InverseWeight.shift L hw 1 (by push_cast; ring : env "n" + 1 = _)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hv : HasDerivAt (fun v => env "f" + env "g" * v) (env "g") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
  have dW := (L.pow.deriv _ _ w1).comp t (((ic.arcsinh _ hN).comp t hu).const_mul (env "b") |>.const_add (env "a"))
  rw [add_sub_cancel_right] at dW
  have dX := (L.pow.deriv _ _ hx).comp t hv
  have ex := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" - 1 = _)).2
  have dY : HasDerivAt (fun v => env "d" + env "e" * v ^ 2) (env "e" * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
  have hB := ((dX.fun_mul dY).fun_mul dW).mul_const (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹
  have X0 := L.pow.ne_zero _ _ hx
  refine ⟨fun v => P.pow (env "f" + env "g" * v) (env "m") * (env "d" + env "e" * v ^ 2) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, fun _ => -(env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, _, fun v z₁ => by ring, hB,
    hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dW dX hu hv dY
    simp only [Function.comp_apply, ex, x2, w2, eR, zpow_neg, zpow_one]
    generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
    generalize env "a" + env "b" * I.fn .arcsinh (env "c" * t) = W at *
    generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
    generalize I.root (env "d") 2 = r at *
    simp only [he]
    field_simp
    simp only [rs, ds]
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule14_listRule8.heads : List OSR.HeadSem := []

theorem rule14_listRule8_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule14_listRule8.conditions rule14_listRule8.body rule14_listRule8.result rule14_listRule8.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule14_listRule8] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, hd, hn, b0, c0⟩ := hc
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hx : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hN
  have r0 := ic.root_ne hr z0
  have rs := ic.root_sq _ hr
  obtain ⟨d1, d0⟩ := L.root_of_pos _ hd
  have d2 := ic.root_ne d1 d0
  have ds := ic.root_sq _ d1
  have eY : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by
    rw [he]
    ring
  have Y0 : env "d" * (1 + (env "c" * t) ^ 2) ≠ 0 := mul_ne_zero d0 z0
  have eR : I.root (env "d" + env "e" * t ^ 2) 2 = I.root (env "d") 2 * I.root (1 + (env "c" * t) ^ 2) 2 := by
    rw [eY] at hy ⊢
    rw [← L.pow_half _ Y0, ← L.pow_half _ d0, ← L.pow_half _ z0]
    exact (L.alg.mul_base _ _ _ (.inr hd) (L.root_pow _ _ hy Y0) (L.root_pow _ _ hr z0)).2
  obtain ⟨x1, x2⟩ := InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨w1, w2⟩ := InverseWeight.shift L hw 1 (by push_cast; ring : env "n" + 1 = _)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hv : HasDerivAt (fun v => env "f" + env "g" * v) (env "g") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
  have dW := (L.pow.deriv _ _ w1).comp t (((ic.arcsinh _ hN).comp t hu).const_mul (env "b") |>.const_add (env "a"))
  rw [add_sub_cancel_right] at dW
  have dX := (L.pow.deriv _ _ hx).comp t hv
  have ex := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" - 1 = _)).2
  have dY : HasDerivAt (fun v => env "d" + env "e" * v ^ 2) (env "e" * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
  have hB := ((dX.fun_mul dY).fun_mul dW).mul_const (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹
  have X0 := L.pow.ne_zero _ _ hx
  refine ⟨fun v => P.pow (env "f" + env "g" * v) (env "m") * (env "d" + env "e" * v ^ 2) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, fun _ => -(env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, _, fun v z₁ => by ring, hB,
    hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dW dX hu hv dY
    simp only [Function.comp_apply, ex, x2, w2, eR, zpow_neg, zpow_one]
    generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
    generalize env "a" + env "b" * I.fn .arcsinh (env "c" * t) = W at *
    generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
    generalize I.root (env "d") 2 = r at *
    simp only [he]
    field_simp
    simp only [rs, ds]
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rule14_listRule8_v2fractional_real : CRule.HoldsFX rule14_listRule8.heads rule14_listRule8 .real :=
  ⟨by simp [Supported, rule14_listRule8.heads], fun E _ => rule14_listRule8_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule14_listRule8_v2fractional_complex : CRule.HoldsFX rule14_listRule8.heads rule14_listRule8 .complex :=
  ⟨by simp [Supported, rule14_listRule8.heads], fun E _ => rule14_listRule8_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule17.heads : List OSR.HeadSem := []

theorem rule17_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule17] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, hd, hn, b0, c0⟩ := hc
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hx : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hN
  have r0 := ic.root_ne hr z0
  have rs := ic.root_sq _ hr
  obtain ⟨d1, d0⟩ := L.root_of_pos _ hd
  have d2 := ic.root_ne d1 d0
  have ds := ic.root_sq _ d1
  have eY : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by
    rw [he]
    ring
  have Y0 : env "d" * (1 + (env "c" * t) ^ 2) ≠ 0 := mul_ne_zero d0 z0
  have eR : I.root (env "d" + env "e" * t ^ 2) 2 = I.root (env "d") 2 * I.root (1 + (env "c" * t) ^ 2) 2 := by
    rw [eY] at hy ⊢
    rw [← L.pow_half _ Y0, ← L.pow_half _ d0, ← L.pow_half _ z0]
    exact (L.alg.mul_base _ _ _ (.inr hd) (L.root_pow _ _ hy Y0) (L.root_pow _ _ hr z0)).2
  obtain ⟨x1, x2⟩ := InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨w1, w2⟩ := InverseWeight.shift L hw 1 (by push_cast; ring : env "n" + 1 = _)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hv : HasDerivAt (fun v => env "f" + env "g" * v) (env "g") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
  have dW := (L.pow.deriv _ _ w1).comp t (((ic.arcsinh _ hN).comp t hu).const_mul (env "b") |>.const_add (env "a"))
  rw [add_sub_cancel_right] at dW
  have dX := (L.pow.deriv _ _ hx).comp t hv
  have ex := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" - 1 = _)).2
  have hB := (dX.fun_mul dW).mul_const (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹
  have X0 := L.pow.ne_zero _ _ hx
  refine ⟨fun v => P.pow (env "f" + env "g" * v) (env "m") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, fun _ => -(env "g" * env "m") * (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, _, fun v z₁ => by ring, hB,
    hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dW dX hu hv
    simp only [Function.comp_apply, ex, x2, w2, eR, zpow_neg, zpow_one]
    generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
    generalize env "a" + env "b" * I.fn .arcsinh (env "c" * t) = W at *
    generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
    generalize I.root (env "d") 2 = r at *
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule17_listRule11.heads : List OSR.HeadSem := []

theorem rule17_listRule11_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule17_listRule11.conditions rule17_listRule11.body rule17_listRule11.result rule17_listRule11.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule17_listRule11] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, hd, hn, b0, c0⟩ := hc
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hx : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hN
  have r0 := ic.root_ne hr z0
  have rs := ic.root_sq _ hr
  obtain ⟨d1, d0⟩ := L.root_of_pos _ hd
  have d2 := ic.root_ne d1 d0
  have ds := ic.root_sq _ d1
  have eY : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by
    rw [he]
    ring
  have Y0 : env "d" * (1 + (env "c" * t) ^ 2) ≠ 0 := mul_ne_zero d0 z0
  have eR : I.root (env "d" + env "e" * t ^ 2) 2 = I.root (env "d") 2 * I.root (1 + (env "c" * t) ^ 2) 2 := by
    rw [eY] at hy ⊢
    rw [← L.pow_half _ Y0, ← L.pow_half _ d0, ← L.pow_half _ z0]
    exact (L.alg.mul_base _ _ _ (.inr hd) (L.root_pow _ _ hy Y0) (L.root_pow _ _ hr z0)).2
  obtain ⟨x1, x2⟩ := InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨w1, w2⟩ := InverseWeight.shift L hw 1 (by push_cast; ring : env "n" + 1 = _)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hv : HasDerivAt (fun v => env "f" + env "g" * v) (env "g") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
  have dW := (L.pow.deriv _ _ w1).comp t (((ic.arcsinh _ hN).comp t hu).const_mul (env "b") |>.const_add (env "a"))
  rw [add_sub_cancel_right] at dW
  have dX := (L.pow.deriv _ _ hx).comp t hv
  have ex := (InverseWeight.shift L hx (-1) (by push_cast; ring : env "m" - 1 = _)).2
  have hB := (dX.fun_mul dW).mul_const (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹
  have X0 := L.pow.ne_zero _ _ hx
  refine ⟨fun v => P.pow (env "f" + env "g" * v) (env "m") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, fun _ => -(env "g" * env "m") * (env "b" * env "c" * I.root (env "d") 2 * (env "n" + 1))⁻¹, _, fun v z₁ => by ring, hB,
    hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dW dX hu hv
    simp only [Function.comp_apply, ex, x2, w2, eR, zpow_neg, zpow_one]
    generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
    generalize env "a" + env "b" * I.fn .arcsinh (env "c" * t) = W at *
    generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
    generalize I.root (env "d") 2 = r at *
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rule17_listRule11_v2fractional_real : CRule.HoldsFX rule17_listRule11.heads rule17_listRule11 .real :=
  ⟨by simp [Supported, rule17_listRule11.heads], fun E _ => rule17_listRule11_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule17_listRule11_v2fractional_complex : CRule.HoldsFX rule17_listRule11.heads rule17_listRule11 .complex :=
  ⟨by simp [Supported, rule17_listRule11.heads], fun E _ => rule17_listRule11_by_parts (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule15.heads : List OSR.HeadSem := []

theorem rule15_linear [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule15] at hc ht ⊢
  read_rule at hc ht ⊢
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Y0 := L.pow.ne_zero _ _ hy
  have hr := H _ _ hy hc
  have r0 := L.root_ne hr Y0
  have h1 := L.root_pow _ (env "p" + -1 * 1 * 2⁻¹) hr Y0
  have h2 : P.pow (env "d" + env "e" * t ^ 2) (env "p") = P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) * I.root (env "d" + env "e" * t ^ 2) 2 := by
    have h3 := (L.alg.add _ _ (2⁻¹ : 𝕜) h1 (L.root_pow _ _ hr Y0)).2
    rw [L.pow_half _ Y0] at h3
    rw [← h3]; congr 1; ring
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (rw [h2]
     ring)

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ => rule15_linear (.realWith E) root_of_not_int_real⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads], fun E _ => rule15_linear (.complexWith E) root_of_not_int_complex⟩

noncomputable def rule19.heads : List OSR.HeadSem := []

theorem rule19_linear [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule19] at hc ht ⊢
  read_rule at hc ht ⊢
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Y0 := L.pow.ne_zero _ _ hy
  have hr := H _ _ hy hc
  have r0 := L.root_ne hr Y0
  have h1 := L.root_pow _ (env "p" + 1 * 2⁻¹) hr Y0
  have h2 : P.pow (env "d" + env "e" * t ^ 2) (env "p") = (I.root (env "d" + env "e" * t ^ 2) 2)⁻¹ * P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1 * 2⁻¹) := by
    have h3 := (L.alg.add _ _ (2⁻¹ : 𝕜) hy (L.root_pow _ _ hr Y0)).2
    rw [L.pow_half _ Y0] at h3
    rw [one_mul, h3]; field_simp
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (rw [h2]
     ring)

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_linear (.realWith E) root_of_not_int_real⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_linear (.complexWith E) root_of_not_int_complex⟩

end

end OSR.Rubi.S7_1_5
