module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_1_6.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: `(a + b arcsinh(c + d x²))^n` with `c² = -1`, over ℂ (no real `c` meets the condition) -/

namespace OSR.Rubi.S7_1_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule6.heads : List OSR.HeadSem := []

theorem rule6_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule6] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hc2, d0⟩ := hc
  have hN : I.fnDefined .arcsinh (env "c" + env "d" * t ^ 2) := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" + env "d" * t ^ 2)) (env "n") := by tauto
  have w0 := L.pow.ne_zero _ _ hw
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hN
  have eS : ∀ v, 1 + (env "c" + env "d" * v ^ 2) ^ 2 = (2 * env "c" * env "d" * v ^ 2 + env "d" ^ 2 * v ^ 4) := fun v => by
    linear_combination hc2
  rw [eS] at hr z0
  have r0 := ic.root_ne hr z0
  have rs := ic.root_sq _ hr
  have t0 : t ≠ 0 := fun h => z0 (by rw [h]; ring)
  have du : HasDerivAt (fun v => env "c" + env "d" * v ^ 2) (env "d" * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (env "d")).const_add (env "c")
  have dA := (((ic.arcsinh _ hN).comp t du).const_mul (env "b")).const_add (env "a")
  rw [eS] at dA
  have dS0 : HasDerivAt (fun v => (2 * env "c" * env "d" * v ^ 2 + env "d" ^ 2 * v ^ 4)) (4 * env "d" * t * (env "c" + env "d" * t ^ 2)) t :=
    ((((hasDerivAt_pow 2 t).const_mul (2 * env "c" * env "d"))).fun_add
      ((hasDerivAt_pow 4 t).const_mul (env "d" ^ 2))).congr_deriv (by push_cast; ring)
  have dS := (ic.root _ hr z0).comp t dS0
  have dv := hasDerivAt_id' t
  obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (0) (by push_cast; ring : env "n" = _)
  obtain ⟨w2, e2⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  obtain ⟨w3, e3⟩ := InverseWeight.shift L hw (-2) (by push_cast; ring : env "n" + -1 * 2 = _)
  have e4 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "n" - 1 = _)).2
  have e5 := (InverseWeight.shift L hw (-2) (by push_cast; ring : env "n" + -1 * 1 - 1 = _)).2
  have dW := (L.pow.deriv _ _ w1).comp t dA
  have dW1 := (L.pow.deriv _ _ w2).comp t dA
  have dl : HasDerivAt (fun v => (env "d" * v)⁻¹) (-(env "d") * ((env "d" * t) ^ 2)⁻¹) t :=
    ((dv.const_mul (env "d")).fun_inv (by simp only [mul_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_and]; tauto)).congr_deriv (by rw [mul_one, div_eq_mul_inv])
  have hB := (dv.fun_mul dW).fun_add (((dS.const_mul (-(2 * env "b" * env "n"))).fun_mul dW1).fun_mul dl)
  refine ⟨fun v => v * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" + env "d" * v ^ 2)) (env "n") + -(2 * env "b" * env "n") * I.root (2 * env "c" * env "d" * v ^ 2 + env "d" ^ 2 * v ^ 4) 2 * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" + env "d" * v ^ 2)) (env "n" + -1 * 1) * (env "d" * v)⁻¹, fun _ => 4 * env "b" ^ 2 * env "n" * (env "n" + -1 * 1), _, fun v z₁ => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dW dW1 dl dS dS0 dA du dv
    simp only [Function.comp_apply]
    rw [e4, e5, e1, e2, e3]
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" + env "d" * t ^ 2)) (env "n") = N at *
    generalize env "a" + env "b" * I.fn .arcsinh (env "c" + env "d" * t ^ 2) = W at *
    generalize I.root (2 * env "c" * env "d" * t ^ 2 + env "d" ^ 2 * t ^ 4) 2 = s at *
    simp only [zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    field_simp
    simp only [rs]
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0), OfNat.ofNat_ne_zero]; tauto)

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_reduction (.complexWith E) (InvCalc.complexWith E)⟩

noncomputable def rule11.heads : List OSR.HeadSem := []

theorem rule11_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule11] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hc2, n1, n2, b0, d0⟩ := hc
  have hN : I.fnDefined .arcsinh (env "c" + env "d" * t ^ 2) := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" + env "d" * t ^ 2)) (env "n") := by tauto
  have w0 := L.pow.ne_zero _ _ hw
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hN
  have eS : ∀ v, 1 + (env "c" + env "d" * v ^ 2) ^ 2 = (2 * env "c" * env "d" * v ^ 2 + env "d" ^ 2 * v ^ 4) := fun v => by
    linear_combination hc2
  rw [eS] at hr z0
  have r0 := ic.root_ne hr z0
  have rs := ic.root_sq _ hr
  have t0 : t ≠ 0 := fun h => z0 (by rw [h]; ring)
  have du : HasDerivAt (fun v => env "c" + env "d" * v ^ 2) (env "d" * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (env "d")).const_add (env "c")
  have dA := (((ic.arcsinh _ hN).comp t du).const_mul (env "b")).const_add (env "a")
  rw [eS] at dA
  have dS0 : HasDerivAt (fun v => (2 * env "c" * env "d" * v ^ 2 + env "d" ^ 2 * v ^ 4)) (4 * env "d" * t * (env "c" + env "d" * t ^ 2)) t :=
    ((((hasDerivAt_pow 2 t).const_mul (2 * env "c" * env "d"))).fun_add
      ((hasDerivAt_pow 4 t).const_mul (env "d" ^ 2))).congr_deriv (by push_cast; ring)
  have dS := (ic.root _ hr z0).comp t dS0
  have dv := hasDerivAt_id' t
  obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (2) (by push_cast; ring : env "n" + 2 = _)
  obtain ⟨w2, e2⟩ := InverseWeight.shift L hw (1) (by push_cast; ring : env "n" + 1 = _)
  obtain ⟨w3, e3⟩ := InverseWeight.shift L hw (2) (by push_cast; ring : env "n" + 2 = _)
  have e4 := (InverseWeight.shift L hw (1) (by push_cast; ring : env "n" + 2 - 1 = _)).2
  have e5 := (InverseWeight.shift L hw (0) (by push_cast; ring : env "n" + 1 - 1 = _)).2
  have dW := (L.pow.deriv _ _ w1).comp t dA
  have dW1 := (L.pow.deriv _ _ w2).comp t dA
  have dl : HasDerivAt (fun v => (2 * env "b" * env "d" * (env "n" + 1) * v)⁻¹) (-(2 * env "b" * env "d" * (env "n" + 1)) * ((2 * env "b" * env "d" * (env "n" + 1) * t) ^ 2)⁻¹) t :=
    ((dv.const_mul (2 * env "b" * env "d" * (env "n" + 1))).fun_inv (by simp only [mul_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_and]; tauto)).congr_deriv (by rw [mul_one, div_eq_mul_inv])
  have hB := (((dv.fun_mul dW).mul_const (4 * env "b" ^ 2 * (env "n" + 1) * (env "n" + 2))⁻¹).fun_neg).fun_add ((dS.fun_mul dW1).fun_mul dl)
  refine ⟨fun v => -(v * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" + env "d" * v ^ 2)) (env "n" + 2) * (4 * env "b" ^ 2 * (env "n" + 1) * (env "n" + 2))⁻¹) + I.root (2 * env "c" * env "d" * v ^ 2 + env "d" ^ 2 * v ^ 4) 2 * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" + env "d" * v ^ 2)) (env "n" + 1) * (2 * env "b" * env "d" * (env "n" + 1) * v)⁻¹, fun _ => (4 * env "b" ^ 2 * (env "n" + 1) * (env "n" + 2))⁻¹, _, fun v z₁ => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dW dW1 dl dS dS0 dA du dv
    simp only [Function.comp_apply, e1, e2, e3, e4, e5]
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" + env "d" * t ^ 2)) (env "n") = N at *
    generalize env "a" + env "b" * I.fn .arcsinh (env "c" + env "d" * t ^ 2) = W at *
    generalize I.root (2 * env "c" * env "d" * t ^ 2 + env "d" ^ 2 * t ^ 4) 2 = s at *
    simp only [zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    field_simp
    simp only [rs]
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0), OfNat.ofNat_ne_zero]; tauto)

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_reduction (.complexWith E) (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S7_1_6
