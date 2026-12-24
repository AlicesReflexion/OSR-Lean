module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_5_1.Proofs5
public import OSR.Rubi.C5.S5_5_1.Stated
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReciprocalQuadratic
public import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: integration by parts of `x (d + e x²)^p arcsec(c x)` -/

namespace OSR.Rubi.S5_5_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem cutThin_sq' {E : Ext ℂ} {F : Expr} {cs : List Cond}
    (hF : Within (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) F = true) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F
      [.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))] :=
  fun env _ => cutThin_sq hF env (by simp)

theorem rule23_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule23.body ∧
      (env "c" * env "x" ≠ 0 → RootOK I (env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalF I P env F = evalF I P env rule23.body) :
    AntiderivRecHoldsF I P "x" rule23.conditions F rule23.result rule23.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have hS := (hD _ ((L.read _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hv)).1
  have ht := hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [rule23] at hc hF ht ⊢
  read_rule at hc hF ht hS ⊢
  obtain ⟨p1, e0⟩ := hc
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccos (env "c" * t)⁻¹ := by tauto
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hW⟩ := ic.arccos_inverse hu c0 u0 (hF.mono fun v hv => by tauto)
  have k0 : RootOK I (env "c" ^ 2 * t ^ 2) := hS u0
  have z1 : 1 - (env "c" * t)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * t ^ 2)⁻¹ := by rw [inv_pow, mul_pow, sub_eq_add_neg]
  have k1 : RootOK I (1 + -(env "c" ^ 2 * t ^ 2)⁻¹) :=
    z1 ▸ ⟨ic.arcsin_root _ ((ic.arccos_iff _).1 hf), ic.radicand_ne (ic.arcsin_root _ ((ic.arccos_iff _).1 hf)) s0⟩
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : env "c" ^ 2 * t ^ 2 + -1 * 1 = env "c" ^ 2 * t ^ 2 + -1 := by ring
  have sS : SlopeAt (fun v => env "c" ^ 2 * v ^ 2) (2 * t⁻¹) t :=
    ⟨k0.2, ((hasDerivAt_pow 2 t).const_mul (env "c" ^ 2)).congr_deriv (by simp; field_simp)⟩
  have hφ : HasDerivAt (fun v => -1 * env "b" * env "c" * (2 * env "e" * (env "p" + 1))⁻¹ * (v * (I.root (env "c" ^ 2 * v ^ 2) 2)⁻¹)) 0 t :=
    ((((slope_id t0).mul (sS.root L k0.1).inv).deriv_zero (by field_simp; ring)).const_mul _).congr_deriv (mul_zero _)
  have dU : HasDerivAt (fun v => env "d" + env "e" * v ^ 2) (2 * env "e" * t) t :=
    (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")).congr_deriv (by simp; ring)
  have hA := ((L.deriv_pow dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (2 * env "e" * (env "p" + 1))⁻¹
  have q0 := R.ne _ k0
  have q1 := R.ne _ k1
  have q2 := R.sq _ k0
  have q3 := k0.1
  have q4 := k2.1
  have q5 : ¬(t * (I.root (env "c" ^ 2 * t ^ 2) 2 * I.root (1 + -(env "c" ^ 2 * t ^ 2)⁻¹) 2)) = 0 := mul_ne_zero t0 (mul_ne_zero q0 q1)
  have q6 : ¬(2 * env "e" * (env "p" + 1)) = 0 := mul_ne_zero (mul_ne_zero two_ne_zero e0) p1
  have q7 : ¬(2 * env "e" * (env "p" + 1) * I.root (env "c" ^ 2 * t ^ 2) 2) = 0 := mul_ne_zero q6 q0
  rw [z1, add_assoc, add_neg_cancel, add_zero] at hA
  simp only [v0, k3]
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * (env "a" + env "b" * I.fn .arccos (env "c" * v)⁻¹) * (2 * env "e" * (env "p" + 1))⁻¹,
    fun v => -1 * env "b" * env "c" * (2 * env "e" * (env "p" + 1))⁻¹ * (v * (I.root (env "c" ^ 2 * v ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hφ, ?_, ?_, ?_⟩
  · simp only [mul_inv]
    ring
  rotate_right
  · clear hA hφ sS hW hu
    beta_reduce
    rw [e1]
    generalize I.root (1 + -(env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize I.root (env "c" ^ 2 * t ^ 2) 2 = q at *
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X
    generalize I.fn .arccos (env "c" * t)⁻¹ = Y
    generalize (env "d" + env "e" * t ^ 2) = Z
    have q8 : (env "c" * t) ^ 2 = q ^ 2 := by rw [q2]; ring
    rw [q8]
    have p2 : env "p" + 1 ≠ 0 := p1
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun E _ => rule23_by_parts (.realWith E) (InvCalc.realWith E)
    (.real E) (fun _ h => ⟨h, fun h => rootOK_real.2 (by rw [← mul_pow]; positivity)⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(c² x²)`. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads], fun E _ => ⟨cutThin_sq' (by decide),
    rule23_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

theorem rule24_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule24.body ∧
      (env "c" * env "x" ≠ 0 → RootOK I (env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalF I P env F = evalF I P env rule24.body) :
    AntiderivRecHoldsF I P "x" rule24.conditions F rule24.result rule24.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have hS := (hD _ ((L.read _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hv)).1
  have ht := hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [rule24] at hc hF ht ⊢
  read_rule at hc hF ht hS ⊢
  obtain ⟨p1, e0⟩ := hc
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arcsin (env "c" * t)⁻¹ := by tauto
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hW⟩ := ic.arcsin_inverse hu c0 u0 (hF.mono fun v hv => by tauto)
  have k0 : RootOK I (env "c" ^ 2 * t ^ 2) := hS u0
  have z1 : 1 - (env "c" * t)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * t ^ 2)⁻¹ := by rw [inv_pow, mul_pow, sub_eq_add_neg]
  have k1 : RootOK I (1 + -(env "c" ^ 2 * t ^ 2)⁻¹) :=
    z1 ▸ ⟨ic.arcsin_root _ hf, ic.radicand_ne (ic.arcsin_root _ hf) s0⟩
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : env "c" ^ 2 * t ^ 2 + -1 * 1 = env "c" ^ 2 * t ^ 2 + -1 := by ring
  have sS : SlopeAt (fun v => env "c" ^ 2 * v ^ 2) (2 * t⁻¹) t :=
    ⟨k0.2, ((hasDerivAt_pow 2 t).const_mul (env "c" ^ 2)).congr_deriv (by simp; field_simp)⟩
  have hφ : HasDerivAt (fun v => env "b" * env "c" * (2 * env "e" * (env "p" + 1))⁻¹ * (v * (I.root (env "c" ^ 2 * v ^ 2) 2)⁻¹)) 0 t :=
    ((((slope_id t0).mul (sS.root L k0.1).inv).deriv_zero (by field_simp; ring)).const_mul _).congr_deriv (mul_zero _)
  have dU : HasDerivAt (fun v => env "d" + env "e" * v ^ 2) (2 * env "e" * t) t :=
    (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")).congr_deriv (by simp; ring)
  have hA := ((L.deriv_pow dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (2 * env "e" * (env "p" + 1))⁻¹
  have q0 := R.ne _ k0
  have q1 := R.ne _ k1
  have q2 := R.sq _ k0
  have q3 := k0.1
  have q4 := k2.1
  have q5 : ¬(t * (I.root (env "c" ^ 2 * t ^ 2) 2 * I.root (1 + -(env "c" ^ 2 * t ^ 2)⁻¹) 2)) = 0 := mul_ne_zero t0 (mul_ne_zero q0 q1)
  have q6 : ¬(2 * env "e" * (env "p" + 1)) = 0 := mul_ne_zero (mul_ne_zero two_ne_zero e0) p1
  have q7 : ¬(2 * env "e" * (env "p" + 1) * I.root (env "c" ^ 2 * t ^ 2) 2) = 0 := mul_ne_zero q6 q0
  rw [z1, add_assoc, add_neg_cancel, add_zero] at hA
  simp only [v0, k3]
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * (env "a" + env "b" * I.fn .arcsin (env "c" * v)⁻¹) * (2 * env "e" * (env "p" + 1))⁻¹,
    fun v => env "b" * env "c" * (2 * env "e" * (env "p" + 1))⁻¹ * (v * (I.root (env "c" ^ 2 * v ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hφ, ?_, ?_, ?_⟩
  · simp only [mul_inv]
    ring
  rotate_right
  · clear hA hφ sS hW hu
    beta_reduce
    rw [e1]
    generalize I.root (1 + -(env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize I.root (env "c" ^ 2 * t ^ 2) 2 = q at *
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X
    generalize I.fn .arcsin (env "c" * t)⁻¹ = Y
    generalize (env "d" + env "e" * t ^ 2) = Z
    have q8 : (env "c" * t) ^ 2 = q ^ 2 := by rw [q2]; ring
    rw [q8]
    have p2 : env "p" + 1 ≠ 0 := p1
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads], fun E _ => rule24_by_parts (.realWith E) (InvCalc.realWith E)
    (.real E) (fun _ h => ⟨h, fun h => rootOK_real.2 (by rw [← mul_pow]; positivity)⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(c² x²)`. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads], fun E _ => ⟨cutThin_sq' (by decide),
    rule24_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

end

end OSR.Rubi.S5_5_1
