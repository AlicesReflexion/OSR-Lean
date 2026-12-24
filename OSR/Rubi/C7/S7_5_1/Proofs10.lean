module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_5_1.Stated
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReciprocalQuadratic

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: substitution by `1/x` with a root of `d + e x²` -/

namespace OSR.Rubi.S7_5_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `e + d/x²` has a root where `d + e x²` has one. -/
theorem reciprocal_ok_real {E : Ext ℝ} {d e x : ℝ} (x0 : x ≠ 0) (h : RootOK (Interp.real.withExt E) (d + e * x ^ 2)) :
    RootOK (Interp.real.withExt E) (e + d * (x ^ 2)⁻¹) := by
  rw [rootOK_real] at h ⊢
  have h1 : 0 < x ^ 2 := by positivity
  have h2 : d + e * x ^ 2 = (e + d * (x ^ 2)⁻¹) * x ^ 2 := by field_simp; ring
  exact (mul_pos_iff_of_pos_right h1).1 (h2 ▸ h)

/-- The cut is a curve for `d ≠ 0`, where `1/(c x)` has a value. -/
theorem cutThin_reciprocal {E : Ext ℂ} {F : Expr} {cs : List Cond}
    (hF : Within (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) F = true)
    (hd : Cond.ne (.var "d") (.int 0) ∈ cs) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F
      [.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))] := by
  refine cutThin_of_varies fun env hc t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have d0 : env "d" ≠ 0 := by simpa [CondF, evalF, DefinedF] using hc _ hd
  have h0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := ht.mono fun v hv => by
    have h : (¬env "c" = 0 ∧ ¬v = 0) ∨ (PowerExt.complexWith E).powDefined (env "c" * v) (-1) := by
      simpa [DefinedF, evalF] using ((definedF_within F hF).1 hv)
    exact h.elim (fun h => h.2) fun h => right_ne_zero_of_mul ((Laws.complexWith E).pow.ne_zero _ _ h)
  refine ⟨h0.mono fun v hv => by simp [DefinedF, evalF, hv, (Laws.complexWith E).pow.pow_two], ?_⟩
  refine ⟨fun v => env "d" * (-(2 * v) / (v ^ 2) ^ 2), (h0.filter_mono nhdsWithin_le_nhds).mono fun v hv => ⟨?_, ?_⟩⟩
  · refine ((((hasDerivAt_pow 2 v).fun_inv (pow_ne_zero 2 hv)).const_mul (env "d")).const_add (env "e")).congr_deriv
      (by simp) |>.congr_of_eventuallyEq (.of_forall fun w => ?_)
    simp [evalF, (Laws.complexWith E).pow.pow_two, (Laws.complexWith E).pow.pow_neg_one]
  · exact mul_ne_zero d0 (div_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero hv)) (pow_ne_zero 2 (pow_ne_zero 2 hv)))

theorem rule21_subst [CharZero 𝕜] (L : Laws I P) (_ : PowerReciprocal P) (hM : OpenMaps 𝕜) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule21.body ∧ (env "x" ≠ 0 →
      RootOK I (env "d" + env "e" * env "x" ^ 2) → RootOK I (env "e" + env "d" * (env "x" ^ 2)⁻¹)))
    (hV : ∀ env, evalF I P env F = evalF I P env rule21.body) :
    AntiderivSubstHoldsF I P "x" rule21.conditions F rule21.result rule21.integrals rule21.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule21] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hp, -⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (env "d" + env "e" * v ^ 2) 2 * (v * I.root (env "e" + env "d" * (v ^ 2)⁻¹) 2)⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hS := (hD _ ((L.read _ _).2.2 ht)).2
  replace ht := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 ht)).1
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [rule21] at ht ⊢
  read_rule at ht hS ⊢
  have hf : I.fnDefined .arccosh (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : RootOK I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  have rE : RootOK I (env "e" + env "d" * (t ^ 2)⁻¹) := hS t0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have d3 : P.powDefined t⁻¹ (2 * (env "p" + 1)) := he ▸ L.pow.int_defined _ _ (inv_ne_zero t0)
  have e3 : P.pow t⁻¹ (2 * (env "p" + 1)) = (t ^ (2 * k + 1))⁻¹ := by rw [he, L.pow.pow_int, inv_zpow]
  rw [hT] at e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q4 : ¬t * I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = 0 := mul_ne_zero t0 r0
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.reciprocal_factor t0 rU rE, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)⁻¹) (env "n") = V
    field_simp
  | assumption
  | tauto
  | skip

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ => rule21_subst (.realWith E) (.realWith E) openMaps_real
    (fun _ h => ⟨h, fun h0 h1 => reciprocal_ok_real h0 h1⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(e + d/x²)`. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads], fun E _ => ⟨cutThin_reciprocal (by decide) (by simp [rule21]),
    rule21_subst (.complexWith E) (.complexWith E) openMaps_complex
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two, (Laws.complexWith E).pow.pow_neg_one] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

theorem rule22_subst [CharZero 𝕜] (L : Laws I P) (_ : PowerReciprocal P) (hM : OpenMaps 𝕜) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule22.body ∧ (env "x" ≠ 0 →
      RootOK I (env "d" + env "e" * env "x" ^ 2) → RootOK I (env "e" + env "d" * (env "x" ^ 2)⁻¹)))
    (hV : ∀ env, evalF I P env F = evalF I P env rule22.body) :
    AntiderivSubstHoldsF I P "x" rule22.conditions F rule22.result rule22.integrals rule22.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule22] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hp, -⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (env "d" + env "e" * v ^ 2) 2 * (v * I.root (env "e" + env "d" * (v ^ 2)⁻¹) 2)⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hS := (hD _ ((L.read _ _).2.2 ht)).2
  replace ht := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 ht)).1
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [rule22] at ht ⊢
  read_rule at ht hS ⊢
  have hf : I.fnDefined .arcsinh (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : RootOK I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  have rE : RootOK I (env "e" + env "d" * (t ^ 2)⁻¹) := hS t0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have d3 : P.powDefined t⁻¹ (2 * (env "p" + 1)) := he ▸ L.pow.int_defined _ _ (inv_ne_zero t0)
  have e3 : P.pow t⁻¹ (2 * (env "p" + 1)) = (t ^ (2 * k + 1))⁻¹ := by rw [he, L.pow.pow_int, inv_zpow]
  rw [hT] at e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q4 : ¬t * I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = 0 := mul_ne_zero t0 r0
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.reciprocal_factor t0 rU rE, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)⁻¹) (env "n") = V
    field_simp
  | assumption
  | tauto
  | skip

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ => rule22_subst (.realWith E) (.realWith E) openMaps_real
    (fun _ h => ⟨h, fun h0 h1 => reciprocal_ok_real h0 h1⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(e + d/x²)`. -/
theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads], fun E _ => ⟨cutThin_reciprocal (by decide) (by simp [rule22]),
    rule22_subst (.complexWith E) (.complexWith E) openMaps_complex
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two, (Laws.complexWith E).pow.pow_neg_one] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

theorem rule31_subst [CharZero 𝕜] (L : Laws I P) (R : PowerReciprocal P) (hM : OpenMaps 𝕜) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule31.body ∧ (env "x" ≠ 0 →
      RootOK I (env "d" + env "e" * env "x" ^ 2) → RootOK I (env "e" + env "d" * (env "x" ^ 2)⁻¹)))
    (hV : ∀ env, evalF I P env F = evalF I P env rule31.body) :
    AntiderivSubstHoldsF I P "x" rule31.conditions F rule31.result rule31.integrals rule31.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule31] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hp, -⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (env "d" + env "e" * v ^ 2) 2 * (v * I.root (env "e" + env "d" * (v ^ 2)⁻¹) 2)⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hS := (hD _ ((L.read _ _).2.2 ht)).2
  replace ht := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 ht)).1
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [rule31] at ht ⊢
  read_rule at ht hS ⊢
  have hf : I.fnDefined .arccosh (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : RootOK I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  have rE : RootOK I (env "e" + env "d" * (t ^ 2)⁻¹) := hS t0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have dm : P.powDefined t (env "m") := by tauto
  have M0' := L.alg.ne_zero _ _ dm
  have d1 := L.pow.shift_defined t (env "m") (2 * k + 1) dm
  have e1 := L.pow.pow_add_int t (env "m") (2 * k + 1) t0
  obtain ⟨d2, e2⟩ := L.opposite d1 rfl
  obtain ⟨d3, e3⟩ := R _ _ d2
  rw [e2, e1, hT] at e3
  rw [neg_neg, ← he] at d3 e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q4 : ¬t * I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = 0 := mul_ne_zero t0 r0
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.reciprocal_factor t0 rU rE, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)⁻¹) (env "n") = V
    generalize P.pow t (env "m") = M at *
    have M0 : M ≠ 0 := M0'
    field_simp
  | assumption
  | tauto
  | skip

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads], fun E _ => rule31_subst (.realWith E) (.realWith E) openMaps_real
    (fun _ h => ⟨h, fun h0 h1 => reciprocal_ok_real h0 h1⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(e + d/x²)`. -/
theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads], fun E _ => ⟨cutThin_reciprocal (by decide) (by simp [rule31]),
    rule31_subst (.complexWith E) (.complexWith E) openMaps_complex
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two, (Laws.complexWith E).pow.pow_neg_one] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

theorem rule32_subst [CharZero 𝕜] (L : Laws I P) (R : PowerReciprocal P) (hM : OpenMaps 𝕜) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule32.body ∧ (env "x" ≠ 0 →
      RootOK I (env "d" + env "e" * env "x" ^ 2) → RootOK I (env "e" + env "d" * (env "x" ^ 2)⁻¹)))
    (hV : ∀ env, evalF I P env F = evalF I P env rule32.body) :
    AntiderivSubstHoldsF I P "x" rule32.conditions F rule32.result rule32.integrals rule32.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule32] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hp, -⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (env "d" + env "e" * v ^ 2) 2 * (v * I.root (env "e" + env "d" * (v ^ 2)⁻¹) 2)⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hS := (hD _ ((L.read _ _).2.2 ht)).2
  replace ht := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 ht)).1
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [rule32] at ht ⊢
  read_rule at ht hS ⊢
  have hf : I.fnDefined .arcsinh (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : RootOK I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  have rE : RootOK I (env "e" + env "d" * (t ^ 2)⁻¹) := hS t0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have dm : P.powDefined t (env "m") := by tauto
  have M0' := L.alg.ne_zero _ _ dm
  have d1 := L.pow.shift_defined t (env "m") (2 * k + 1) dm
  have e1 := L.pow.pow_add_int t (env "m") (2 * k + 1) t0
  obtain ⟨d2, e2⟩ := L.opposite d1 rfl
  obtain ⟨d3, e3⟩ := R _ _ d2
  rw [e2, e1, hT] at e3
  rw [neg_neg, ← he] at d3 e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q4 : ¬t * I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = 0 := mul_ne_zero t0 r0
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.reciprocal_factor t0 rU rE, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)⁻¹) (env "n") = V
    generalize P.pow t (env "m") = M at *
    have M0 : M ≠ 0 := M0'
    field_simp
  | assumption
  | tauto
  | skip

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ => rule32_subst (.realWith E) (.realWith E) openMaps_real
    (fun _ h => ⟨h, fun h0 h1 => reciprocal_ok_real h0 h1⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(e + d/x²)`. -/
theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads], fun E _ => ⟨cutThin_reciprocal (by decide) (by simp [rule32]),
    rule32_subst (.complexWith E) (.complexWith E) openMaps_complex
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two, (Laws.complexWith E).pow.pow_neg_one] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

end

end OSR.Rubi.S7_5_1
