module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_5.Stated2
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: integration by parts with an integral of a general function

`√(1 - c² x²)/(√(-1 + c x) √(1 + c x))` is locally constant off the cut of `√(1 - c² x²)`. Over ℝ this root has no value
where `arccosh(c x)` has one, so the rules are proved over ℂ only, off the cut. -/

namespace OSR.Rubi.S7_2_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem cutThin_one_sub_sq {E : Ext ℂ} {cs : List Cond} {F : Expr}
    (h : ∀ (env : String → ℂ) (v : ℂ), DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
      (Function.update env "x" v) F → (Interp.complex.withExt E).fnDefined .arccosh (env "c" * v)) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F
      [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))))] := by
  refine cutThin_of_varies fun env _ t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerCalc.complexWith E
  have hc : env "c" ≠ 0 := fun h0 => by
    have h1 := h env t ht.self_of_nhds
    simp [h0, Interp.withExt, Interp.complex] at h1
    exact absurd h1 (by simp [Complex.slitPlane])
  refine ⟨.of_forall fun v => by simp [DefinedF, evalF], ?_⟩
  refine (((Varies.sq t).const_mul (c := -env "c" ^ 2) (neg_ne_zero.2 (pow_ne_zero 2 hc))).const_add 1).congr
    fun v => ?_
  simp [evalF, K.pow_two]

theorem rule5_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" rule5.conditions (cutAway rule5.body rule5.offCutComplex) rule5.result rule5.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rule5 with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I2"))))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))
    (C' := derivative% {rule5 with result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))), integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env _ x hF hN y z hz => ?_
  simp only [rule5, cutAway, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  have hR : P.powDefined (1 + -1 * env "c" ^ 2 * x ^ 2) (1 / 2) := hF.2.2.elim (fun h => (one_half_ne_int h.2.choose h.2.choose_spec.1).elim) id
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  have z1 : 1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g4 ((ic.root_sq _ g6).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  have w0 := L.pow.ne_zero _ _ hR
  have w1 : (1 + -1 * env "c" ^ 2 * x ^ 2)⁻¹ =
      -((1 + (env "c" * x))⁻¹ * (-1 + (env "c" * x))⁻¹) := by
    rw [← mul_inv, ← inv_neg]
    congr 1
    ring
  have j0 : I.rootDefined (1 + -1 * env "c" ^ 2 * x ^ 2) 2 := L.root_of_half _ _ 1 hR (by push_cast; norm_num)
  have q0 := ic.root_ne j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have u2 := ic.root_sq _ g5
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (try rw [w1]
       clear hF hN g1 g2 hR s0 o0
       generalize I.root (1 + env "c" * x) 2 = A at *
       generalize I.root (-1 + env "c" * x) 2 = B at *
       generalize I.root (1 + -1 * env "c" ^ 2 * x ^ 2) 2 = S at *
       field_simp
       ring)

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads], fun E _ => ⟨cutThin_one_sub_sq fun env v hv => by
      simp [rule5, DefinedF, evalF] at hv
      exact hv.2,
    rule5_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩⟩

theorem rule8_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" rule8.conditions (cutAway rule8.body rule8.offCutComplex) rule8.result rule8.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rule8 with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I2"))))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))
    (C' := derivative% {rule8 with result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))), integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env _ x hF hN y z hz => ?_
  simp only [rule8, cutAway, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  have hR : P.powDefined (1 + -1 * env "c" ^ 2 * x ^ 2) (1 / 2) := hF.2.2.elim (fun h => (one_half_ne_int h.2.choose h.2.choose_spec.1).elim) id
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  have z1 : 1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g4 ((ic.root_sq _ g6).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  have w0 := L.pow.ne_zero _ _ hR
  have w1 : (1 + -1 * env "c" ^ 2 * x ^ 2)⁻¹ =
      -((1 + (env "c" * x))⁻¹ * (-1 + (env "c" * x))⁻¹) := by
    rw [← mul_inv, ← inv_neg]
    congr 1
    ring
  have j0 : I.rootDefined (1 + -1 * env "c" ^ 2 * x ^ 2) 2 := L.root_of_half _ _ 1 hR (by push_cast; norm_num)
  have q0 := ic.root_ne j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have u2 := ic.root_sq _ g5
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (try rw [w1]
       clear hF hN g1 g2 hR s0 o0
       generalize I.root (1 + env "c" * x) 2 = A at *
       generalize I.root (-1 + env "c" * x) 2 = B at *
       generalize I.root (1 + -1 * env "c" ^ 2 * x ^ 2) 2 = S at *
       field_simp
       ring)

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads], fun E _ => ⟨cutThin_one_sub_sq fun env v hv => by
      simp [rule8, DefinedF, evalF] at hv
      exact hv.2,
    rule8_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩⟩

theorem rule27_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" rule27.conditions (cutAway rule27.body rule27.offCutComplex) rule27.result rule27.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rule27 with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I2"))))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))
    (C' := derivative% {rule27 with result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))), integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env _ x hF hN y z hz => ?_
  simp only [rule27, cutAway, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  have hR : P.powDefined (1 + -1 * env "c" ^ 2 * x ^ 2) (1 / 2) := hF.2.2.elim (fun h => (one_half_ne_int h.2.choose h.2.choose_spec.1).elim) id
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  have z1 : 1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g4 ((ic.root_sq _ g6).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  have w0 := L.pow.ne_zero _ _ hR
  have w1 : (1 + -1 * env "c" ^ 2 * x ^ 2)⁻¹ =
      -((1 + (env "c" * x))⁻¹ * (-1 + (env "c" * x))⁻¹) := by
    rw [← mul_inv, ← inv_neg]
    congr 1
    ring
  have j0 : I.rootDefined (1 + -1 * env "c" ^ 2 * x ^ 2) 2 := L.root_of_half _ _ 1 hR (by push_cast; norm_num)
  have q0 := ic.root_ne j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have u2 := ic.root_sq _ g5
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (try rw [w1]
       clear hF hN g1 g2 hR s0 o0
       generalize I.root (1 + env "c" * x) 2 = A at *
       generalize I.root (-1 + env "c" * x) 2 = B at *
       generalize I.root (1 + -1 * env "c" ^ 2 * x ^ 2) 2 = S at *
       field_simp
       ring)

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ => ⟨cutThin_one_sub_sq fun env v hv => by
      simp [rule27, DefinedF, evalF] at hv
      exact hv.2,
    rule27_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩⟩

theorem listRule23_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" listRule23.conditions (cutAway listRule23.body listRule23.offCutComplex) listRule23.result listRule23.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule23 with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I2")))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))
    (C' := derivative% {listRule23 with result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))), integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env _ x hF hN y z hz => ?_
  simp only [listRule23, cutAway, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  have hR : P.powDefined (1 + -1 * env "c" ^ 2 * x ^ 2) (1 / 2) := hF.2.2.elim (fun h => (one_half_ne_int h.2.choose h.2.choose_spec.1).elim) id
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  have z1 : 1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g4 ((ic.root_sq _ g6).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  have w0 := L.pow.ne_zero _ _ hR
  have w1 : (1 + -1 * env "c" ^ 2 * x ^ 2)⁻¹ =
      -((1 + (env "c" * x))⁻¹ * (-1 + (env "c" * x))⁻¹) := by
    rw [← mul_inv, ← inv_neg]
    congr 1
    ring
  have j0 : I.rootDefined (1 + -1 * env "c" ^ 2 * x ^ 2) 2 := L.root_of_half _ _ 1 hR (by push_cast; norm_num)
  have q0 := ic.root_ne j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have u2 := ic.root_sq _ g5
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (try rw [w1]
       clear hF hN g1 g2 hR s0 o0
       generalize I.root (1 + env "c" * x) 2 = A at *
       generalize I.root (-1 + env "c" * x) 2 = B at *
       generalize I.root (1 + -1 * env "c" ^ 2 * x ^ 2) 2 = S at *
       field_simp
       ring)

theorem listRule23_v2fractional_complex : CRule.HoldsFX listRule23.heads listRule23 .complex :=
  ⟨by simp [Supported, listRule23.heads], fun E _ => ⟨cutThin_one_sub_sq fun env v hv => by
      simp [listRule23, DefinedF, evalF] at hv
      exact hv.2,
    listRule23_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩⟩

theorem listRule24_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" listRule24.conditions (cutAway listRule24.body listRule24.offCutComplex) listRule24.result listRule24.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule24 with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I2")))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))
    (C' := derivative% {listRule24 with result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))), integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env _ x hF hN y z hz => ?_
  simp only [listRule24, cutAway, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  have hR : P.powDefined (1 + -1 * env "c" ^ 2 * x ^ 2) (1 / 2) := hF.2.2.elim (fun h => (one_half_ne_int h.2.choose h.2.choose_spec.1).elim) id
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  have z1 : 1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g4 ((ic.root_sq _ g6).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  have w0 := L.pow.ne_zero _ _ hR
  have w1 : (1 + -1 * env "c" ^ 2 * x ^ 2)⁻¹ =
      -((1 + (env "c" * x))⁻¹ * (-1 + (env "c" * x))⁻¹) := by
    rw [← mul_inv, ← inv_neg]
    congr 1
    ring
  have j0 : I.rootDefined (1 + -1 * env "c" ^ 2 * x ^ 2) 2 := L.root_of_half _ _ 1 hR (by push_cast; norm_num)
  have q0 := ic.root_ne j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have u2 := ic.root_sq _ g5
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (try rw [w1]
       clear hF hN g1 g2 hR s0 o0
       generalize I.root (1 + env "c" * x) 2 = A at *
       generalize I.root (-1 + env "c" * x) 2 = B at *
       generalize I.root (1 + -1 * env "c" ^ 2 * x ^ 2) 2 = S at *
       field_simp
       ring)

theorem listRule24_v2fractional_complex : CRule.HoldsFX listRule24.heads listRule24 .complex :=
  ⟨by simp [Supported, listRule24.heads], fun E _ => ⟨cutThin_one_sub_sq fun env v hv => by
      simp [listRule24, DefinedF, evalF] at hv
      exact hv.2,
    listRule24_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩⟩

theorem listRule29_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" listRule29.conditions (cutAway listRule29.body listRule29.offCutComplex) listRule29.result listRule29.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule29 with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I2")))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))
    (C' := derivative% {listRule29 with result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))), integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env _ x hF hN y z hz => ?_
  simp only [listRule29, cutAway, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  have hR : P.powDefined (1 + -1 * env "c" ^ 2 * x ^ 2) (1 / 2) := hF.2.2.elim (fun h => (one_half_ne_int h.2.choose h.2.choose_spec.1).elim) id
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  have z1 : 1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g4 ((ic.root_sq _ g6).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  have w0 := L.pow.ne_zero _ _ hR
  have w1 : (1 + -1 * env "c" ^ 2 * x ^ 2)⁻¹ =
      -((1 + (env "c" * x))⁻¹ * (-1 + (env "c" * x))⁻¹) := by
    rw [← mul_inv, ← inv_neg]
    congr 1
    ring
  have j0 : I.rootDefined (1 + -1 * env "c" ^ 2 * x ^ 2) 2 := L.root_of_half _ _ 1 hR (by push_cast; norm_num)
  have q0 := ic.root_ne j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have u2 := ic.root_sq _ g5
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (try rw [w1]
       clear hF hN g1 g2 hR s0 o0
       generalize I.root (1 + env "c" * x) 2 = A at *
       generalize I.root (-1 + env "c" * x) 2 = B at *
       generalize I.root (1 + -1 * env "c" ^ 2 * x ^ 2) 2 = S at *
       field_simp
       ring)

theorem listRule29_v2fractional_complex : CRule.HoldsFX listRule29.heads listRule29 .complex :=
  ⟨by simp [Supported, listRule29.heads], fun E _ => ⟨cutThin_one_sub_sq fun env v hv => by
      simp [listRule29, DefinedF, evalF] at hv
      exact hv.2,
    listRule29_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩⟩

end

end OSR.Rubi.S7_2_5
