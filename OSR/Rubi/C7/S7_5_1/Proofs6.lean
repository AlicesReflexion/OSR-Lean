module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_5_1.Stated3
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReciprocalRoots
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: proofs by parts with any first integral -/

namespace OSR.Rubi.S7_5_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The cut is a curve where `1/(c x)` has a value. -/
theorem cutThin_neg_sq {E : Ext ℂ} {F : Expr}
    (hF : Within (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) F = true) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" [] F
      [.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))] := by
  refine cutThin_of_varies fun env _ t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have h0 : env "c" * t ≠ 0 := by
    have h : (¬env "c" = 0 ∧ ¬t = 0) ∨ (PowerExt.complexWith E).powDefined (env "c" * t) (-1) := by
      simpa [DefinedF, evalF] using ((definedF_within F hF).1 ht.self_of_nhds)
    exact h.elim (fun h => mul_ne_zero h.1 h.2) ((Laws.complexWith E).pow.ne_zero _ _)
  refine ⟨.of_forall fun v => by simp [DefinedF, evalF], ((Varies.sq t).const_mul
    (c := -1 * env "c" ^ 2) (by simpa using left_ne_zero_of_mul h0)).congr fun v => ?_⟩
  simp [evalF, (Laws.complexWith E).pow.pow_two]

theorem rule25_by_parts [CharZero 𝕜] (L : Laws I P) (hc : CoshCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule25.body)
    (hV : ∀ env, evalF I P env F = evalF I P env rule25.body) :
    AntiderivSharedHoldsF I P "x" rule25.conditions F rule25.result rule25.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rule25 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var
        "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1)
        (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2))))
    (C' := derivative% {rule25 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul
          (.var "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add
          (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)))
      integrals := []})
    (.inl rfl) rfl (by decide +kernel) (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF))
  replace hN := hN.mono fun v hv => (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hv))
  simp only [rule25, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 : -1 + (env "c" * x)⁻¹ ≠ 0 := by
    have h1 : HasDerivAt (fun v => (env "c" * v)⁻¹) (-env "c" / (env "c" * x) ^ 2) x := by
      exact (((hasDerivAt_id' x).const_mul (env "c")).fun_inv q0).congr_deriv (by rw [mul_one])
    exact hc.ne _ _ x (hN.mono fun v hv => by tauto) h1
      (div_ne_zero (neg_ne_zero.2 q1) (pow_ne_zero 2 q0))
  have o0 := FnDeriv.arccosh hc l0 z0 rfl
  obtain ⟨r1, r2, r3⟩ := hc.root _ l0
  obtain ⟨k1, k2, k3, k4⟩ := R.arccosh q0 ⟨r1, z0⟩ ⟨r2, r3⟩
  have e1 : 1 + -1 * env "c" * x = 1 + -(env "c" * x) := by ring
  have w1 := R.ne _ k1
  have w2 := R.ne _ k2
  have w3 := R.ne _ ⟨r1, z0⟩
  have w4 := R.ne _ ⟨r2, r3⟩
  have w5 : ¬x * I.root (1 + -(env "c" * x)) 2 * I.root (1 + env "c" * x) 2 = 0 :=
    mul_ne_zero (mul_ne_zero q2 w1) w2
  have k5 : (x * I.root (1 + -(env "c" * x)) 2 * I.root (1 + env "c" * x) 2)⁻¹ =
      (x * (env "c" * x * (I.root (-1 + (env "c" * x)⁻¹) 2 * I.root (1 + (env "c" * x)⁻¹) 2)))⁻¹ := by
    rw [mul_assoc, k4]
  have k6 := k2.1
  have k7 := k2.2
  have k8 := k3.1.1
  have k9 := k3.1.2
  have l1 := k1.1
  obtain ⟨o1, o2⟩ := o0
  subst hz
  simp only [Int.cast_ofNat, e1, one_mul, k3.2]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (rw [k5]
       generalize I.root (-1 + (env "c" * x)⁻¹) 2 = p, I.root (1 + (env "c" * x)⁻¹) 2 = q at *
       field_simp
       ring1)
    | (field_simp
       ring1)

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_by_parts (.realWith E) (CoshCalc.realWith E)
    (.real E) (fun _ h => h) fun _ => rfl⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_by_parts (.complexWith E) (CoshCalc.complexWith E)
    (.complex E) (fun _ h => h) fun _ => rfl⟩

theorem rule26_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule26.body ∧
      (env "c" * env "x" ≠ 0 → RootOK I (-1 * env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalF I P env F = evalF I P env rule26.body) :
    AntiderivSharedHoldsF I P "x" rule26.conditions F rule26.result rule26.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rule26 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))
        (.int 2)) (.int (-1)))))
    (C' := derivative% {rule26 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2
          .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x")
          (.int 2))) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  have hS := (hD _ ((L.read _ _).2.2 hF)).2
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hv)).1
  simp only [rule26, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz hS ⊢
  have l0 : I.fnDefined .arcsinh ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have o0 := FnDeriv.arcsinh ic l0 rfl
  have k0 : RootOK I (-1 * env "c" ^ 2 * x ^ 2) := hS q0
  have u0 : 1 + (env "c" * x)⁻¹ ^ 2 = 1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹ := by
    field_simp
  have k1 : RootOK I (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) := u0 ▸ ic.arcsinh_root _ l0
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : -1 + -1 * env "c" ^ 2 * x ^ 2 = -1 * env "c" ^ 2 * x ^ 2 + -1 := by ring
  have v1 := u0
  obtain ⟨o1, o2⟩ := o0
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬x * (I.root (-1 * env "c" ^ 2 * x ^ 2) 2 * I.root (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) 2) = 0 := mul_ne_zero q2 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w5 := k0.2
  have w6 := k2.1
  subst hz
  simp only [Int.cast_ofNat, v0, v1, k3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (generalize I.root (-1 * env "c" ^ 2 * x ^ 2) 2 = r at *
       generalize I.root (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) 2 = q at *
       have w8 : (env "c" * x) ^ 2 = -r ^ 2 := by linear_combination 1 * w2
       try simp only [w8]
       field_simp
       try ring1)

/-- Off the branch cut of `√(c² x²)`, which is the one of `√(-c² x²)`. -/
theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads], fun E _ => ⟨cutThin_neg_sq (by decide),
    rule26_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

theorem listRule33_by_parts [CharZero 𝕜] (L : Laws I P) (hc : CoshCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env listRule33.body)
    (hV : ∀ env, evalF I P env F = evalF I P env listRule33.body) :
    AntiderivSharedHoldsF I P "x" listRule33.conditions F listRule33.result listRule33.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {listRule33 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var
        "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1)
        (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2))))
    (C' := derivative% {listRule33 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul
          (.var "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add
          (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)))
      integrals := []})
    (.inl rfl) rfl (by decide +kernel) (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF))
  replace hN := hN.mono fun v hv => (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hv))
  simp only [listRule33, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 : -1 + (env "c" * x)⁻¹ ≠ 0 := by
    have h1 : HasDerivAt (fun v => (env "c" * v)⁻¹) (-env "c" / (env "c" * x) ^ 2) x := by
      exact (((hasDerivAt_id' x).const_mul (env "c")).fun_inv q0).congr_deriv (by rw [mul_one])
    exact hc.ne _ _ x (hN.mono fun v hv => by tauto) h1
      (div_ne_zero (neg_ne_zero.2 q1) (pow_ne_zero 2 q0))
  have o0 := FnDeriv.arccosh hc l0 z0 rfl
  obtain ⟨r1, r2, r3⟩ := hc.root _ l0
  obtain ⟨k1, k2, k3, k4⟩ := R.arccosh q0 ⟨r1, z0⟩ ⟨r2, r3⟩
  have e1 : 1 + -1 * env "c" * x = 1 + -(env "c" * x) := by ring
  have w1 := R.ne _ k1
  have w2 := R.ne _ k2
  have w3 := R.ne _ ⟨r1, z0⟩
  have w4 := R.ne _ ⟨r2, r3⟩
  have w5 : ¬x * I.root (1 + -(env "c" * x)) 2 * I.root (1 + env "c" * x) 2 = 0 :=
    mul_ne_zero (mul_ne_zero q2 w1) w2
  have k5 : (x * I.root (1 + -(env "c" * x)) 2 * I.root (1 + env "c" * x) 2)⁻¹ =
      (x * (env "c" * x * (I.root (-1 + (env "c" * x)⁻¹) 2 * I.root (1 + (env "c" * x)⁻¹) 2)))⁻¹ := by
    rw [mul_assoc, k4]
  have k6 := k2.1
  have k7 := k2.2
  have k8 := k3.1.1
  have k9 := k3.1.2
  have l1 := k1.1
  obtain ⟨o1, o2⟩ := o0
  subst hz
  simp only [Int.cast_ofNat, e1, one_mul, k3.2]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (rw [k5]
       generalize I.root (-1 + (env "c" * x)⁻¹) 2 = p, I.root (1 + (env "c" * x)⁻¹) 2 = q at *
       field_simp
       ring1)
    | (field_simp
       ring1)

theorem listRule33_v2fractional_real : CRule.HoldsFX listRule33.heads listRule33 .real :=
  ⟨by simp [Supported, listRule33.heads], fun E _ => listRule33_by_parts (.realWith E) (CoshCalc.realWith E)
    (.real E) (fun _ h => h) fun _ => rfl⟩

theorem listRule33_v2fractional_complex : CRule.HoldsFX listRule33.heads listRule33 .complex :=
  ⟨by simp [Supported, listRule33.heads], fun E _ => listRule33_by_parts (.complexWith E) (CoshCalc.complexWith E)
    (.complex E) (fun _ h => h) fun _ => rfl⟩

theorem listRule34_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env listRule34.body ∧
      (env "c" * env "x" ≠ 0 → RootOK I (-1 * env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalF I P env F = evalF I P env listRule34.body) :
    AntiderivSharedHoldsF I P "x" listRule34.conditions F listRule34.result listRule34.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {listRule34 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var
        "x")) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))))
    (C' := derivative% {listRule34 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
          (.var "x")) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int
          2))) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  have hS := (hD _ ((L.read _ _).2.2 hF)).2
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hv)).1
  simp only [listRule34, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz hS ⊢
  have l0 : I.fnDefined .arcsinh ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have o0 := FnDeriv.arcsinh ic l0 rfl
  have k0 : RootOK I (-1 * env "c" ^ 2 * x ^ 2) := hS q0
  have u0 : 1 + (env "c" * x)⁻¹ ^ 2 = 1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹ := by
    field_simp
  have k1 : RootOK I (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) := u0 ▸ ic.arcsinh_root _ l0
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : -1 + -1 * env "c" ^ 2 * x ^ 2 = -1 * env "c" ^ 2 * x ^ 2 + -1 := by ring
  have v1 := u0
  obtain ⟨o1, o2⟩ := o0
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬x * (I.root (-1 * env "c" ^ 2 * x ^ 2) 2 * I.root (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) 2) = 0 := mul_ne_zero q2 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w5 := k0.2
  have w6 := k2.1
  subst hz
  simp only [Int.cast_ofNat, v0, v1, k3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (generalize I.root (-1 * env "c" ^ 2 * x ^ 2) 2 = r at *
       generalize I.root (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) 2 = q at *
       have w8 : (env "c" * x) ^ 2 = -r ^ 2 := by linear_combination 1 * w2
       try simp only [w8]
       field_simp
       try ring1)

/-- Off the branch cut of `√(c² x²)`, which is the one of `√(-c² x²)`. -/
theorem listRule34_v2fractional_complex : CRule.HoldsFX listRule34.heads listRule34 .complex :=
  ⟨by simp [Supported, listRule34.heads], fun E _ => ⟨cutThin_neg_sq (by decide),
    listRule34_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

end

end OSR.Rubi.S7_5_1
