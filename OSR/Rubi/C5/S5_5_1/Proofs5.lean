module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_5_1.Stated3
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReciprocalRoots
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: proofs by parts with any first integral -/

namespace OSR.Rubi.S5_5_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The cut is a curve where `1/(c x)` has a value. -/
theorem cutThin_sq {E : Ext ℂ} {F : Expr}
    (hF : Within (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) F = true) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" [] F
      [.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))] := by
  refine cutThin_of_varies fun env _ t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have h0 : env "c" * t ≠ 0 := by
    have h : (¬env "c" = 0 ∧ ¬t = 0) ∨ (PowerExt.complexWith E).powDefined (env "c" * t) (-1) := by
      simpa [DefinedF, evalF] using ((definedF_within F hF).1 ht.self_of_nhds)
    exact h.elim (fun h => mul_ne_zero h.1 h.2) ((Laws.complexWith E).pow.ne_zero _ _)
  refine ⟨.of_forall fun v => by simp [DefinedF, evalF], ((Varies.sq t).const_mul
    (c := env "c" ^ 2) (by simpa using left_ne_zero_of_mul h0)).congr fun v => ?_⟩
  simp [evalF, (Laws.complexWith E).pow.pow_two]

theorem rule25_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule25.body ∧
      (env "c" * env "x" ≠ 0 → RootOK I (env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalF I P env F = evalF I P env rule25.body) :
    AntiderivSharedHoldsF I P "x" rule25.conditions F rule25.result rule25.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rule25 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var
          "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root
        (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))))
    (C' := derivative% {rule25 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2
          .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int
          (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  have hS := (hD _ ((L.read _ _).2.2 hF)).2
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hv)).1
  simp only [rule25, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz hS ⊢
  have l0 : I.fnDefined .arccos ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := arccos_inv ic (a := 0) (b := env "c") (x := x)
    (hN.mono fun v hv => by rw [zero_add]; tauto) q1 (by simpa using q0) (by simp)
  have o0 := FnDeriv.arccos ic l0 z0 rfl
  have k0 : RootOK I (env "c" ^ 2 * x ^ 2) := hS q0
  have u0 : 1 - (env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow, sub_eq_add_neg]
  have k1 : RootOK I (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) :=
    u0 ▸ ⟨ic.arcsin_root _ ((ic.arccos_iff _).1 l0), z0⟩
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : env "c" ^ 2 * x ^ 2 + -1 * 1 = env "c" ^ 2 * x ^ 2 + -1 := by ring
  have v1 : 1 + -(env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
  obtain ⟨o1, o2⟩ := o0
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬x * (I.root (env "c" ^ 2 * x ^ 2) 2 * I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2) = 0 := mul_ne_zero q2 (mul_ne_zero w0 w1)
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
    | (generalize I.root (env "c" ^ 2 * x ^ 2) 2 = r at *
       generalize I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2 = q at *
       have w8 : (env "c" * x) ^ 2 = r ^ 2 := by linear_combination -1 * w2
       try simp only [w8]
       field_simp
       try ring1)

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_by_parts (.realWith E) (InvCalc.realWith E)
    (.real E) (fun _ h => ⟨h, fun h => rootOK_real.2 (by rw [← mul_pow]; positivity)⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(c² x²)`. -/
theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads], fun E _ => ⟨cutThin_sq (by decide),
    rule25_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

theorem rule26_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule26.body ∧
      (env "c" * env "x" ≠ 0 → RootOK I (env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalF I P env F = evalF I P env rule26.body) :
    AntiderivSharedHoldsF I P "x" rule26.conditions F rule26.result rule26.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rule26 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var
          "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root
        (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))))
    (C' := derivative% {rule26 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2
          .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int
          (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  have hS := (hD _ ((L.read _ _).2.2 hF)).2
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hv)).1
  simp only [rule26, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz hS ⊢
  have l0 : I.fnDefined .arcsin ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := arcsin_inv ic (a := 0) (b := env "c") (x := x)
    (hN.mono fun v hv => by rw [zero_add]; tauto) q1 (by simpa using q0) (by simp)
  have o0 := FnDeriv.arcsin ic l0 z0 rfl
  have k0 : RootOK I (env "c" ^ 2 * x ^ 2) := hS q0
  have u0 : 1 - (env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow, sub_eq_add_neg]
  have k1 : RootOK I (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) :=
    u0 ▸ ⟨ic.arcsin_root _ l0, z0⟩
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : env "c" ^ 2 * x ^ 2 + -1 * 1 = env "c" ^ 2 * x ^ 2 + -1 := by ring
  have v1 : 1 + -(env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
  obtain ⟨o1, o2⟩ := o0
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬x * (I.root (env "c" ^ 2 * x ^ 2) 2 * I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2) = 0 := mul_ne_zero q2 (mul_ne_zero w0 w1)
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
    | (generalize I.root (env "c" ^ 2 * x ^ 2) 2 = r at *
       generalize I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2 = q at *
       have w8 : (env "c" * x) ^ 2 = r ^ 2 := by linear_combination -1 * w2
       try simp only [w8]
       field_simp
       try ring1)

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads], fun E _ => rule26_by_parts (.realWith E) (InvCalc.realWith E)
    (.real E) (fun _ h => ⟨h, fun h => rootOK_real.2 (by rw [← mul_pow]; positivity)⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(c² x²)`. -/
theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads], fun E _ => ⟨cutThin_sq (by decide),
    rule26_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

theorem listRule33_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env listRule33.body ∧
      (env "c" * env "x" ≠ 0 → RootOK I (env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalF I P env F = evalF I P env listRule33.body) :
    AntiderivSharedHoldsF I P "x" listRule33.conditions F listRule33.result listRule33.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {listRule33 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var
          "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var
        "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))
        (.int 2)) (.int (-1)))))
    (C' := derivative% {listRule33 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
          (.var "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x")
          (.int 2))) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  have hS := (hD _ ((L.read _ _).2.2 hF)).2
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hv)).1
  simp only [listRule33, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz hS ⊢
  have l0 : I.fnDefined .arccos ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := arccos_inv ic (a := 0) (b := env "c") (x := x)
    (hN.mono fun v hv => by rw [zero_add]; tauto) q1 (by simpa using q0) (by simp)
  have o0 := FnDeriv.arccos ic l0 z0 rfl
  have k0 : RootOK I (env "c" ^ 2 * x ^ 2) := hS q0
  have u0 : 1 - (env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow, sub_eq_add_neg]
  have k1 : RootOK I (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) :=
    u0 ▸ ⟨ic.arcsin_root _ ((ic.arccos_iff _).1 l0), z0⟩
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : env "c" ^ 2 * x ^ 2 + -1 * 1 = env "c" ^ 2 * x ^ 2 + -1 := by ring
  have v1 : 1 + -(env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
  obtain ⟨o1, o2⟩ := o0
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬x * (I.root (env "c" ^ 2 * x ^ 2) 2 * I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2) = 0 := mul_ne_zero q2 (mul_ne_zero w0 w1)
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
    | (generalize I.root (env "c" ^ 2 * x ^ 2) 2 = r at *
       generalize I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2 = q at *
       have w8 : (env "c" * x) ^ 2 = r ^ 2 := by linear_combination -1 * w2
       try simp only [w8]
       field_simp
       try ring1)

theorem listRule33_v2fractional_real : CRule.HoldsFX listRule33.heads listRule33 .real :=
  ⟨by simp [Supported, listRule33.heads], fun E _ => listRule33_by_parts (.realWith E) (InvCalc.realWith E)
    (.real E) (fun _ h => ⟨h, fun h => rootOK_real.2 (by rw [← mul_pow]; positivity)⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(c² x²)`. -/
theorem listRule33_v2fractional_complex : CRule.HoldsFX listRule33.heads listRule33 .complex :=
  ⟨by simp [Supported, listRule33.heads], fun E _ => ⟨cutThin_sq (by decide),
    listRule33_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

theorem listRule34_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env listRule34.body ∧
      (env "c" * env "x" ≠ 0 → RootOK I (env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalF I P env F = evalF I P env listRule34.body) :
    AntiderivSharedHoldsF I P "x" listRule34.conditions F listRule34.result listRule34.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {listRule34 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var
          "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root
        (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))))
    (C' := derivative% {listRule34 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2
          .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int
          (-1))))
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
  have l0 : I.fnDefined .arcsin ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := arcsin_inv ic (a := 0) (b := env "c") (x := x)
    (hN.mono fun v hv => by rw [zero_add]; tauto) q1 (by simpa using q0) (by simp)
  have o0 := FnDeriv.arcsin ic l0 z0 rfl
  have k0 : RootOK I (env "c" ^ 2 * x ^ 2) := hS q0
  have u0 : 1 - (env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow, sub_eq_add_neg]
  have k1 : RootOK I (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) :=
    u0 ▸ ⟨ic.arcsin_root _ l0, z0⟩
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : env "c" ^ 2 * x ^ 2 + -1 * 1 = env "c" ^ 2 * x ^ 2 + -1 := by ring
  have v1 : 1 + -(env "c" * x)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * x ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
  obtain ⟨o1, o2⟩ := o0
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬x * (I.root (env "c" ^ 2 * x ^ 2) 2 * I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2) = 0 := mul_ne_zero q2 (mul_ne_zero w0 w1)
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
    | (generalize I.root (env "c" ^ 2 * x ^ 2) 2 = r at *
       generalize I.root (1 + -(env "c" ^ 2 * x ^ 2)⁻¹) 2 = q at *
       have w8 : (env "c" * x) ^ 2 = r ^ 2 := by linear_combination -1 * w2
       try simp only [w8]
       field_simp
       try ring1)

theorem listRule34_v2fractional_real : CRule.HoldsFX listRule34.heads listRule34 .real :=
  ⟨by simp [Supported, listRule34.heads], fun E _ => listRule34_by_parts (.realWith E) (InvCalc.realWith E)
    (.real E) (fun _ h => ⟨h, fun h => rootOK_real.2 (by rw [← mul_pow]; positivity)⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(c² x²)`. -/
theorem listRule34_v2fractional_complex : CRule.HoldsFX listRule34.heads listRule34 .complex :=
  ⟨by simp [Supported, listRule34.heads], fun E _ => ⟨cutThin_sq (by decide),
    listRule34_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

end

end OSR.Rubi.S5_5_1
