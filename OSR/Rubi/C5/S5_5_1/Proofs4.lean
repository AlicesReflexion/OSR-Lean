module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_5_1.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_5_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule33_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rule33 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int
        (-1)))) (.var "I2"))))
    (T' := derivative% {rule33 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int
          (-1)))) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule33, Dom, val, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    Smooth, evalF, evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccos ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have a0 : ∀ᶠ v in 𝓝 x, I.fnDefined .arcsin (env "c" * v)⁻¹ := hN.mono fun v hv => (ic.arccos_iff
      _).1 (by tauto)
  have b0 : HasDerivAt (fun v => (env "c" * v)⁻¹) (-env "c" / (env "c" * x) ^ 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (env "c")).fun_inv (by simpa using q0)
  have z0 := ic.arcsin_ne _ _ x a0 b0
    (div_ne_zero (neg_ne_zero.2 q1) (pow_ne_zero 2 q0))
  have g3 := ic.arcsin_root _ a0.self_of_nhds
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = (1 + ((-1) * (env "c" ^ 2 * x ^ 2)⁻¹)) := by ring
  obtain ⟨s0, o0⟩ := FnDeriv.arccos ic l0 z0 rfl
  rw [sub_eq_add_neg, e0] at g3 z0
  have g2 := ic.root_ne g3 z0
  have g9 := mul_ne_zero (pow_ne_zero 2 q2) g2
  have g10 := mul_ne_zero (pow_ne_zero 2 q1) (pow_ne_zero 2 q2)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun E _ => rule33_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads], fun E _ => rule33_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem rule34_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rule34 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2")))
    (T' := derivative% {rule34 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule34, Dom, val, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    Smooth, evalF, evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsin ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have a0 : ∀ᶠ v in 𝓝 x, I.fnDefined .arcsin (env "c" * v)⁻¹ := hN.mono fun v hv => by tauto
  have b0 : HasDerivAt (fun v => (env "c" * v)⁻¹) (-env "c" / (env "c" * x) ^ 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (env "c")).fun_inv (by simpa using q0)
  have z0 := ic.arcsin_ne _ _ x a0 b0
    (div_ne_zero (neg_ne_zero.2 q1) (pow_ne_zero 2 q0))
  have g3 := ic.arcsin_root _ a0.self_of_nhds
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = (1 + ((-1) * (env "c" ^ 2 * x ^ 2)⁻¹)) := by ring
  obtain ⟨s0, o0⟩ := FnDeriv.arcsin ic l0 z0 rfl
  rw [sub_eq_add_neg, e0] at g3 z0
  have g2 := ic.root_ne g3 z0
  have g9 := mul_ne_zero (pow_ne_zero 2 q2) g2
  have g10 := mul_ne_zero (pow_ne_zero 2 q1) (pow_ne_zero 2 q2)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads], fun E _ => rule34_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads], fun E _ => rule34_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule35_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule35.conditions listRule35.body listRule35.result
        listRule35.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {listRule35 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int
        (-1)))) (.var "I2")))
    (T' := derivative% {listRule35 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int
          (-1)))) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule35, Dom, val, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    Smooth, evalF, evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccos ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have a0 : ∀ᶠ v in 𝓝 x, I.fnDefined .arcsin (env "c" * v)⁻¹ := hN.mono fun v hv => (ic.arccos_iff
      _).1 (by tauto)
  have b0 : HasDerivAt (fun v => (env "c" * v)⁻¹) (-env "c" / (env "c" * x) ^ 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (env "c")).fun_inv (by simpa using q0)
  have z0 := ic.arcsin_ne _ _ x a0 b0
    (div_ne_zero (neg_ne_zero.2 q1) (pow_ne_zero 2 q0))
  have g3 := ic.arcsin_root _ a0.self_of_nhds
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = (1 + ((-1) * (env "c" ^ 2 * x ^ 2)⁻¹)) := by ring
  obtain ⟨s0, o0⟩ := FnDeriv.arccos ic l0 z0 rfl
  rw [sub_eq_add_neg, e0] at g3 z0
  have g2 := ic.root_ne g3 z0
  have g9 := mul_ne_zero (pow_ne_zero 2 q2) g2
  have g10 := mul_ne_zero (pow_ne_zero 2 q1) (pow_ne_zero 2 q2)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem listRule35_v2fractional_real : CRule.HoldsFX listRule35.heads listRule35 .real :=
  ⟨by simp [Supported, listRule35.heads], fun E _ => listRule35_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule35_v2fractional_complex : CRule.HoldsFX listRule35.heads listRule35 .complex :=
  ⟨by simp [Supported, listRule35.heads], fun E _ => listRule35_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule36_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule36.conditions listRule36.body listRule36.result
        listRule36.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {listRule36 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2")))
    (T' := derivative% {listRule36 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule36, Dom, val, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    Smooth, evalF, evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsin ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have a0 : ∀ᶠ v in 𝓝 x, I.fnDefined .arcsin (env "c" * v)⁻¹ := hN.mono fun v hv => by tauto
  have b0 : HasDerivAt (fun v => (env "c" * v)⁻¹) (-env "c" / (env "c" * x) ^ 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (env "c")).fun_inv (by simpa using q0)
  have z0 := ic.arcsin_ne _ _ x a0 b0
    (div_ne_zero (neg_ne_zero.2 q1) (pow_ne_zero 2 q0))
  have g3 := ic.arcsin_root _ a0.self_of_nhds
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = (1 + ((-1) * (env "c" ^ 2 * x ^ 2)⁻¹)) := by ring
  obtain ⟨s0, o0⟩ := FnDeriv.arcsin ic l0 z0 rfl
  rw [sub_eq_add_neg, e0] at g3 z0
  have g2 := ic.root_ne g3 z0
  have g9 := mul_ne_zero (pow_ne_zero 2 q2) g2
  have g10 := mul_ne_zero (pow_ne_zero 2 q1) (pow_ne_zero 2 q2)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem listRule36_v2fractional_real : CRule.HoldsFX listRule36.heads listRule36 .real :=
  ⟨by simp [Supported, listRule36.heads], fun E _ => listRule36_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule36_v2fractional_complex : CRule.HoldsFX listRule36.heads listRule36 .complex :=
  ⟨by simp [Supported, listRule36.heads], fun E _ => listRule36_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S5_5_1
