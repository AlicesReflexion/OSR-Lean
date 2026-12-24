module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_3_4.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule158_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule158.conditions listRule158.body listRule158.result
        listRule158.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule158 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {listRule158 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule158, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FnDeriv.arctanh ic l0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem listRule158_v2fractional_real : CRule.HoldsFX listRule158.heads listRule158 .real :=
  ⟨by simp [Supported, listRule158.heads], fun E _ => listRule158_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule158_v2fractional_complex : CRule.HoldsFX listRule158.heads listRule158 .complex :=
  ⟨by simp [Supported, listRule158.heads], fun E _ => listRule158_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule159_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule159.conditions listRule159.body listRule159.result
        listRule159.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {listRule159 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {listRule159 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule159, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FnDeriv.arctanh ic l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = -(1 + (((-1) * env "c" ^ 2) * x ^ 2)) * ((env "c" * x) ^
      2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 ((sub_eq_add_neg _ _).trans
      (e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem listRule159_v2fractional_real : CRule.HoldsFX listRule159.heads listRule159 .real :=
  ⟨by simp [Supported, listRule159.heads], fun E _ => listRule159_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule159_v2fractional_complex : CRule.HoldsFX listRule159.heads listRule159 .complex :=
  ⟨by simp [Supported, listRule159.heads], fun E _ => listRule159_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule160_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" listRule160.conditions listRule160.body listRule160.result
        listRule160.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {listRule160 with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var
        "g")) (.var "I2")))
    (T' := derivative% {listRule160 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e"))
          (.var "g")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule160, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, Smooth, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" + (env "g" * x ^ 2)) := by tauto
  obtain ⟨s0, o0⟩ := FnDeriv.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem listRule160_v2fractional_real : CRule.HoldsFX listRule160.heads listRule160 .real :=
  ⟨by simp [Supported, listRule160.heads], fun E _ => listRule160_by_parts (.realWith E)
      (LogCalc.realWith E)⟩

theorem listRule161_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" listRule161.conditions listRule161.body listRule161.result
        listRule161.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {listRule161 with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var
        "g")) (.var "I2")))
    (T' := derivative% {listRule161 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e"))
          (.var "g")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule161, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, Smooth, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" + (env "g" * x ^ 2)) := by tauto
  obtain ⟨s0, o0⟩ := FnDeriv.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem listRule161_v2fractional_real : CRule.HoldsFX listRule161.heads listRule161 .real :=
  ⟨by simp [Supported, listRule161.heads], fun E _ => listRule161_by_parts (.realWith E)
      (LogCalc.realWith E)⟩

end

end OSR.Rubi.S7_3_4
