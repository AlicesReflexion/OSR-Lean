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

theorem rule158_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" rule158.conditions rule158.body rule158.result rule158.integrals
        := by
  refine L.shared_reduction (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {rule158 with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var
        "g")) (.var "I2"))))
    (T' := derivative% {rule158 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e"))
          (.var "g")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule158, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rule158_v2fractional_real : CRule.HoldsFX rule158.heads rule158 .real :=
  ⟨by simp [Supported, rule158.heads], fun E _ => rule158_by_parts (.realWith E) (LogCalc.realWith
      E)⟩

theorem rule159_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivSharedHoldsF I P "x" rule159.conditions rule159.body rule159.result rule159.integrals
        := by
  refine L.shared_reduction (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {rule159 with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var
        "g")) (.var "I2"))))
    (T' := derivative% {rule159 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e"))
          (.var "g")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule159, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rule159_v2fractional_real : CRule.HoldsFX rule159.heads rule159 .real :=
  ⟨by simp [Supported, rule159.heads], fun E _ => rule159_by_parts (.realWith E) (LogCalc.realWith
      E)⟩

theorem listRule148_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule148.conditions listRule148.body listRule148.result
        listRule148.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule148 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {listRule148 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule148, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem listRule148_v2fractional_real : CRule.HoldsFX listRule148.heads listRule148 .real :=
  ⟨by simp [Supported, listRule148.heads], fun E _ => listRule148_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule148_v2fractional_complex : CRule.HoldsFX listRule148.heads listRule148 .complex :=
  ⟨by simp [Supported, listRule148.heads], fun E _ => listRule148_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule149_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule149.conditions listRule149.body listRule149.result
        listRule149.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {listRule149 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {listRule149 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule149, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem listRule149_v2fractional_real : CRule.HoldsFX listRule149.heads listRule149 .real :=
  ⟨by simp [Supported, listRule149.heads], fun E _ => listRule149_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule149_v2fractional_complex : CRule.HoldsFX listRule149.heads listRule149 .complex :=
  ⟨by simp [Supported, listRule149.heads], fun E _ => listRule149_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule150_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule150.conditions listRule150.body listRule150.result
        listRule150.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
    (V' := derivative% {listRule150 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "p")) (.var "I2")))
    (T' := derivative% {listRule150 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule150, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, Smooth,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arctanh (env "c" * x))) (env "p") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arctanh (env "c" * x))) (env "p" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arctanh (env "c" * x))) (env "p") * (env "a" + (env "b" * I.fn
      .arctanh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z6 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l6
  obtain ⟨s6, o6⟩ := FnDeriv.arctanh ic l6 rfl
  have e6 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have g6 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z6 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem listRule150_v2fractional_real : CRule.HoldsFX listRule150.heads listRule150 .real :=
  ⟨by simp [Supported, listRule150.heads], fun E _ => listRule150_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule150_v2fractional_complex : CRule.HoldsFX listRule150.heads listRule150 .complex :=
  ⟨by simp [Supported, listRule150.heads], fun E _ => listRule150_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule151_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule151.conditions listRule151.body listRule151.result
        listRule151.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
    (V' := derivative% {listRule151 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2
          .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "p")) (.var "I2")))
    (T' := derivative% {listRule151 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule151, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, Smooth,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arctanh ((env "c" * x)⁻¹))) (env "p") := by
      tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arctanh ((env "c" * x)⁻¹))) (env "p" + -1) = P.pow
      (env "a" + (env "b" * I.fn .arctanh ((env "c" * x)⁻¹))) (env "p") * (env "a" + (env "b" *
      I.fn .arctanh ((env "c" * x)⁻¹)))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arctanh ((env "c" * x)⁻¹) := by tauto
  have z6 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ l6
  obtain ⟨s6, o6⟩ := FnDeriv.arctanh ic l6 rfl
  have q6 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q6
  have q2 : x ≠ 0 := right_ne_zero_of_mul q6
  have e6 : 1 + -(env "c" * x)⁻¹ ^ 2 = -(1 + (((-1) * env "c" ^ 2) * x ^ 2)) * ((env "c" * x) ^
      2)⁻¹ := by
    field_simp
    ring
  have g6 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z6 ((sub_eq_add_neg _ _).trans
      (e6.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem listRule151_v2fractional_real : CRule.HoldsFX listRule151.heads listRule151 .real :=
  ⟨by simp [Supported, listRule151.heads], fun E _ => listRule151_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule151_v2fractional_complex : CRule.HoldsFX listRule151.heads listRule151 .complex :=
  ⟨by simp [Supported, listRule151.heads], fun E _ => listRule151_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule152_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule152.conditions listRule152.body listRule152.result
        listRule152.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule152 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {listRule152 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule152, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem listRule152_v2fractional_real : CRule.HoldsFX listRule152.heads listRule152 .real :=
  ⟨by simp [Supported, listRule152.heads], fun E _ => listRule152_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule152_v2fractional_complex : CRule.HoldsFX listRule152.heads listRule152 .complex :=
  ⟨by simp [Supported, listRule152.heads], fun E _ => listRule152_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule153_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule153.conditions listRule153.body listRule153.result
        listRule153.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {listRule153 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {listRule153 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule153, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem listRule153_v2fractional_real : CRule.HoldsFX listRule153.heads listRule153 .real :=
  ⟨by simp [Supported, listRule153.heads], fun E _ => listRule153_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule153_v2fractional_complex : CRule.HoldsFX listRule153.heads listRule153 .complex :=
  ⟨by simp [Supported, listRule153.heads], fun E _ => listRule153_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S7_3_4
