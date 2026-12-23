module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_1_4.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rule7 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rule7 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule7, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, Smooth, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.arcsinh_near (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FnDeriv.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem rule27_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rule27 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rule27 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule27, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, Smooth, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.arcsinh_near (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FnDeriv.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule28_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule28.conditions listRule28.body listRule28.result
        listRule28.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule28 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {listRule28 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule28, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, Smooth, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.arcsinh_near (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FnDeriv.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem listRule28_v2fractional_real : CRule.HoldsFX listRule28.heads listRule28 .real :=
  ⟨by simp [Supported, listRule28.heads], fun E _ => listRule28_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule28_v2fractional_complex : CRule.HoldsFX listRule28.heads listRule28 .complex :=
  ⟨by simp [Supported, listRule28.heads], fun E _ => listRule28_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule30_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule30.conditions listRule30.body listRule30.result
        listRule30.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule30 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {listRule30 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule30, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, Smooth, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.arcsinh_near (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FnDeriv.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem listRule30_v2fractional_real : CRule.HoldsFX listRule30.heads listRule30 .real :=
  ⟨by simp [Supported, listRule30.heads], fun E _ => listRule30_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule30_v2fractional_complex : CRule.HoldsFX listRule30.heads listRule30 .complex :=
  ⟨by simp [Supported, listRule30.heads], fun E _ => listRule30_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S7_1_4
