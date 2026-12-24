module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_5.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: real forms of the rules by parts for a general function

The printed results have `√(1 - c² x²)`, which has no real value where `arccosh(c x)` has one. With
`1/(√(-1 + c x) √(1 + c x))` in the integral that remains, the coefficient is the constant `-b c`. -/

namespace OSR.Rubi.S7_2_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule5_real_form : CRule := {rule5 with
  id := rule5.id ++ "_real_form"
  conditions := []
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1"))
    (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.fn "Px" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]}

def rule5_real_form.heads : List OSR.HeadSem := []

theorem rule5_real_form_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" [] rule5.body rule5_real_form.result rule5_real_form.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rule5 with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rule5 with result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))), integrals := [("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rule5, Dom, val, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Smooth, evalF, evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

theorem rule5_real_form_v2fractional_real : CRule.HoldsFX rule5_real_form.heads rule5_real_form .real :=
  ⟨by simp [Supported, rule5_real_form.heads], fun E _ => rule5_real_form_by_parts (.realWith E) (InvCalc.realWith E)
    (CoshCalc.realWith E)⟩

def rule8_real_form : CRule := {rule8 with
  id := rule8.id ++ "_real_form"
  conditions := []
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1"))
    (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]}

def rule8_real_form.heads : List OSR.HeadSem := []

theorem rule8_real_form_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" [] rule8.body rule8_real_form.result rule8_real_form.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rule8 with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rule8 with result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))), integrals := [("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rule8, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Smooth, evalF, evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

theorem rule8_real_form_v2fractional_real : CRule.HoldsFX rule8_real_form.heads rule8_real_form .real :=
  ⟨by simp [Supported, rule8_real_form.heads], fun E _ => rule8_real_form_by_parts (.realWith E) (InvCalc.realWith E)
    (CoshCalc.realWith E)⟩

def rule27_real_form : CRule := {rule27 with
  id := rule27.id ++ "_real_form"
  conditions := []
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1"))
    (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]}

def rule27_real_form.heads : List OSR.HeadSem := []

theorem rule27_real_form_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" [] rule27.body rule27_real_form.result rule27_real_form.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rule27 with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rule27 with result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))), integrals := [("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rule27, Dom, val, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Smooth, evalF, evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

theorem rule27_real_form_v2fractional_real : CRule.HoldsFX rule27_real_form.heads rule27_real_form .real :=
  ⟨by simp [Supported, rule27_real_form.heads], fun E _ => rule27_real_form_by_parts (.realWith E) (InvCalc.realWith E)
    (CoshCalc.realWith E)⟩

def listRule23_real_form : CRule := {listRule23 with
  id := listRule23.id ++ "_real_form"
  conditions := []
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1"))
    (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.fn "Px" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]}

def listRule23_real_form.heads : List OSR.HeadSem := []

theorem listRule23_real_form_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" [] listRule23.body listRule23_real_form.result listRule23_real_form.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule23 with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {listRule23 with result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))), integrals := [("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [listRule23, Dom, val, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Smooth, evalF, evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

theorem listRule23_real_form_v2fractional_real : CRule.HoldsFX listRule23_real_form.heads listRule23_real_form .real :=
  ⟨by simp [Supported, listRule23_real_form.heads], fun E _ => listRule23_real_form_by_parts (.realWith E) (InvCalc.realWith E)
    (CoshCalc.realWith E)⟩

def listRule24_real_form : CRule := {listRule24 with
  id := listRule24.id ++ "_real_form"
  conditions := []
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1"))
    (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]}

def listRule24_real_form.heads : List OSR.HeadSem := []

theorem listRule24_real_form_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" [] listRule24.body listRule24_real_form.result listRule24_real_form.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule24 with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {listRule24 with result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))), integrals := [("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [listRule24, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Smooth, evalF, evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

theorem listRule24_real_form_v2fractional_real : CRule.HoldsFX listRule24_real_form.heads listRule24_real_form .real :=
  ⟨by simp [Supported, listRule24_real_form.heads], fun E _ => listRule24_real_form_by_parts (.realWith E) (InvCalc.realWith E)
    (CoshCalc.realWith E)⟩

def listRule29_real_form : CRule := {listRule29 with
  id := listRule29.id ++ "_real_form"
  conditions := []
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1"))
    (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]}

def listRule29_real_form.heads : List OSR.HeadSem := []

theorem listRule29_real_form_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" [] listRule29.body listRule29_real_form.result listRule29_real_form.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule29 with result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))), integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {listRule29 with result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))), integrals := [("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [listRule29, Dom, val, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Smooth, evalF, evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  obtain ⟨g5, g6⟩ := g1.self_of_nhds
  obtain ⟨g3, g4⟩ := g2.self_of_nhds
  have g7 := mul_ne_zero g3 g4
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

theorem listRule29_real_form_v2fractional_real : CRule.HoldsFX listRule29_real_form.heads listRule29_real_form .real :=
  ⟨by simp [Supported, listRule29_real_form.heads], fun E _ => listRule29_real_form_by_parts (.realWith E) (InvCalc.realWith E)
    (CoshCalc.realWith E)⟩

end

end OSR.Rubi.S7_2_5
