module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_5.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule43_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule43.conditions listRule43.body listRule43.result
        listRule43.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule43 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {listRule43 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule43, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, Smooth, evalF, evalArgsF,
    DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsin (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.arcsin_mul_near (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => by tauto)
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s0, o0⟩ := FnDeriv.arcsin ic l0 z0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem listRule43_v2fractional_real : CRule.HoldsFX listRule43.heads listRule43 .real :=
  ⟨by simp [Supported, listRule43.heads, Heads.polyQ], fun E _ => listRule43_by_parts (.realWith
      E) (InvCalc.realWith E)⟩

theorem listRule43_v2fractional_complex : CRule.HoldsFX listRule43.heads listRule43 .complex :=
  ⟨by simp [Supported, listRule43.heads, Heads.polyQ], fun E _ => listRule43_by_parts
      (.complexWith E) (InvCalc.complexWith E)⟩

theorem listRule44_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule44.conditions listRule44.body listRule44.result
        listRule44.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule44 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {listRule44 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule44, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, Smooth, evalF, evalArgsF,
    DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccos (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.arcsin_mul_near (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto))
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s0, o0⟩ := FnDeriv.arccos ic l0 z0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem listRule44_v2fractional_real : CRule.HoldsFX listRule44.heads listRule44 .real :=
  ⟨by simp [Supported, listRule44.heads, Heads.polyQ], fun E _ => listRule44_by_parts (.realWith
      E) (InvCalc.realWith E)⟩

theorem listRule44_v2fractional_complex : CRule.HoldsFX listRule44.heads listRule44 .complex :=
  ⟨by simp [Supported, listRule44.heads, Heads.polyQ], fun E _ => listRule44_by_parts
      (.complexWith E) (InvCalc.complexWith E)⟩

theorem listRule45_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule45.conditions listRule45.body listRule45.result
        listRule45.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {listRule45 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {listRule45 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule45, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    Smooth, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arcsin (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arcsin (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arcsin (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn .arcsin
      (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arcsin (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.arcsin_mul_near (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => by tauto)
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z6 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s6, o6⟩ := FnDeriv.arcsin ic l6 z6 rfl
  have e6 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem listRule45_v2fractional_real : CRule.HoldsFX listRule45.heads listRule45 .real :=
  ⟨by simp [Supported, listRule45.heads], fun E _ => listRule45_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule45_v2fractional_complex : CRule.HoldsFX listRule45.heads listRule45 .complex :=
  ⟨by simp [Supported, listRule45.heads], fun E _ => listRule45_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule46_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule46.conditions listRule46.body listRule46.result
        listRule46.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {listRule46 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2")))
    (T' := derivative% {listRule46 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule46, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    Smooth, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arccos (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arccos (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arccos (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn .arccos
      (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arccos (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.arcsin_mul_near (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto))
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z6 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s6, o6⟩ := FnDeriv.arccos ic l6 z6 rfl
  have e6 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem listRule46_v2fractional_real : CRule.HoldsFX listRule46.heads listRule46 .real :=
  ⟨by simp [Supported, listRule46.heads], fun E _ => listRule46_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule46_v2fractional_complex : CRule.HoldsFX listRule46.heads listRule46 .complex :=
  ⟨by simp [Supported, listRule46.heads], fun E _ => listRule46_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule47_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule47.conditions listRule47.body listRule47.result
        listRule47.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {listRule47 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {listRule47 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule47, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    Smooth, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arcsin (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arcsin (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arcsin (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn .arcsin
      (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arcsin (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.arcsin_mul_near (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => by tauto)
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z6 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s6, o6⟩ := FnDeriv.arcsin ic l6 z6 rfl
  have e6 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem listRule47_v2fractional_real : CRule.HoldsFX listRule47.heads listRule47 .real :=
  ⟨by simp [Supported, listRule47.heads], fun E _ => listRule47_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule47_v2fractional_complex : CRule.HoldsFX listRule47.heads listRule47 .complex :=
  ⟨by simp [Supported, listRule47.heads], fun E _ => listRule47_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule48_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule48.conditions listRule48.body listRule48.result
        listRule48.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {listRule48 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2")))
    (T' := derivative% {listRule48 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule48, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    Smooth, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arccos (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arccos (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arccos (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn .arccos
      (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arccos (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.arcsin_mul_near (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto))
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z6 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s6, o6⟩ := FnDeriv.arccos ic l6 z6 rfl
  have e6 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem listRule48_v2fractional_real : CRule.HoldsFX listRule48.heads listRule48 .real :=
  ⟨by simp [Supported, listRule48.heads], fun E _ => listRule48_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule48_v2fractional_complex : CRule.HoldsFX listRule48.heads listRule48 .complex :=
  ⟨by simp [Supported, listRule48.heads], fun E _ => listRule48_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule49_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule49.conditions listRule49.body listRule49.result
        listRule49.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule49 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {listRule49 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule49, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsEmpty.forall_iff, Smooth, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsin (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.arcsin_mul_near (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => by tauto)
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s0, o0⟩ := FnDeriv.arcsin ic l0 z0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem listRule49_v2fractional_real : CRule.HoldsFX listRule49.heads listRule49 .real :=
  ⟨by simp [Supported, listRule49.heads], fun E _ => listRule49_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule49_v2fractional_complex : CRule.HoldsFX listRule49.heads listRule49 .complex :=
  ⟨by simp [Supported, listRule49.heads], fun E _ => listRule49_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule50_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule50.conditions listRule50.body listRule50.result
        listRule50.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule50 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {listRule50 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule50, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsEmpty.forall_iff, Smooth, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccos (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.arcsin_mul_near (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto))
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s0, o0⟩ := FnDeriv.arccos ic l0 z0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem listRule50_v2fractional_real : CRule.HoldsFX listRule50.heads listRule50 .real :=
  ⟨by simp [Supported, listRule50.heads], fun E _ => listRule50_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule50_v2fractional_complex : CRule.HoldsFX listRule50.heads listRule50 .complex :=
  ⟨by simp [Supported, listRule50.heads], fun E _ => listRule50_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S5_1_5
