module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_4.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rule11 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x")
        (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul
        (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var
        "c") (.var "x"))) (.int 2))) (.int (-1))))) (.var "I2"))))
    (C := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .root (.app2 .add
        (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .mul
        (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2
        .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1))))))
    (C' := derivative% {rule11 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .root (.app2
          .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow
          (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int
          2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))
          (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [rule11, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, mul_one,
    IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_true] at hb hF hN hz ⊢
  obtain ⟨he, ⟨-, k, hk⟩, -⟩ := hb
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  have d0' : P.powDefined (env "d" + (env "e" * x ^ 2)) (env "p") := by tauto
  have w0 := L.pow.ne_zero _ _ d0'
  have j0 : I.rootDefined (env "d" + (env "e" * x ^ 2)) 2 :=
    L.root_of_half _ _ (k + 1) d0' (by push_cast; linear_combination hk)
  have q0 := ic.root_ne j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have w1 : (1 + (env "c" * x)) ≠ 0 := fun h => pow_ne_zero 2 g4 (u1.trans h)
  have u2 := ic.root_sq _ g5
  have w2 : ((-1) + (env "c" * x)) ≠ 0 := fun h => pow_ne_zero 2 g3 (u2.trans h)
  have c0 : (env "d" + (env "e" * x ^ 2)) * (env "d" + (env "e" * x ^ 2))⁻¹ = 1 := mul_inv_cancel₀
      w0
  have c2 : ((-1) + (env "c" * x)) * ((-1) + (env "c" * x))⁻¹ = 1 := mul_inv_cancel₀ w2
  have c1 : (1 + (env "c" * x)) * (1 + (env "c" * x))⁻¹ = 1 := mul_inv_cancel₀ w1
  have key : 2 * env "e" * x * (env "d" + (env "e" * x ^ 2))⁻¹ - env "c" * ((1 + (env "c" * x))⁻¹
      + ((-1) + (env "c" * x))⁻¹) = 0 := by
    linear_combination -2 * x * (env "d" + (env "e" * x ^ 2))⁻¹ * (1 + (env "c" * x))⁻¹ * ((-1) +
        (env "c" * x))⁻¹ * he - 2 * env "e" * x * (env "d" + (env "e" * x ^ 2))⁻¹ * (((-1) + (env
        "c" * x)) * ((-1) + (env "c" * x))⁻¹ * c1 + c2) + env "c" * (1 + (env "c" * x))⁻¹ * c2 +
        env "c" * ((-1) + (env "c" * x))⁻¹ * c1 + 2 * env "c" ^ 2 * x * (1 + (env "c" * x))⁻¹ *
        ((-1) + (env "c" * x))⁻¹ * c0
  have qq : (I.root (env "d" + (env "e" * x ^ 2)) 2) * (I.root (env "d" + (env "e" * x ^ 2)) 2)⁻¹
      = 1 :=
    mul_inv_cancel₀ q0
  have key2 : ((I.root (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2) ^ 2)⁻¹ * (I.root
      (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2) = (I.root (1 + (env "c" * x)) 2 *
      I.root ((-1) + (env "c" * x)) 2)⁻¹ := by
    have := (mul_ne_zero g4 g3)
    field_simp
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | linear_combination (env "b" * env "c") * (I.root (env "d" + (env "e" * x ^ 2)) 2) * (I.root
        (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2)⁻¹ * 2⁻¹ * key - (env "b" * env
        "c") * (I.root (env "d" + (env "e" * x ^ 2)) 2) * (2⁻¹ * env "c" * ((1 + (env "c" * x))⁻¹
        + ((-1) + (env "c" * x))⁻¹)) * key2
    | (linear_combination (-1) * (env "b" * env "c") * (I.root (1 + (env "c" * x)) 2 * I.root
        ((-1) + (env "c" * x)) 2)⁻¹ * y * qq)

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_by_parts (.realWith E) (InvCalc.realWith
      E) (CoshCalc.realWith E)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_by_parts (.complexWith E)
      (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

theorem listRule48_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" listRule48.conditions listRule48.body listRule48.result
        listRule48.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule48 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x")
        (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul
        (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var
        "c") (.var "x"))) (.int 2))) (.int (-1))))) (.var "I2")))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .mul
        (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
        (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var
        "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x")))
        (.int 2))) (.int (-1))))))
    (C' := derivative% {listRule48 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2
          .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int
          2)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var
          "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c")
          (.var "x"))) (.int 2))) (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (1) (.inl ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [listRule48, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, one_mul,
    mul_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hb hF hN hz ⊢
  obtain ⟨he, ⟨-, k, hk⟩, -⟩ := hb
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  have d0' : P.powDefined (env "d" + (env "e" * x ^ 2)) (env "p") := by tauto
  have w0 := L.pow.ne_zero _ _ d0'
  have j0 : I.rootDefined (env "d" + (env "e" * x ^ 2)) 2 :=
    L.root_of_half _ _ (k + 1) d0' (by push_cast; linear_combination hk)
  have q0 := ic.root_ne j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have w1 : (1 + (env "c" * x)) ≠ 0 := fun h => pow_ne_zero 2 g4 (u1.trans h)
  have u2 := ic.root_sq _ g5
  have w2 : ((-1) + (env "c" * x)) ≠ 0 := fun h => pow_ne_zero 2 g3 (u2.trans h)
  have c0 : (env "d" + (env "e" * x ^ 2)) * (env "d" + (env "e" * x ^ 2))⁻¹ = 1 := mul_inv_cancel₀
      w0
  have c2 : ((-1) + (env "c" * x)) * ((-1) + (env "c" * x))⁻¹ = 1 := mul_inv_cancel₀ w2
  have c1 : (1 + (env "c" * x)) * (1 + (env "c" * x))⁻¹ = 1 := mul_inv_cancel₀ w1
  have key : 2 * env "e" * x * (env "d" + (env "e" * x ^ 2))⁻¹ - env "c" * ((1 + (env "c" * x))⁻¹
      + ((-1) + (env "c" * x))⁻¹) = 0 := by
    linear_combination -2 * x * (env "d" + (env "e" * x ^ 2))⁻¹ * (1 + (env "c" * x))⁻¹ * ((-1) +
        (env "c" * x))⁻¹ * he - 2 * env "e" * x * (env "d" + (env "e" * x ^ 2))⁻¹ * (((-1) + (env
        "c" * x)) * ((-1) + (env "c" * x))⁻¹ * c1 + c2) + env "c" * (1 + (env "c" * x))⁻¹ * c2 +
        env "c" * ((-1) + (env "c" * x))⁻¹ * c1 + 2 * env "c" ^ 2 * x * (1 + (env "c" * x))⁻¹ *
        ((-1) + (env "c" * x))⁻¹ * c0
  have qq : (I.root (env "d" + (env "e" * x ^ 2)) 2) * (I.root (env "d" + (env "e" * x ^ 2)) 2)⁻¹
      = 1 :=
    mul_inv_cancel₀ q0
  have key2 : ((I.root (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2) ^ 2)⁻¹ * (I.root
      (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2) = (I.root (1 + (env "c" * x)) 2 *
      I.root ((-1) + (env "c" * x)) 2)⁻¹ := by
    have := (mul_ne_zero g4 g3)
    field_simp
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | linear_combination (((-1) * env "b") * env "c") * (I.root (env "d" + (env "e" * x ^ 2)) 2) *
        (I.root (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2)⁻¹ * 2⁻¹ * key - (((-1) *
        env "b") * env "c") * (I.root (env "d" + (env "e" * x ^ 2)) 2) * (2⁻¹ * env "c" * ((1 +
        (env "c" * x))⁻¹ + ((-1) + (env "c" * x))⁻¹)) * key2
    | (linear_combination (1) * (((-1) * env "b") * env "c") * (I.root (1 + (env "c" * x)) 2 *
        I.root ((-1) + (env "c" * x)) 2)⁻¹ * y * qq)

theorem listRule48_v2fractional_real : CRule.HoldsFX listRule48.heads listRule48 .real :=
  ⟨by simp [Supported, listRule48.heads], fun E _ => listRule48_by_parts (.realWith E)
      (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem listRule48_v2fractional_complex : CRule.HoldsFX listRule48.heads listRule48 .complex :=
  ⟨by simp [Supported, listRule48.heads], fun E _ => listRule48_by_parts (.complexWith E)
      (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

theorem rule12_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rule12 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var
        "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x")))
        (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c")
        (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var
        "x"))) (.int 2))) (.int (-1))))) (.var "I2"))))
    (C := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .root
        (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.int 2)) (.app2 .root (.app2
        .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2
        .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root
        (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1))))))
    (C' := derivative% {rule12 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2
          .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.int 2)) (.app2
          .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.int 2))) (.pow
          (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int
          2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))
          (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [rule12, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, mul_one, Smooth,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hb hF hN hz ⊢
  obtain ⟨he1, he2, ⟨-, k, hk⟩, -⟩ := hb
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  have d0' : P.powDefined (env "d1" + (env "e1" * x)) (env "p") := by tauto
  have w0 := L.pow.ne_zero _ _ d0'
  have j0 : I.rootDefined (env "d1" + (env "e1" * x)) 2 :=
    L.root_of_half _ _ (k + 1) d0' (by push_cast; linear_combination hk)
  have q0 := ic.root_ne j0 w0
  have u0 := ic.root_sq _ j0
  have d1' : P.powDefined (env "d2" + (env "e2" * x)) (env "p") := by tauto
  have w1 := L.pow.ne_zero _ _ d1'
  have j1 : I.rootDefined (env "d2" + (env "e2" * x)) 2 :=
    L.root_of_half _ _ (k + 1) d1' (by push_cast; linear_combination hk)
  have q1 := ic.root_ne j1 w1
  have u1 := ic.root_sq _ j1
  have u2 := ic.root_sq _ g6
  have w2 : (1 + (env "c" * x)) ≠ 0 := fun h => pow_ne_zero 2 g4 (u2.trans h)
  have u3 := ic.root_sq _ g5
  have w3 : ((-1) + (env "c" * x)) ≠ 0 := fun h => pow_ne_zero 2 g3 (u3.trans h)
  have c1 : (env "d2" + (env "e2" * x)) * (env "d2" + (env "e2" * x))⁻¹ = 1 := mul_inv_cancel₀ w1
  have c3 : ((-1) + (env "c" * x)) * ((-1) + (env "c" * x))⁻¹ = 1 := mul_inv_cancel₀ w3
  have c2 : (1 + (env "c" * x)) * (1 + (env "c" * x))⁻¹ = 1 := mul_inv_cancel₀ w2
  have c0 : (env "d1" + (env "e1" * x)) * (env "d1" + (env "e1" * x))⁻¹ = 1 := mul_inv_cancel₀ w0
  have key : env "e1" * (env "d1" + (env "e1" * x))⁻¹ + env "e2" * (env "d2" + (env "e2" * x))⁻¹ -
      env "c" * ((1 + (env "c" * x))⁻¹ + ((-1) + (env "c" * x))⁻¹) = 0 := by
    have k1 : env "e1" * (env "d1" + (env "e1" * x))⁻¹ = env "c" * (1 + (env "c" * x))⁻¹ := by
      linear_combination (env "d1" + (env "e1" * x))⁻¹ * he1 - env "c" * env "d1" * (env "d1" +
          (env "e1" * x))⁻¹ * c2 + env "c" * (1 + (env "c" * x))⁻¹ * c0 - env "c" * (1 + (env "c"
          * x))⁻¹ * (env "d1" + (env "e1" * x))⁻¹ * x * he1
    have k2 : env "e2" * (env "d2" + (env "e2" * x))⁻¹ = env "c" * ((-1) + (env "c" * x))⁻¹ := by
      linear_combination (env "d2" + (env "e2" * x))⁻¹ * he2 + env "c" * env "d2" * (env "d2" +
          (env "e2" * x))⁻¹ * c3 + env "c" * ((-1) + (env "c" * x))⁻¹ * c1 - env "c" * ((-1) +
          (env "c" * x))⁻¹ * (env "d2" + (env "e2" * x))⁻¹ * x * he2
    linear_combination k1 + k2
  have qq : (I.root (env "d1" + (env "e1" * x)) 2 * I.root (env "d2" + (env "e2" * x)) 2) *
      (I.root (env "d1" + (env "e1" * x)) 2 * I.root (env "d2" + (env "e2" * x)) 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero q0 q1)
  have q9 := mul_ne_zero q0 q1
  have key2 : ((I.root (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2) ^ 2)⁻¹ * (I.root
      (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2) = (I.root (1 + (env "c" * x)) 2 *
      I.root ((-1) + (env "c" * x)) 2)⁻¹ := by
    have := (mul_ne_zero g4 g3)
    field_simp
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | linear_combination (env "b" * env "c") * (I.root (env "d1" + (env "e1" * x)) 2 * I.root (env
        "d2" + (env "e2" * x)) 2) * (I.root (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x))
        2)⁻¹ * 2⁻¹ * key - (env "b" * env "c") * (I.root (env "d1" + (env "e1" * x)) 2 * I.root
        (env "d2" + (env "e2" * x)) 2) * (2⁻¹ * env "c" * ((1 + (env "c" * x))⁻¹ + ((-1) + (env
        "c" * x))⁻¹)) * key2
    | (linear_combination (-1) * (env "b" * env "c") * (I.root (1 + (env "c" * x)) 2 * I.root
        ((-1) + (env "c" * x)) 2)⁻¹ * y * qq)

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_by_parts (.realWith E) (InvCalc.realWith
      E) (CoshCalc.realWith E)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_by_parts (.complexWith E)
      (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

theorem listRule49_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) :
    AntiderivSharedHoldsF I P "x" listRule49.conditions listRule49.body listRule49.result
        listRule49.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule49 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var
        "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x")))
        (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c")
        (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var
        "x"))) (.int 2))) (.int (-1))))) (.var "I2")))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .mul
        (.app2 .mul (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x")))
        (.int 2)) (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.int
        2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var
        "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x")))
        (.int 2))) (.int (-1))))))
    (C' := derivative% {listRule49 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2
          .mul (.app2 .mul (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var
          "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var
          "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var
          "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c")
          (.var "x"))) (.int 2))) (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (1) (.inl ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [listRule49, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, one_mul,
    mul_one, Smooth, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hb hF hN hz ⊢
  obtain ⟨he1, he2, ⟨-, k, hk⟩, -⟩ := hb
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.mul_near ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FnDeriv.arccosh hc l0 z0 rfl
  have d0' : P.powDefined (env "d1" + (env "e1" * x)) (env "p") := by tauto
  have w0 := L.pow.ne_zero _ _ d0'
  have j0 : I.rootDefined (env "d1" + (env "e1" * x)) 2 :=
    L.root_of_half _ _ (k + 1) d0' (by push_cast; linear_combination hk)
  have q0 := ic.root_ne j0 w0
  have u0 := ic.root_sq _ j0
  have d1' : P.powDefined (env "d2" + (env "e2" * x)) (env "p") := by tauto
  have w1 := L.pow.ne_zero _ _ d1'
  have j1 : I.rootDefined (env "d2" + (env "e2" * x)) 2 :=
    L.root_of_half _ _ (k + 1) d1' (by push_cast; linear_combination hk)
  have q1 := ic.root_ne j1 w1
  have u1 := ic.root_sq _ j1
  have u2 := ic.root_sq _ g6
  have w2 : (1 + (env "c" * x)) ≠ 0 := fun h => pow_ne_zero 2 g4 (u2.trans h)
  have u3 := ic.root_sq _ g5
  have w3 : ((-1) + (env "c" * x)) ≠ 0 := fun h => pow_ne_zero 2 g3 (u3.trans h)
  have c1 : (env "d2" + (env "e2" * x)) * (env "d2" + (env "e2" * x))⁻¹ = 1 := mul_inv_cancel₀ w1
  have c3 : ((-1) + (env "c" * x)) * ((-1) + (env "c" * x))⁻¹ = 1 := mul_inv_cancel₀ w3
  have c2 : (1 + (env "c" * x)) * (1 + (env "c" * x))⁻¹ = 1 := mul_inv_cancel₀ w2
  have c0 : (env "d1" + (env "e1" * x)) * (env "d1" + (env "e1" * x))⁻¹ = 1 := mul_inv_cancel₀ w0
  have key : env "e1" * (env "d1" + (env "e1" * x))⁻¹ + env "e2" * (env "d2" + (env "e2" * x))⁻¹ -
      env "c" * ((1 + (env "c" * x))⁻¹ + ((-1) + (env "c" * x))⁻¹) = 0 := by
    have k1 : env "e1" * (env "d1" + (env "e1" * x))⁻¹ = env "c" * (1 + (env "c" * x))⁻¹ := by
      linear_combination (env "d1" + (env "e1" * x))⁻¹ * he1 - env "c" * env "d1" * (env "d1" +
          (env "e1" * x))⁻¹ * c2 + env "c" * (1 + (env "c" * x))⁻¹ * c0 - env "c" * (1 + (env "c"
          * x))⁻¹ * (env "d1" + (env "e1" * x))⁻¹ * x * he1
    have k2 : env "e2" * (env "d2" + (env "e2" * x))⁻¹ = env "c" * ((-1) + (env "c" * x))⁻¹ := by
      linear_combination (env "d2" + (env "e2" * x))⁻¹ * he2 + env "c" * env "d2" * (env "d2" +
          (env "e2" * x))⁻¹ * c3 + env "c" * ((-1) + (env "c" * x))⁻¹ * c1 - env "c" * ((-1) +
          (env "c" * x))⁻¹ * (env "d2" + (env "e2" * x))⁻¹ * x * he2
    linear_combination k1 + k2
  have qq : (I.root (env "d1" + (env "e1" * x)) 2 * I.root (env "d2" + (env "e2" * x)) 2) *
      (I.root (env "d1" + (env "e1" * x)) 2 * I.root (env "d2" + (env "e2" * x)) 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero q0 q1)
  have q9 := mul_ne_zero q0 q1
  have key2 : ((I.root (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2) ^ 2)⁻¹ * (I.root
      (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2) = (I.root (1 + (env "c" * x)) 2 *
      I.root ((-1) + (env "c" * x)) 2)⁻¹ := by
    have := (mul_ne_zero g4 g3)
    field_simp
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | linear_combination (((-1) * env "b") * env "c") * (I.root (env "d1" + (env "e1" * x)) 2 *
        I.root (env "d2" + (env "e2" * x)) 2) * (I.root (1 + (env "c" * x)) 2 * I.root ((-1) +
        (env "c" * x)) 2)⁻¹ * 2⁻¹ * key - (((-1) * env "b") * env "c") * (I.root (env "d1" + (env
        "e1" * x)) 2 * I.root (env "d2" + (env "e2" * x)) 2) * (2⁻¹ * env "c" * ((1 + (env "c" *
        x))⁻¹ + ((-1) + (env "c" * x))⁻¹)) * key2
    | (linear_combination (1) * (((-1) * env "b") * env "c") * (I.root (1 + (env "c" * x)) 2 *
        I.root ((-1) + (env "c" * x)) 2)⁻¹ * y * qq)

theorem listRule49_v2fractional_real : CRule.HoldsFX listRule49.heads listRule49 .real :=
  ⟨by simp [Supported, listRule49.heads], fun E _ => listRule49_by_parts (.realWith E)
      (InvCalc.realWith E) (CoshCalc.realWith E)⟩

theorem listRule49_v2fractional_complex : CRule.HoldsFX listRule49.heads listRule49 .complex :=
  ⟨by simp [Supported, listRule49.heads], fun E _ => listRule49_by_parts (.complexWith E)
      (InvCalc.complexWith E) (CoshCalc.complexWith E)⟩

end

end OSR.Rubi.S7_2_4
