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

theorem rule8_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rule8 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x")
        (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c")
        (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "I2"))))
    (C := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .root (.app2 .add
        (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2
        .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int
        2)))) (.int 2)) (.int (-1))))))
    (C' := derivative% {rule8 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .root (.app2
          .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow
          (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var
          "x") (.int 2)))) (.int 2)) (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [rule8, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, mul_one,
    IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_true] at hb hF hN hz ⊢
  obtain ⟨he, ⟨-, k, hk⟩, -⟩ := hb
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.arcsinh_near (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FnDeriv.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  have d0' : P.powDefined (env "d" + (env "e" * x ^ 2)) (env "p") := by tauto
  have w0 := L.pow.ne_zero _ _ d0'
  have j0 : I.rootDefined (env "d" + (env "e" * x ^ 2)) 2 :=
    L.root_of_half _ _ (k + 1) d0' (by push_cast; linear_combination hk)
  have q0 := ic.root_ne j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g1
  have w1 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => pow_ne_zero 2 g2 (u1.trans h)
  have c0 : (env "d" + (env "e" * x ^ 2)) * (env "d" + (env "e" * x ^ 2))⁻¹ = 1 := mul_inv_cancel₀
      w0
  have c1 : (1 + (env "c" ^ 2 * x ^ 2)) * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ = 1 := mul_inv_cancel₀ w1
  have key : env "e" * (env "d" + (env "e" * x ^ 2))⁻¹ + -(env "c" ^ 2) * (1 + (env "c" ^ 2 * x ^
      2))⁻¹ = 0 := by
    linear_combination (env "d" + (env "e" * x ^ 2))⁻¹ * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ * he - env
        "e" * (env "d" + (env "e" * x ^ 2))⁻¹ * c1 + env "c" ^ 2 * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ *
        c0
  have qq : (I.root (env "d" + (env "e" * x ^ 2)) 2) * (I.root (env "d" + (env "e" * x ^ 2)) 2)⁻¹
      = 1 :=
    mul_inv_cancel₀ q0
  have key2 : ((I.root (1 + (env "c" ^ 2 * x ^ 2)) 2) ^ 2)⁻¹ * (I.root (1 + (env "c" ^ 2 * x ^ 2))
      2) = (I.root (1 + (env "c" ^ 2 * x ^ 2)) 2)⁻¹ := by
    have := g2
    field_simp
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | linear_combination (env "b" * env "c") * (I.root (env "d" + (env "e" * x ^ 2)) 2) * (I.root
        (1 + (env "c" ^ 2 * x ^ 2)) 2)⁻¹ * x * key - (env "b" * env "c") * (I.root (env "d" + (env
        "e" * x ^ 2)) 2) * (2⁻¹ * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ * (1 * env "c" ^ 2 * (2 * x))) *
        key2
    | (simp only [e0]; linear_combination (-1) * (env "b" * env "c") * (I.root (1 + (env "c" ^ 2 *
        x ^ 2)) 2)⁻¹ * y * qq)

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_by_parts (.realWith E) (InvCalc.realWith E)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

theorem listRule29_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivSharedHoldsF I P "x" listRule29.conditions listRule29.body listRule29.result
        listRule29.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule29 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x")
        (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c")
        (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "I2")))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .mul
        (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
        (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2))
        (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))
    (C' := derivative% {listRule29 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2
          .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int
          2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c")
          (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (1) (.inl ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [listRule29, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, one_mul,
    mul_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hb hF hN hz ⊢
  obtain ⟨he, ⟨-, k, hk⟩, -⟩ := hb
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.arcsinh_near (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FnDeriv.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  have d0' : P.powDefined (env "d" + (env "e" * x ^ 2)) (env "p") := by tauto
  have w0 := L.pow.ne_zero _ _ d0'
  have j0 : I.rootDefined (env "d" + (env "e" * x ^ 2)) 2 :=
    L.root_of_half _ _ (k + 1) d0' (by push_cast; linear_combination hk)
  have q0 := ic.root_ne j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g1
  have w1 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => pow_ne_zero 2 g2 (u1.trans h)
  have c0 : (env "d" + (env "e" * x ^ 2)) * (env "d" + (env "e" * x ^ 2))⁻¹ = 1 := mul_inv_cancel₀
      w0
  have c1 : (1 + (env "c" ^ 2 * x ^ 2)) * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ = 1 := mul_inv_cancel₀ w1
  have key : env "e" * (env "d" + (env "e" * x ^ 2))⁻¹ + -(env "c" ^ 2) * (1 + (env "c" ^ 2 * x ^
      2))⁻¹ = 0 := by
    linear_combination (env "d" + (env "e" * x ^ 2))⁻¹ * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ * he - env
        "e" * (env "d" + (env "e" * x ^ 2))⁻¹ * c1 + env "c" ^ 2 * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ *
        c0
  have qq : (I.root (env "d" + (env "e" * x ^ 2)) 2) * (I.root (env "d" + (env "e" * x ^ 2)) 2)⁻¹
      = 1 :=
    mul_inv_cancel₀ q0
  have key2 : ((I.root (1 + (env "c" ^ 2 * x ^ 2)) 2) ^ 2)⁻¹ * (I.root (1 + (env "c" ^ 2 * x ^ 2))
      2) = (I.root (1 + (env "c" ^ 2 * x ^ 2)) 2)⁻¹ := by
    have := g2
    field_simp
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | linear_combination (((-1) * env "b") * env "c") * (I.root (env "d" + (env "e" * x ^ 2)) 2) *
        (I.root (1 + (env "c" ^ 2 * x ^ 2)) 2)⁻¹ * x * key - (((-1) * env "b") * env "c") *
        (I.root (env "d" + (env "e" * x ^ 2)) 2) * (2⁻¹ * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ * (1 * env
        "c" ^ 2 * (2 * x))) * key2
    | (simp only [e0]; linear_combination (1) * (((-1) * env "b") * env "c") * (I.root (1 + (env
        "c" ^ 2 * x ^ 2)) 2)⁻¹ * y * qq)

theorem listRule29_v2fractional_real : CRule.HoldsFX listRule29.heads listRule29 .real :=
  ⟨by simp [Supported, listRule29.heads], fun E _ => listRule29_by_parts (.realWith E)
      (InvCalc.realWith E)⟩

theorem listRule29_v2fractional_complex : CRule.HoldsFX listRule29.heads listRule29 .complex :=
  ⟨by simp [Supported, listRule29.heads], fun E _ => listRule29_by_parts (.complexWith E)
      (InvCalc.complexWith E)⟩

end

end OSR.Rubi.S7_1_4
