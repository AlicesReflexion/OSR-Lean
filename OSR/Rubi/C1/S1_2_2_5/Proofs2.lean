module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationSums
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_2_5.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_2_2_5

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨-, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := expon_eq hX ⟨fun v => I.ext.fn "Pn" [v], fun v => I.ext.fnDefined "Pn" [v]⟩
  dsimp only at hN
  have hi := (L.int_pow (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.toPoly fun v => I.ext.fn "Pn" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pn" [v]] []
        * P.pow 2 (-1)) (b₁ := (I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pn" [v]] [] + -1 * 1) * P.pow 2 (-1))
    (N * 2⁻¹) ((N + -1 * 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  refine ⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, h4⟩, ⟨⟨hE, h2⟩, r1⟩, h4⟩, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (a + b * x ^ 2 + c * x ^ 4) p + x * T * P.pow (a + b * x ^ 2 + c
      * x ^ 4) p = Y * P.pow (a + b * x ^ 2 + c * x ^ 4) p := by
    intro S T Y h
    rw [h]
    ring
  exact key _ _ _ r2

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule3_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule3.heads]) _ rfl) (hE Heads.coefficient (by simp [rule3.heads]) _ rfl) (hE Heads.exponent (by simp [rule3.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule3.heads]) _ rfl)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule3_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule3.heads]) _ rfl) (hE Heads.coefficient (by simp [rule3.heads]) _ rfl) (hE Heads.exponent (by simp [rule3.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule3.heads]) _ rfl)⟩

theorem listRule10_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" listRule10.conditions listRule10.body listRule10.result listRule10.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule10, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨-, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := expon_eq hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  dsimp only at hN
  have hi := (L.int_pow (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.toPoly fun v => I.ext.fn "Pq" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pq" [v]] []
        * P.pow 2 (-1)) (b₁ := (I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pq" [v]] [] + -1 * 1) * P.pow 2 (-1))
    (N * 2⁻¹) ((N + -1 * 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  refine ⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, h4⟩, ⟨⟨hE, h2⟩, r1⟩, h4⟩, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (a + b * x ^ 2 + c * x ^ 4) p + x * T * P.pow (a + b * x ^ 2 + c
      * x ^ 4) p = Y * P.pow (a + b * x ^ 2 + c * x ^ 4) p := by
    intro S T Y h
    rw [h]
    ring
  exact key _ _ _ r2

theorem listRule10_v2fractional_real : CRule.HoldsFX listRule10.heads listRule10 .real :=
  ⟨by simp [Supported, listRule10.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => listRule10_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [listRule10.heads]) _ rfl) (hE Heads.coefficient (by simp [listRule10.heads]) _ rfl) (hE Heads.exponent (by simp [listRule10.heads]) _ rfl) (hE Heads.finiteSum (by simp [listRule10.heads]) _ rfl)⟩

theorem listRule10_v2fractional_complex : CRule.HoldsFX listRule10.heads listRule10 .complex :=
  ⟨by simp [Supported, listRule10.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => listRule10_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [listRule10.heads]) _ rfl) (hE Heads.coefficient (by simp [listRule10.heads]) _ rfl) (hE Heads.exponent (by simp [listRule10.heads]) _ rfl) (hE Heads.finiteSum (by simp [listRule10.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_2_2_5
