module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationSums
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_2_6.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_6

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_2_2_6

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, hd, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨-, hm⟩, h4⟩ := hF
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
        * P.pow 2 (-1) + 1) (b₁ := (I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pq" [v]] [] + 1) * P.pow 2 (-1))
    (N * 2⁻¹ + 1) ((N + 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  have p1 := L.shift (e := m + 1) 1 1 hm rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, hm⟩, h4⟩, ⟨⟨⟨hE, h2⟩, r1⟩, p1.1⟩, h4⟩, hd, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (d * x) m * P.pow (a + b * x ^ 2 + c * x ^ 4) p +
      1 * d⁻¹ * (T * P.pow (d * x) (m + 1) * P.pow (a + b * x ^ 2 + c * x ^ 4) p) = Y * P.pow (d
          * x) m * P.pow (a + b * x ^ 2 + c * x ^ 4) p := by
    intro S T Y h
    rw [h, p1.2, zpow_one, zpow_one]
    generalize P.pow (d * x) m = X
    field_simp
  exact key _ _ _ r2

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule1_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule1.heads]) _ rfl) (hE Heads.coefficient (by simp [rule1.heads]) _ rfl) (hE Heads.exponent (by simp [rule1.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule1.heads]) _ rfl)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule1_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule1.heads]) _ rfl) (hE Heads.coefficient (by simp [rule1.heads]) _ rfl) (hE Heads.exponent (by simp [rule1.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule1.heads]) _ rfl)⟩

theorem listRule3_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" listRule3.conditions listRule3.body listRule3.result listRule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨-, -, hd, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h1
  have hx := right_ne_zero_of_mul h4
  have p1 := L.shift (e := m + 2) 1 2 h1 rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨p1.1, h2, pow_ne_zero 2 hx⟩, h3⟩, pow_ne_zero 2 hd, ?_⟩
  rw [p1.2, zpow_one]
  generalize P.pow (d * x) m = X
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = Y
  norm_cast
  field_simp

theorem listRule3_v2fractional_real : CRule.HoldsFX listRule3.heads listRule3 .real :=
  ⟨by simp [Supported, listRule3.heads, Heads.polyQ, Heads.coefficient],
      fun E _ => listRule3_linear (NearLaws.realWith E)⟩

theorem listRule3_v2fractional_complex : CRule.HoldsFX listRule3.heads listRule3 .complex :=
  ⟨by simp [Supported, listRule3.heads, Heads.polyQ, Heads.coefficient],
      fun E _ => listRule3_linear (NearLaws.complexWith E)⟩

theorem listRule9_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" listRule9.conditions listRule9.body listRule9.result listRule9.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule9, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, hd, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨hm, -⟩, h4⟩ := hF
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
        * P.pow 2 (-1) + 1) (b₁ := (I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pq" [v]] [] + -1 * 1) * P.pow 2 (-1) + 1)
    (N * 2⁻¹ + 1) ((N + -1 * 1) * 2⁻¹ + 1) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  have p1 := L.shift (e := m + 1) 1 1 hm rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨⟨hm, ⟨⟨hE, h2⟩, r0⟩⟩, h4⟩, ⟨p1.1, ⟨⟨hE, h2⟩, r1⟩⟩, h4⟩, hd, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → P.pow (d * x) m * S * P.pow (a + b * x ^ 2 + c * x ^ 4) p +
      1 * d⁻¹ * (P.pow (d * x) (m + 1) * T * P.pow (a + b * x ^ 2 + c * x ^ 4) p) = P.pow (d
          * x) m * Y * P.pow (a + b * x ^ 2 + c * x ^ 4) p := by
    intro S T Y h
    rw [h, p1.2, zpow_one, zpow_one]
    generalize P.pow (d * x) m = X
    field_simp
  exact key _ _ _ r2

theorem listRule9_v2fractional_real : CRule.HoldsFX listRule9.heads listRule9 .real :=
  ⟨by simp [Supported, listRule9.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => listRule9_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [listRule9.heads]) _ rfl) (hE Heads.coefficient (by simp [listRule9.heads]) _ rfl) (hE Heads.exponent (by simp [listRule9.heads]) _ rfl) (hE Heads.finiteSum (by simp [listRule9.heads]) _ rfl)⟩

theorem listRule9_v2fractional_complex : CRule.HoldsFX listRule9.heads listRule9 .complex :=
  ⟨by simp [Supported, listRule9.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => listRule9_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [listRule9.heads]) _ rfl) (hE Heads.coefficient (by simp [listRule9.heads]) _ rfl) (hE Heads.exponent (by simp [listRule9.heads]) _ rfl) (hE Heads.finiteSum (by simp [listRule9.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_2_2_6
