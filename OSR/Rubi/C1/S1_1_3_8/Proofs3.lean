module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_8.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_1_3_8

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_8

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule30_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule30, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨-, hq1, Ho1, Ho2, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H8)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2]
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(a2 * b1) / b2) ∧ I.lt 0 a2) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · exact hHo1
    · exact hHo2
  have hj1 := L.conj (-(a2 * b1) / b2 + b1 * P.pow x n) (a2 + b2 * P.pow x n) (-(a2
      * b1) / b2) a2 p hc_1 (by field_simp; ring)
  have hs_1 : -(a2 * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2 = (-(a2 * b1) / b2 + b1 * P.pow x n)
      * (a2 + b2 * P.pow x n) := by field_simp; ring
  have hp2 : P.powDefined (-(a2 * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2) p ∧ P.pow (-(a2
      * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2) p = P.pow (-(a2 * b1) / b2 + b1 * P.pow x n) p
      * P.pow (a2 + b2 * P.pow x n) p := by
    rw [hs_1]
    exact ⟨hj1.1.2 ⟨H12, H14⟩, hj1.2 (hj1.1.2 ⟨H12, H14⟩)⟩
  simp only [hp2.2]
  refine ⟨⟨⟨H9, H10⟩, hp1.1, hp2.1⟩, ?_⟩
  ring

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads, Heads.polyQ], fun E _ => rule30_linear (NearLaws.realWith E)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads, Heads.polyQ],
      fun E _ => rule30_linear (NearLaws.complexWith E)⟩

theorem listRule8_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning) :
    AntiderivRecHoldsF I P "x" listRule8.conditions listRule8.body listRule8.result listRule8.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, hc0, -⟩ := hc
  obtain ⟨⟨hD, -⟩, h4⟩ := hF
  have r := quotient_mul_of_coeff hP hQ hC (g := ⟨fun v => v, fun _ => True⟩) h1 h2
    (fun _ => ⟨trivial, rfl⟩) x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := m + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨p1.1, ⟨⟨s1, x, trivial⟩, r.1⟩⟩, h4⟩, hc0, ?_⟩
  field_simp
  linear_combination P.pow (d * x) m * P.pow (a + b * P.pow x n) p * r.2

theorem listRule8_v2fractional_real : CRule.HoldsFX listRule8.heads listRule8 .real :=
  ⟨by simp [Supported, listRule8.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.coefficient],
      fun E hE => listRule8_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [listRule8.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [listRule8.heads]) _ rfl) (hE Heads.coefficient (by simp [listRule8.heads]) _ rfl)⟩

theorem listRule8_v2fractional_complex : CRule.HoldsFX listRule8.heads listRule8 .complex :=
  ⟨by simp [Supported, listRule8.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.coefficient],
      fun E hE => listRule8_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [listRule8.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [listRule8.heads]) _ rfl) (hE Heads.coefficient (by simp [listRule8.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_3_8
