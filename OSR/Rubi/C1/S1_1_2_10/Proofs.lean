module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_10.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_10

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_1_2_10

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_10

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨-, h4⟩ := hF
  have r := quotient_mul_of_coeff hP hQ hC (g := ⟨fun v => v, fun _ => True⟩) h1 h2
    (fun _ => ⟨trivial, rfl⟩) x
  dsimp only [Heads.polynomialQuotient] at r
  refine ⟨⟨⟨⟨s1, x, trivial⟩, r.1⟩, h4⟩, ?_⟩
  linear_combination P.pow (a + b * x ^ 2) p * r.2

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.coefficient],
      fun E hE => rule2_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule2.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule2.heads]) _ rfl) (hE Heads.coefficient (by simp [rule2.heads]) _ rfl)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.coefficient],
      fun E hE => rule2_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule2.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule2.heads]) _ rfl) (hE Heads.coefficient (by simp [rule2.heads]) _ rfl)⟩

theorem rule3_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hI : I.ext.Gives Heads.identity.sym Heads.identityMeaning) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_ofNat,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨-, hD⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have r := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => a + b * v ^ 2, fun v => ∃ n : ℤ,
      some 2 = some n ∧ (n < 0 → ¬v = 0)⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C a + .C b * .X ^ 2, fun v => ⟨pow_dom 2 v, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := p + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨s1, x, pow_dom 2 x⟩, r.1⟩, p1.1⟩, ?_⟩
  linear_combination P.pow (a + b * x ^ 2) p * r.2

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule3_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule3.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule3.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule3.heads]) _ rfl) (hE Heads.identity (by simp [rule3.heads]) _ rfl)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule3_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule3.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule3.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule3.heads]) _ rfl) (hE Heads.identity (by simp [rule3.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_2_10
