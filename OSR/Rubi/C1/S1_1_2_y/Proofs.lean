module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_y.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.y: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_y

end OSR.Rubi.S1_1_2_y

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_y

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule2_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning) :
    AntiderivRecHoldsF I P "x" listRule2.conditions listRule2.body listRule2.result listRule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, hc0, -⟩ := hc
  obtain ⟨⟨hD, -⟩, h4⟩ := hF
  have r := quotient_mul_of_coeff hP hQ hC (g := ⟨fun v => v, fun _ => True⟩) h1 h2
    (fun _ => ⟨trivial, rfl⟩) x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := m + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨p1.1, ⟨⟨s1, x, trivial⟩, r.1⟩⟩, h4⟩, hc0, ?_⟩
  generalize P.pow (a + b * x ^ 2) p = T at *
  field_simp
  linear_combination P.pow (c * x) m * T * r.2

theorem listRule2_v2fractional_real : CRule.HoldsFX listRule2.heads listRule2 .real :=
  ⟨by simp [Supported, listRule2.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.coefficient],
      fun E hE => listRule2_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [listRule2.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [listRule2.heads]) _ rfl) (hE Heads.coefficient (by simp [listRule2.heads]) _ rfl)⟩

theorem listRule2_v2fractional_complex : CRule.HoldsFX listRule2.heads listRule2 .complex :=
  ⟨by simp [Supported, listRule2.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.coefficient],
      fun E hE => listRule2_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [listRule2.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [listRule2.heads]) _ rfl) (hE Heads.coefficient (by simp [listRule2.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_2_y
