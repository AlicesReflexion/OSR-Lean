module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_4_1.Stated2
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_1

end OSR.Rubi.S1_4_1

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_4_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule23_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hI : I.ext.Gives Heads.identity.sym Heads.identityMeaning) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule23, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "q" = q at *
  obtain ⟨⟨s1, h1⟩, ⟨s2, h0⟩, ⟨-, h2⟩, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨hu, -, hp⟩, hQx, hq⟩ := hF
  have h3 := L.pow.ne_zero _ _ hq
  have h4 := L.pow.ne_zero _ _ hp
  have r := poly_quotient_mul hP hQ hR hI
    (g := ⟨fun v => I.ext.fn "Qx" [v], fun v => I.ext.fnDefined "Qx" [v]⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ((hP _ _).1 h0) ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at r
  have h5 := left_ne_zero_of_mul (r.2 ▸ h4)
  have p1 := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) 1 k hq rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨hu, ⟨⟨s1, s2⟩, r.1⟩, p2.1⟩, hQx, p3.1⟩, ?_⟩
  rw [p1.2, p2.2, p3.2, zpow_one, ← r.2, mul_zpow]
  ring

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule23_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule23.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule23.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule23.heads]) _ rfl) (hE Heads.identity (by simp [rule23.heads]) _ rfl)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule23_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule23.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule23.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule23.heads]) _ rfl) (hE Heads.identity (by simp [rule23.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_4_1
