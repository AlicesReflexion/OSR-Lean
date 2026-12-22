module

public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C7.S7_2_6.Stated2
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2_6

end OSR.Rubi.S7_2_6

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_2_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule25_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule25, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "n" = n at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨h3, h4, h5, h6⟩ := L.exp_arccosh k h2
  have hp := L.int_pow (e := (k : 𝕜)) k h5 rfl rfl
  exact ⟨⟨⟨h1, ⟨h1, h3⟩, h1, h4⟩, hp.1⟩, hp.2.trans h6.symm⟩

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads, Heads.polyQ], fun E _ => rule25_linear (FunLaws.realWith E)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads, Heads.polyQ], fun E _ => rule25_linear (FunLaws.complexWith E)⟩

theorem rule26_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "n" = n at *
  obtain ⟨-, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h0, h1, h2⟩ := hF
  obtain ⟨h3, h4, h5, h6⟩ := L.exp_arccosh k h2
  have hp := L.int_pow (e := (k : 𝕜)) k h5 rfl rfl
  exact ⟨⟨h0, ⟨h1, ⟨h1, h3⟩, h1, h4⟩, hp.1⟩, by rw [hp.2, h6]⟩

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads, Heads.polyQ], fun E _ => rule26_linear (FunLaws.realWith E)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads, Heads.polyQ], fun E _ => rule26_linear (FunLaws.complexWith E)⟩

end

end OSR.Rubi.S7_2_6
