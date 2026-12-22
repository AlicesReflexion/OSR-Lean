module

public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C7.S7_1_6.Stated2
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_1_6

end OSR.Rubi.S7_1_6

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_1_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule20_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "n" = n at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨h3, h4, h5⟩ := L.exp_arcsinh k h2
  have hp := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  exact ⟨⟨⟨h1, h1, h3⟩, hp.1⟩, hp.2.trans h5.symm⟩

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ], fun E _ => rule20_linear (FunLaws.realWith E)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ], fun E _ => rule20_linear (FunLaws.complexWith E)⟩

theorem rule21_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "n" = n at *
  obtain ⟨-, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h0, h1, h2⟩ := hF
  obtain ⟨h3, h4, h5⟩ := L.exp_arcsinh k h2
  have hp := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  exact ⟨⟨h0, ⟨h1, h1, h3⟩, hp.1⟩, by rw [hp.2, h5]⟩

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads, Heads.polyQ], fun E _ => rule21_linear (FunLaws.realWith E)⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads, Heads.polyQ], fun E _ => rule21_linear (FunLaws.complexWith E)⟩

end

end OSR.Rubi.S7_1_6
