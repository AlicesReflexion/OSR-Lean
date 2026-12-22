module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C6.S6_7_9.Stated4
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_9

end OSR.Rubi.S6_7_9

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S6_7_9

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule21_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  exact ⟨⟨H7, H8, H9⟩, H10, H11⟩

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ => rule21_linear (Laws.realWith E)⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads], fun E _ => rule21_linear (Laws.complexWith E)⟩

theorem rule22_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule22, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  exact ⟨⟨H7, H8, H9⟩, H10, H11⟩

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ => rule22_linear (Laws.realWith E)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads], fun E _ => rule22_linear (Laws.complexWith E)⟩

theorem rule35_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  exact ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads], fun E _ => rule35_linear (Laws.realWith E)⟩

theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨by simp [Supported, rule35.heads], fun E _ => rule35_linear (Laws.complexWith E)⟩

theorem rule36_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule36, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  exact ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩

theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨by simp [Supported, rule36.heads], fun E _ => rule36_linear (Laws.realWith E)⟩

theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨by simp [Supported, rule36.heads], fun E _ => rule36_linear (Laws.complexWith E)⟩

theorem rule53_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule53.conditions rule53.body rule53.result rule53.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule53, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "u2" = u2, env "u3" = u3, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rule53_v2fractional_real : CRule.HoldsFX rule53.heads rule53 .real :=
  ⟨by simp [Supported, rule53.heads], fun E _ => rule53_linear (Laws.realWith E)⟩

theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex :=
  ⟨by simp [Supported, rule53.heads], fun E _ => rule53_linear (Laws.complexWith E)⟩

theorem rule54_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body rule54.result rule54.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule54, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "u2" = u2, env "u3" = u3, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real :=
  ⟨by simp [Supported, rule54.heads], fun E _ => rule54_linear (Laws.realWith E)⟩

theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  ⟨by simp [Supported, rule54.heads], fun E _ => rule54_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S6_7_9
