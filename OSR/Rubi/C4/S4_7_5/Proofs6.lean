module

public import OSR.HeadSemantics
public import OSR.Rubi.C4.S4_7_5.Stated4
public import OSR.Toolkit.LinearCombinationHalves
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LinearCombinationPowerFactor

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.5: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi.S4_7_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule74_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule74.conditions rule74.body rule74.result rule74.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule74, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hk : ∃ k : ℤ, env "n" = k := by tauto
  have hp : P.powDefined (I.ext.fn "F" [env "c" + env "d" * x]) (env "p") := by tauto
  have hq : P.powDefined (I.ext.fn "F" [env "c" + env "d" * x]) (env "q") := by tauto
  obtain ⟨dq, eq⟩ := L.pow_split hp hq
  have hv : P.powDefined (env "a" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "p") + env "b" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "q")) (env "n") := by tauto
  obtain ⟨f1, f2, f3⟩ := L.pow_factor (w := env "a" + env "b" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "q" + -1 * env "p")) hk hp hv
    (by rw [eq]; ring)
  refine ⟨by tauto, ?_⟩
  linear_combination (I.ext.fn "u" [x]) * f3

theorem rule74_v2fractional_real : CRule.HoldsFX rule74.heads rule74 .real :=
  ⟨by simp [Supported, rule74.heads], fun E _ =>
    rule74_linear (Laws.realWith E)⟩

theorem rule74_v2fractional_complex : CRule.HoldsFX rule74.heads rule74 .complex :=
  ⟨by simp [Supported, rule74.heads], fun E _ =>
    rule74_linear (Laws.complexWith E)⟩

theorem rule75_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule75.conditions rule75.body rule75.result rule75.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule75, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hk : ∃ k : ℤ, env "n" = k := by tauto
  have hp : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") := by tauto
  have hq : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") := by tauto
  obtain ⟨dq, eq⟩ := L.pow_split hp hq
  have hr : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "r") := by tauto
  obtain ⟨dr, er⟩ := L.pow_split hp hr
  have hv : P.powDefined (env "a" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "r")) (env "n") := by tauto
  obtain ⟨f1, f2, f3⟩ := L.pow_factor (w := env "a" + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q" + -1 * env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "r" + -1 * env "p")) hk hp hv
    (by rw [eq, er]; ring)
  refine ⟨by tauto, ?_⟩
  linear_combination (I.ext.fn "u" [x]) * f3

theorem rule75_v2fractional_real : CRule.HoldsFX rule75.heads rule75 .real :=
  ⟨by simp [Supported, rule75.heads], fun E _ =>
    rule75_linear (Laws.realWith E)⟩

theorem rule75_v2fractional_complex : CRule.HoldsFX rule75.heads rule75 .complex :=
  ⟨by simp [Supported, rule75.heads], fun E _ =>
    rule75_linear (Laws.complexWith E)⟩

theorem rule76_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule76.conditions rule76.body rule76.result rule76.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule76, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hp : ∃ k : ℤ, env "n" = k := by tauto
  have h1 : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") := by tauto
  have h2 : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") := by tauto
  obtain ⟨d2, e2⟩ := L.pow_split h1 h2
  obtain ⟨d3, e3⟩ := L.pow_opposite h1
  have hv : P.powDefined (env "a" + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q")) (env "n") := by tauto
  obtain ⟨f1, f2, f3⟩ := L.pow_factor (w := env "b" + env "a" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (-1 * env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q" + -1 * env "p")) hp h1 hv
    (by rw [e2]; linear_combination -env "a" * e3)
  refine ⟨by tauto, ?_⟩
  linear_combination (I.ext.fn "u" [x]) * f3

theorem rule76_v2fractional_real : CRule.HoldsFX rule76.heads rule76 .real :=
  ⟨by simp [Supported, rule76.heads], fun E _ =>
    rule76_linear (Laws.realWith E)⟩

theorem rule76_v2fractional_complex : CRule.HoldsFX rule76.heads rule76 .complex :=
  ⟨by simp [Supported, rule76.heads], fun E _ =>
    rule76_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S4_7_5
