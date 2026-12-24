module

public import OSR.HeadSemantics
public import OSR.Rubi.C1.S1_4_1.Stated5
public import OSR.Toolkit.LinearCombinationHalves
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LinearCombinationPowerFactor

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi.S1_4_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule31_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule31, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hk : ∃ k : ℤ, env "p" = k := by tauto
  have hr : P.powDefined x (env "r") := by tauto
  have hs : P.powDefined x (env "s") := by tauto
  obtain ⟨ds, es⟩ := L.pow_split hr hs
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s")) (env "p") := by tauto
  obtain ⟨f1, f2, f3⟩ := L.pow_factor (w := env "a" + env "b" * P.pow x (env "s" + -1 * env "r")) hk hr hv
    (by rw [es]; ring)
  refine ⟨by tauto, ?_⟩
  linear_combination (I.ext.fn "Fx" [x]) * f3

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads], fun E _ =>
    rule31_linear (Laws.realWith E)⟩

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads], fun E _ =>
    rule31_linear (Laws.complexWith E)⟩

theorem rule32_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule32, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hk : ∃ k : ℤ, env "p" = k := by tauto
  have hr : P.powDefined x (env "r") := by tauto
  have hs : P.powDefined x (env "s") := by tauto
  obtain ⟨ds, es⟩ := L.pow_split hr hs
  have ht : P.powDefined x (env "t") := by tauto
  obtain ⟨dt, et⟩ := L.pow_split hr ht
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t")) (env "p") := by tauto
  obtain ⟨f1, f2, f3⟩ := L.pow_factor (w := env "a" + env "b" * P.pow x (env "s" + -1 * env "r") + env "c" * P.pow x (env "t" + -1 * env "r")) hk hr hv
    (by rw [es, et]; ring)
  refine ⟨by tauto, ?_⟩
  linear_combination (I.ext.fn "Fx" [x]) * f3

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    rule32_linear (Laws.realWith E)⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    rule32_linear (Laws.complexWith E)⟩

theorem rule33_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule33, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hk : ∃ k : ℤ, env "p" = k := by tauto
  have hr : P.powDefined x (env "r") := by tauto
  have hs : P.powDefined x (env "s") := by tauto
  obtain ⟨ds, es⟩ := L.pow_split hr hs
  have ht : P.powDefined x (env "t") := by tauto
  obtain ⟨dt, et⟩ := L.pow_split hr ht
  have hq : P.powDefined x (env "q") := by tauto
  obtain ⟨dq, eq⟩ := L.pow_split hr hq
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t") + env "d" * P.pow x (env "q")) (env "p") := by tauto
  obtain ⟨f1, f2, f3⟩ := L.pow_factor (w := env "a" + env "b" * P.pow x (env "s" + -1 * env "r") + env "c" * P.pow x (env "t" + -1 * env "r") + env "d" * P.pow x (env "q" + -1 * env "r")) hk hr hv
    (by rw [es, et, eq]; ring)
  refine ⟨by tauto, ?_⟩
  linear_combination (I.ext.fn "Fx" [x]) * f3

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun E _ =>
    rule33_linear (Laws.realWith E)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads], fun E _ =>
    rule33_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_4_1
