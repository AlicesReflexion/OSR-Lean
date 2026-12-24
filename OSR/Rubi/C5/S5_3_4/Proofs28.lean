module

public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Rubi.C5.S5_3_4.Stated4
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombinationNear

@[expose] public section

/-! # Rubi section 5.3.4: integrands that split into two terms

The terms come from partial fractions, or from `arctanh u = ½ ln (1 + u) - ½ ln (1 - u)`.  No derivative of an arctangent is taken, so
nothing is left out over ℂ. -/

namespace OSR.Rubi.S5_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  have H : P.powDefined (f * x) m := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hB : d + e * x ≠ 0 := by tauto
  simp only [L.dom_sub_one, L.pow_sub_one h0]
  have hf := left_ne_zero_of_mul h0
  have hx := right_ne_zero_of_mul h0
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (f * x) m = W at *
  generalize P.pow (a + b * I.arctan (c * x)) p = V at *
  field_simp
  ring

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_linear Laws.real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_linear Laws.complex

theorem rule1_listRule1_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1_listRule1.conditions rule1_listRule1.body rule1_listRule1.result rule1_listRule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1_listRule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  have H : P.powDefined (f * x) m := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hB : d + e * x ≠ 0 := by tauto
  simp only [L.dom_sub_one, L.pow_sub_one h0]
  have hf := left_ne_zero_of_mul h0
  have hx := right_ne_zero_of_mul h0
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (f * x) m = W at *
  generalize P.pow (a + b * I.arctan (c * x)) p = V at *
  field_simp
  ring

theorem rule1_listRule1_fractional_real : rule1_listRule1.HoldsF .real := rule1_listRule1_linear Laws.real

theorem rule1_listRule1_fractional_complex : rule1_listRule1.HoldsF .complex := rule1_listRule1_linear Laws.complex

theorem rule2_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  have H : P.powDefined (f * x) m := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hB : d + e * x ≠ 0 := by tauto
  simp only [L.dom_sub_one, L.pow_sub_one h0]
  have hf := left_ne_zero_of_mul h0
  have hx := right_ne_zero_of_mul h0
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (f * x) m = W at *
  generalize P.pow (a + b * I.arctan ((c * x)⁻¹)) p = V at *
  field_simp
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_linear Laws.real

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_linear Laws.complex

theorem rule6_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  have H : P.powDefined (f * x) m := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hB : d + e * x ≠ 0 := by tauto
  simp only [L.dom_add_one, L.pow_add_one h0]
  have hf := left_ne_zero_of_mul h0
  have hx := right_ne_zero_of_mul h0
  refine ⟨by tauto, by simp only [mul_eq_zero]; tauto, ?_⟩
  generalize P.pow (f * x) m = W at *
  generalize P.pow (a + b * I.arctan ((c * x)⁻¹)) p = V at *
  field_simp
  ring

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_linear Laws.real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_linear Laws.complex

theorem rule123_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule123.conditions rule123.body rule123.result rule123.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  clear hc
  simp only [rule123, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hu : I.fnDefined .arctanh (I.ext.fn "u" [x]) := by tauto
  obtain ⟨h5, h6, h7⟩ := L.inv.arctanh_ln _ hu
  try rw [neg_one_mul (I.ext.fn "u" [x])]
  try rw [one_mul (I.ext.fn "u" [x])⁻¹]
  try rw [show -1 * 1 * (I.ext.fn "u" [x])⁻¹ = -(I.ext.fn "u" [x])⁻¹ by ring]
  rw [h7]
  exact ⟨by tauto, by ring⟩

theorem rule123_v2fractional_real : CRule.HoldsFX rule123.heads rule123 .real :=
  ⟨by simp [Supported, rule123.heads], fun E _ => rule123_linear (FunLaws.realWith E)⟩

theorem rule123_v2fractional_complex : CRule.HoldsFX rule123.heads rule123 .complex :=
  ⟨by simp [Supported, rule123.heads], fun E _ => rule123_linear (FunLaws.complexWith E)⟩

theorem rule124_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule124.conditions rule124.body rule124.result rule124.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  clear hc
  simp only [rule124, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hu : I.fnDefined .arctanh ((I.ext.fn "u" [x])⁻¹) := by tauto
  obtain ⟨h5, h6, h7⟩ := L.inv.arctanh_ln _ hu
  try rw [neg_one_mul (I.ext.fn "u" [x])]
  try rw [one_mul (I.ext.fn "u" [x])⁻¹]
  try rw [show -1 * 1 * (I.ext.fn "u" [x])⁻¹ = -(I.ext.fn "u" [x])⁻¹ by ring]
  rw [h7]
  exact ⟨by tauto, by ring⟩

theorem rule124_v2fractional_real : CRule.HoldsFX rule124.heads rule124 .real :=
  ⟨by simp [Supported, rule124.heads], fun E _ => rule124_linear (FunLaws.realWith E)⟩

theorem rule124_v2fractional_complex : CRule.HoldsFX rule124.heads rule124 .complex :=
  ⟨by simp [Supported, rule124.heads], fun E _ => rule124_linear (FunLaws.complexWith E)⟩

theorem rule125_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule125.conditions rule125.body rule125.result rule125.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  clear hc
  simp only [rule125, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hu : I.fnDefined .arctanh (I.ext.fn "u" [x]) := by tauto
  obtain ⟨h5, h6, h7⟩ := L.inv.arctanh_ln _ hu
  try rw [neg_one_mul (I.ext.fn "u" [x])]
  try rw [one_mul (I.ext.fn "u" [x])⁻¹]
  try rw [show -1 * 1 * (I.ext.fn "u" [x])⁻¹ = -(I.ext.fn "u" [x])⁻¹ by ring]
  rw [h7]
  exact ⟨by tauto, by ring⟩

theorem rule125_v2fractional_real : CRule.HoldsFX rule125.heads rule125 .real :=
  ⟨by simp [Supported, rule125.heads], fun E _ => rule125_linear (FunLaws.realWith E)⟩

theorem rule125_v2fractional_complex : CRule.HoldsFX rule125.heads rule125 .complex :=
  ⟨by simp [Supported, rule125.heads], fun E _ => rule125_linear (FunLaws.complexWith E)⟩

theorem rule126_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule126.conditions rule126.body rule126.result rule126.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  clear hc
  simp only [rule126, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hu : I.fnDefined .arctanh ((I.ext.fn "u" [x])⁻¹) := by tauto
  obtain ⟨h5, h6, h7⟩ := L.inv.arctanh_ln _ hu
  try rw [neg_one_mul (I.ext.fn "u" [x])]
  try rw [one_mul (I.ext.fn "u" [x])⁻¹]
  try rw [show -1 * 1 * (I.ext.fn "u" [x])⁻¹ = -(I.ext.fn "u" [x])⁻¹ by ring]
  rw [h7]
  exact ⟨by tauto, by ring⟩

theorem rule126_v2fractional_real : CRule.HoldsFX rule126.heads rule126 .real :=
  ⟨by simp [Supported, rule126.heads], fun E _ => rule126_linear (FunLaws.realWith E)⟩

theorem rule126_v2fractional_complex : CRule.HoldsFX rule126.heads rule126 .complex :=
  ⟨by simp [Supported, rule126.heads], fun E _ => rule126_linear (FunLaws.complexWith E)⟩

end OSR.Rubi.S5_3_4
