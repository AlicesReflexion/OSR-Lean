module

public import OSR.HeadSemantics
public import OSR.Rubi.C1.S1_1_3_7.Stated6
public import OSR.Toolkit.LinearCombinationHalves
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi.S1_1_3_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule12_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 3 =
      env "a" * I.ext.fn "s" [env "a", env "b"] ^ 3 := by tauto
  have hc3 : I.ext.fn "s" [env "a", env "b"] ≠ 0 := by tauto
  have hc4 : env "a" ≠ 0 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := fun h => by
    rw [h] at hc1
    simp_all
  have hd : env "a" + env "b" * x ^ 3 ≠ 0 := by
    try simp only [mul_eq_zero, not_or] at hF
    tauto
  obtain ⟨n0, n1, n2, n3⟩ := binomial_cube (u := x) hc1 hc2 hd
  have h2 : (3 : 𝕜) ≠ 0 := three_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · try simp only [mul_eq_zero, not_or] at hF ⊢
    tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize hD : r + s * x = D at *
    generalize hE : r ^ 2 + -1 * r * s * x + s ^ 2 * x ^ 2 = E at *
    field_simp
    subst hD hE
    ring

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ =>
    rule12_linear (NearLaws.realWith E)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ =>
    rule12_linear (NearLaws.complexWith E)⟩

theorem rule13_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 3 =
      -1 * env "a" * I.ext.fn "s" [env "a", env "b"] ^ 3 := by tauto
  have hc3 : I.ext.fn "s" [env "a", env "b"] ≠ 0 := by tauto
  have hc4 : env "a" ≠ 0 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := fun h => by
    rw [h] at hc1
    simp_all
  have hd : env "a" + env "b" * x ^ 3 ≠ 0 := by
    try simp only [mul_eq_zero, not_or] at hF
    tauto
  obtain ⟨n0, n1, n2, n3⟩ := binomial_cube_neg (u := x) hc1 hc2 hd
  have h2 : (3 : 𝕜) ≠ 0 := three_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · try simp only [mul_eq_zero, not_or] at hF ⊢
    tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize hD : r + -1 * s * x = D at *
    generalize hE : r ^ 2 + r * s * x + s ^ 2 * x ^ 2 = E at *
    field_simp
    subst hD hE
    ring

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    rule13_linear (NearLaws.realWith E)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    rule13_linear (NearLaws.complexWith E)⟩

theorem rule30_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule30, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc2 : I.ext.fn "r" [env "b", env "a"] ≠ 0 := by tauto
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have h3 := L.root_ofNat 3
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · field_simp
    ring

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads], fun E _ =>
    rule30_linear (NearLaws.realWith E)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads], fun E _ =>
    rule30_linear (NearLaws.complexWith E)⟩

theorem rule32_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule32, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc2 : I.ext.fn "r" [env "b", env "a"] ≠ 0 := by tauto
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have h3 := L.root_ofNat 3
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · field_simp
    ring

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    rule32_linear (NearLaws.realWith E)⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    rule32_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S1_1_3_7
