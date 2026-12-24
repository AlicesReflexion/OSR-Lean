module

public import OSR.HeadSemantics
public import OSR.Rubi.C1.S1_4_3.Stated5
public import OSR.Toolkit.LinearCombinationHalves
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi.S1_4_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 3 =
      env "a" * I.ext.fn "s" [env "a", env "b"] ^ 3 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := by tauto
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
  · have hq : I.root (env "d" + env "e" * x + env "f" * x ^ 2) 2 ≠ 0 := by
      simp only [mul_eq_zero, not_or] at hF
      tauto
    simp only [mul_inv] at n3 ⊢
    rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize I.root (env "d" + env "e" * x + env "f" * x ^ 2) 2 = q at *
    generalize hD : r + s * x = D at *
    generalize hE : r ^ 2 + -1 * r * s * x + s ^ 2 * x ^ 2 = E at *
    field_simp
    subst hD hE
    ring

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ =>
    rule6_linear (NearLaws.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads], fun E _ =>
    rule6_linear (NearLaws.complexWith E)⟩

theorem rule7_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 3 =
      env "a" * I.ext.fn "s" [env "a", env "b"] ^ 3 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := by tauto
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
  · have hq : I.root (env "d" + env "f" * x ^ 2) 2 ≠ 0 := by
      simp only [mul_eq_zero, not_or] at hF
      tauto
    simp only [mul_inv] at n3 ⊢
    rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize I.root (env "d" + env "f" * x ^ 2) 2 = q at *
    generalize hD : r + s * x = D at *
    generalize hE : r ^ 2 + -1 * r * s * x + s ^ 2 * x ^ 2 = E at *
    field_simp
    subst hD hE
    ring

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ =>
    rule7_linear (NearLaws.realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ =>
    rule7_linear (NearLaws.complexWith E)⟩

theorem rule8_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 3 =
      -1 * env "a" * I.ext.fn "s" [env "a", env "b"] ^ 3 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := by tauto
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
  · have hq : I.root (env "d" + env "e" * x + env "f" * x ^ 2) 2 ≠ 0 := by
      simp only [mul_eq_zero, not_or] at hF
      tauto
    simp only [mul_inv] at n3 ⊢
    rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize I.root (env "d" + env "e" * x + env "f" * x ^ 2) 2 = q at *
    generalize hD : r + -1 * s * x = D at *
    generalize hE : r ^ 2 + r * s * x + s ^ 2 * x ^ 2 = E at *
    field_simp
    subst hD hE
    ring

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ =>
    rule8_linear (NearLaws.realWith E)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads], fun E _ =>
    rule8_linear (NearLaws.complexWith E)⟩

theorem rule9_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 3 =
      -1 * env "a" * I.ext.fn "s" [env "a", env "b"] ^ 3 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := by tauto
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
  · have hq : I.root (env "d" + env "f" * x ^ 2) 2 ≠ 0 := by
      simp only [mul_eq_zero, not_or] at hF
      tauto
    simp only [mul_inv] at n3 ⊢
    rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize I.root (env "d" + env "f" * x ^ 2) 2 = q at *
    generalize hD : r + -1 * s * x = D at *
    generalize hE : r ^ 2 + r * s * x + s ^ 2 * x ^ 2 = E at *
    field_simp
    subst hD hE
    ring

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_linear (NearLaws.realWith E)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S1_4_3
