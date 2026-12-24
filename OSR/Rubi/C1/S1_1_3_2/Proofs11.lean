module

public import OSR.HeadSemantics
public import OSR.Rubi.C1.S1_1_3_2.Stated6
public import OSR.Toolkit.LinearCombinationHalves
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi.S1_1_3_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule39_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule39, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc2 : I.ext.fn "s" [env "a", env "b"] ≠ 0 := by tauto
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have h3 := L.root_ofNat 3
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · field_simp
    ring

theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads], fun E _ =>
    rule39_linear (NearLaws.realWith E)⟩

theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨by simp [Supported, rule39.heads], fun E _ =>
    rule39_linear (NearLaws.complexWith E)⟩

theorem rule40_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule40, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 2 =
      -1 * env "a" * I.ext.fn "s" [env "a", env "b"] ^ 2 := by tauto
  have hc2 : I.ext.fn "s" [env "a", env "b"] ≠ 0 := by tauto
  have hd : env "a" + env "b" * (x ^ 2) ^ 2 ≠ 0 := by
    rw [← pow_mul]; tauto
  obtain ⟨n0, n1, n2, n3⟩ := binomial_square' (u := x ^ 2) hc1 hc2 hd
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · rw [← pow_mul] at n3
    rw [show x ^ 4 = x ^ (2 * 2) from rfl, n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize hD : r + -1 * s * x ^ 2 = D at *
    field_simp
    subst hD
    ring

theorem rule40_v2fractional_real : CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨by simp [Supported, rule40.heads], fun E _ =>
    rule40_linear (NearLaws.realWith E)⟩

theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨by simp [Supported, rule40.heads], fun E _ =>
    rule40_linear (NearLaws.complexWith E)⟩

theorem rule42_linear [CharZero 𝕜] (L : PolyLaws I P) :
    AntiderivRecHoldsF I P "x" rule42.conditions rule42.body rule42.result rule42.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule42, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 2 =
      -1 * env "a" * I.ext.fn "s" [env "a", env "b"] ^ 2 := by tauto
  have hc2 : I.ext.fn "r" [env "a", env "b"] ≠ 0 := by tauto
  have hm : P.powDefined x (env "m") := by tauto
  have hp : P.powDefined x (env "n") := by tauto
  obtain ⟨p1, p2⟩ : P.powDefined x (env "n" * 2⁻¹) ∧
      P.pow x (env "n") = P.pow x (env "n" * 2⁻¹) ^ 2 := by
    by_cases h : ∃ k : ℤ, env "m" = k
    · exact L.half hp (inv_mul_cancel_right₀ two_ne_zero _) (by tauto)
    · have h1 := L.pow_of_nonint _ _ (env "n" * 2⁻¹) h hm
      have h3 := (L.alg.mul_int x _ 2 h1).2
      exact ⟨h1, by
        rw [Int.cast_ofNat, inv_mul_cancel_right₀ (two_ne_zero : (2 : 𝕜) ≠ 0)] at h3
        exact_mod_cast h3⟩
  have hd : env "a" + env "b" * P.pow x (env "n" * 2⁻¹) ^ 2 ≠ 0 := by rw [← p2]; tauto
  rw [p2] at hF ⊢
  obtain ⟨n0, n1, n2, n3⟩ := binomial_square (u := P.pow x (env "n" * 2⁻¹)) hc1 hc2 hd
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize P.pow x (env "n" * 2⁻¹) = u at *
    generalize hD : r + -1 * s * u = D at *
    field_simp
    subst hD
    ring

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real :=
  ⟨by simp [Supported, rule42.heads], fun E _ =>
    rule42_linear (PolyLaws.realWith E)⟩

theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  ⟨by simp [Supported, rule42.heads], fun E _ =>
    rule42_linear (PolyLaws.complexWith E)⟩

theorem rule43_linear [CharZero 𝕜] (L : PolyLaws I P) :
    AntiderivRecHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule43, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : env "b" * I.ext.fn "r" [env "a", env "b"] ^ 2 =
      -1 * env "a" * I.ext.fn "s" [env "a", env "b"] ^ 2 := by tauto
  have hc2 : I.ext.fn "s" [env "a", env "b"] ≠ 0 := by tauto
  have hm : P.powDefined x (env "m") := by tauto
  have hp : P.powDefined x (env "n") := by tauto
  obtain ⟨p1, p2⟩ : P.powDefined x (env "n" * 2⁻¹) ∧
      P.pow x (env "n") = P.pow x (env "n" * 2⁻¹) ^ 2 := by
    by_cases h : ∃ k : ℤ, env "m" = k
    · exact L.half hp (inv_mul_cancel_right₀ two_ne_zero _) (by tauto)
    · have h1 := L.pow_of_nonint _ _ (env "n" * 2⁻¹) h hm
      have h3 := (L.alg.mul_int x _ 2 h1).2
      exact ⟨h1, by
        rw [Int.cast_ofNat, inv_mul_cancel_right₀ (two_ne_zero : (2 : 𝕜) ≠ 0)] at h3
        exact_mod_cast h3⟩
  have hd : env "a" + env "b" * P.pow x (env "n" * 2⁻¹) ^ 2 ≠ 0 := by rw [← p2]; tauto
  rw [p2] at hF ⊢
  obtain ⟨p3, p4⟩ := L.alg.mul_int x _ (-1) p1
  obtain ⟨p5, p6⟩ := L.alg.add x _ _ hm p3
  have p7 : env "m" + env "n" * 2⁻¹ * ((-1 : ℤ) : 𝕜) = env "m" + -1 * env "n" * 2⁻¹ := by
    push_cast
    ring
  rw [p7] at p5 p6
  rw [p4, zpow_neg_one] at p6
  have p8 := L.alg.ne_zero _ _ p1
  rw [p6]
  obtain ⟨n0, n1, n2, n3⟩ := binomial_square' (u := P.pow x (env "n" * 2⁻¹)) hc1 hc2 hd
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · try simp only [mul_eq_zero, not_or]
    tauto
  · rw [n3]
    generalize env "a" = a, env "b" = b at *
    generalize I.ext.fn "r" [a, b] = r, I.ext.fn "s" [a, b] = s at *
    generalize P.pow x (env "n" * 2⁻¹) = u at *
    generalize hD : r + -1 * s * u = D at *
    field_simp
    subst hD
    ring

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun E _ =>
    rule43_linear (PolyLaws.realWith E)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads], fun E _ =>
    rule43_linear (PolyLaws.complexWith E)⟩

theorem rule45_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule45.conditions rule45.body rule45.result rule45.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule45, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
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

theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨by simp [Supported, rule45.heads], fun E _ =>
    rule45_linear (NearLaws.realWith E)⟩

theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  ⟨by simp [Supported, rule45.heads], fun E _ =>
    rule45_linear (NearLaws.complexWith E)⟩

theorem rule46_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule46, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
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

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun E _ =>
    rule46_linear (NearLaws.realWith E)⟩

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨by simp [Supported, rule46.heads], fun E _ =>
    rule46_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S1_1_3_2
