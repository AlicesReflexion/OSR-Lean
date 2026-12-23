module

public import OSR.Rubi.C1.S1_2_2_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.DefinedCondition
public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# 1.2.2.7, rules whose result uses the square root of `c / a`
-/

namespace OSR.Rubi.S1_2_2_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule33_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule33.conditions listRule33.body listRule33.result listRule33.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [listRule33, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  have h1 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have ha : a ≠ 0 := by tauto
  have hk : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  obtain ⟨hD, hs⟩ : d + e * x ^ 2 ≠ 0 ∧ I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have hDs := mul_ne_zero hD hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hs1 := L.root_sq _ h1
  clear hc hv hF h1
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1
  have hk1 : a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) ≠ 0 := fun h => hk (by linear_combination h)
  have hk2 := right_ne_zero_of_mul hk1
  have hk3 : a * q ^ 2 * d ^ 2 + -1 * a * e ^ 2 = a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) := by ring
  rw [hk3]
  clear hk hk1 hk3 hDs
  generalize I.root (a + b * x ^ 2 + a * q ^ 2 * x ^ 4) 2 = s at *
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : q ^ 2 * d ^ 2 + -1 * e ^ 2 = N at *
  field_simp
  subst e1 e2
  ring

theorem listRule33_v2fractional_real : CRule.HoldsFX listRule33.heads listRule33 .real :=
  ⟨by simp [Supported, listRule33.heads], fun E _ =>
    listRule33_linear (Laws.realWith E)⟩

theorem listRule33_v2fractional_complex : CRule.HoldsFX listRule33.heads listRule33 .complex :=
  ⟨by simp [Supported, listRule33.heads], fun E _ =>
    listRule33_linear (Laws.complexWith E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule34_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule34.conditions listRule34.body listRule34.result listRule34.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [listRule34, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  have h1 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have ha : a ≠ 0 := by tauto
  have hk : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  obtain ⟨hD, hs⟩ : d + e * x ^ 2 ≠ 0 ∧ I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have hDs := mul_ne_zero hD hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hs1 := L.root_sq _ h1
  clear hc hv hF h1
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1
  have hk1 : a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) ≠ 0 := fun h => hk (by linear_combination h)
  have hk2 := right_ne_zero_of_mul hk1
  have hk3 : a * q ^ 2 * d ^ 2 + -1 * a * e ^ 2 = a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) := by ring
  rw [hk3]
  clear hk hk1 hk3 hDs
  generalize I.root (a + a * q ^ 2 * x ^ 4) 2 = s at *
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : q ^ 2 * d ^ 2 + -1 * e ^ 2 = N at *
  field_simp
  subst e1 e2
  ring

theorem listRule34_v2fractional_real : CRule.HoldsFX listRule34.heads listRule34 .real :=
  ⟨by simp [Supported, listRule34.heads], fun E _ =>
    listRule34_linear (Laws.realWith E)⟩

theorem listRule34_v2fractional_complex : CRule.HoldsFX listRule34.heads listRule34 .complex :=
  ⟨by simp [Supported, listRule34.heads], fun E _ =>
    listRule34_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_2_2_7
