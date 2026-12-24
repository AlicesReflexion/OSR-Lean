module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_1_1.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.1: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi.S1_2_1_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.reduction (derivative% rule2) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H1)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hp1 := L.shift (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) p * (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : b + 2 * c * x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) * ((b + 2 * c * x) / (4 * c)) by (field_simp <;> ring), h, zero_mul])
  have hn3 : (2 * p + 1) * (b + 2 * c * x) ≠ 0 := by
    rw [show (2 * p + 1) * (b + 2 * c * x) = (2 * p + 1) * (b + 2 * c * x) by ring]
    exact mul_ne_zero (H2) (hn2)
  refine ⟨⟨hp1.1, hn3⟩, ?_⟩
  have hn4 : b + 2 * c * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : 2 * p + 1 = D1 at *
  generalize eD2 : b + 2 * c * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := (rule2_reduction Laws.real).noIntegrals

theorem rule2_fractional_complex : rule2.HoldsF .complex := (rule2_reduction Laws.complex).noIntegrals

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction (derivative% rule4) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨k1, rfl⟩ := hc
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by linear_combination (b + c * x) * h)
  have hn2 : b + c * x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by linear_combination x * h)
  have hp1 := L.int_pow (v := b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := x ^ k1 * (b + c * x) ^ k1) k1 (L.pow.ne_zero _ _ hF)
      (by push_cast; ring) (by
      rw [show b * x + c * x ^ 2 = x * (b + c * x) by ring, mul_zpow])
  have hp2 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hn4 : b + c * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp3 := L.int_pow (v := b + c * x) (e := (k1 : 𝕜)) (r := (b + c * x) ^ k1) k1 (hn4)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  exact ⟨hp2.1, hp3.1⟩

theorem rule4_fractional_real : rule4.HoldsF .real := rule4_reduction Laws.real

theorem rule4_fractional_complex : rule4.HoldsF .complex := rule4_reduction Laws.complex

end

end OSR.Rubi.S1_2_1_1
