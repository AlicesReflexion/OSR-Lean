module

public import OSR.Rubi.C4.S4_1_10.Proofs2
public import OSR.Rubi.C4.S4_1_10.Stated
public import OSR.Rubi.C4.S4_1_10.Stated2
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.10: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_1_10

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result
      rule11.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have d0 : d ≠ 0 := by tauto
  have e1 := L.fn.sin_add ((d * e - c * f) * d⁻¹) (c * f * d⁻¹ + f * x)
  rw [show (d * e - c * f) * d⁻¹ + (c * f * d⁻¹ + f * x) = e + f * x by field_simp; ring] at e1
  rw [e1]
  generalize I.sin (c * f * d⁻¹ + f * x) = s1 at *
  generalize I.cos (c * f * d⁻¹ + f * x) = t1 at *
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rule11_fractional_real : rule11.HoldsF .real :=
  rule11_linear Laws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex :=
  rule11_linear Laws.complex

theorem rule34_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.reduction (derivative% rule34) rfl (by decide) fun env hc x hF => ?_
  simp only [rule34, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨H1, ⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Hg1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.int_pow (v := c + d * x) (e := (k2 : 𝕜)) (r := (c + d * x) ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hz1 : (a + b * I.sin (e + f * x)) ^ (k1 + 1) = (a + b * I.sin (e + f * x)) ^ k1 * (a + b * I.sin (e + f * x)) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1) (r := (a + b * I.sin (e + f * x)) ^ k1 * (a + b * I.sin (e + f * x))) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hz2 : (c + d * x) ^ (k2 - 1) = (c + d * x) ^ k2 * (c + d * x)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := c + d * x) (e := (k2 : 𝕜) + -1) (r := (c + d * x) ^ k2 * (c + d * x)⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  have hp5 := L.int_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + b * I.sin (e + f * x)) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (rfl)
  have hp6 := L.int_pow (v := c + d * x) (e := (k2 : 𝕜) + -1 * 1) (r := (c + d * x) ^ k2 * (c + d * x)⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn4 : f * ((k1 : 𝕜) + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show f * ((k1 : 𝕜) + 1) * (a ^ 2 + -1 * b ^ 2) = ((k1 : 𝕜) + 1) * f * (a - b) * (a + b) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H5)) (hn2)) (hn3)
  have hn5 : ((k1 : 𝕜) + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show ((k1 : 𝕜) + 1) * (a ^ 2 + -1 * b ^ 2) = ((k1 : 𝕜) + 1) * (a - b) * (a + b) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) (hn3)
  refine ⟨⟨⟨hp1.1, hp3.1⟩, ⟨hp6.1, hp3.1⟩, hp1.1, hp3.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp3.1⟩, hn4⟩, H1⟩, hn4⟩, hn5⟩, ?_⟩
  refine eq_of_relation ((-((a + b * I.sin (e + f * x)) ^ k1 * (c + d * x) ^ k2 * b ^ 2)) / ((a - b) * (a + b))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn6 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : a - b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : a + b ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize (c + d * x) ^ k2 = X2 at *
  generalize (a + b * X1) ^ k1 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  generalize eD3 : a ^ 2 + -1 * b ^ 2 = D3 at *
  generalize eD4 : a - b = D4 at *
  generalize eD5 : a + b = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem rule34_fractional_real : rule34.HoldsF .real := rule34_reduction Laws.real .real

theorem rule34_fractional_complex : rule34.HoldsF .complex := rule34_reduction Laws.complex .complex

end OSR.Rubi.S4_1_10
