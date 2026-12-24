module

public import OSR.Rubi.C4.S4_1_4_2.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.4.2: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_1_4_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule10_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.reduction (derivative% rule10) rfl (by decide) fun env hc x hF => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A, env "C" = C, env "c" = c, env "d" = d at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H6, H7, H8⟩ := hF
  have hn1 := L.of_root_ne H7 H8
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.sin (e + f * x)) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : 2 * m + 3 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 2 (by decide) Ho1' Ho1' (by push_cast; linear_combination (1) * h0)) (fun Ho1' => (by norm_num : (2 : 𝕜) ≠ 0) (by linear_combination h0 - (2) * Ho1'))
  have hn3 : b * f * (2 * m + 3) * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show b * f * (2 * m + 3) * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 = b * f * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 * (2 * m + 3) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H8)) (hn2)
  refine ⟨⟨H6, H7, H8⟩, ⟨⟨hp1.1, H7, hn3⟩, fun _ => hn1⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) m * C * (2 * a * m + 3 * a - 2 * b * m * I.sin (e + f * x) - b * I.sin (e + f * x)))) / (I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 * (2 * m + 3) * (a - b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((2 * P.pow (a + b * I.sin (e + f * x)) m * C * I.sin (e + f * x)) / (b * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 * (2 * m + 3) * (a - b * I.sin (e + f * x)))) hq2 ?_
  have hn4 : 2 * m + 3 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn6 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.root (-(a * d) / b + d * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : 2 * m + 3 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : a - b * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule10_fractional_real : rule10.HoldsF .real := rule10_reduction Laws.real .real

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_reduction Laws.complex .complex

theorem rule9_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.reduction (derivative% rule9) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A, env "B" = B, env "C" = C, env "c" = c, env "d" = d at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H7, H8, H9⟩ := hF
  have hn1 := L.of_root_ne H8 H9
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.sin (e + f * x)) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : 2 * m + 3 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 2 (by decide) Ho1' Ho1' (by push_cast; linear_combination (1) * h0)) (fun Ho1' => (by norm_num : (2 : 𝕜) ≠ 0) (by linear_combination h0 - (2) * Ho1'))
  have hn3 : b * f * (2 * m + 3) * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show b * f * (2 * m + 3) * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 = b * f * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 * (2 * m + 3) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H9)) (hn2)
  refine ⟨⟨H7, H8, H9⟩, ⟨⟨hp1.1, H8, hn3⟩, fun _ => hn1⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) m * C * (2 * a * m + 3 * a - 2 * b * m * I.sin (e + f * x) - b * I.sin (e + f * x)))) / (I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 * (2 * m + 3) * (a - b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((2 * P.pow (a + b * I.sin (e + f * x)) m * C * I.sin (e + f * x)) / (b * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 * (2 * m + 3) * (a - b * I.sin (e + f * x)))) hq2 ?_
  have hn4 : 2 * m + 3 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn6 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.root (-(a * d) / b + d * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : 2 * m + 3 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : a - b * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_reduction Laws.real .real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_reduction Laws.complex .complex

end OSR.Rubi.S4_1_4_2
