module

public import OSR.Rubi.C4.S4_1_3_1.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.3.1: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.reduction (derivative% rule11) rfl (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, H2, Ho1, Ho2, ⟨k1, hi1⟩, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r := P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * n + (k1 : 𝕜) + 2 ≠ 0 := fun h0 => Ho2.elim (fun Ho2' => O.combination _ _ _ _ 2 2 1 (by decide) Ho2' Ho1 (by push_cast; linear_combination (1) * h0)) (fun Ho2' => O.combination _ _ _ _ 2 0 1 (by decide) Ho1 Ho1 (by push_cast; linear_combination (1) * (h0 - (2) * Ho2')))
  have hn2 : d * f * ((k1 : 𝕜) / 2 + n + 1) ≠ 0 := by
    rw [show d * f * ((k1 : 𝕜) / 2 + n + 1) = (1 / 2) * d * f * (2 * n + (k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H5)) (hn1)
  have hn3 : d * ((k1 : 𝕜) / 2 + n + 1) ≠ 0 := by
    rw [show d * ((k1 : 𝕜) / 2 + n + 1) = (1 / 2) * d * (2 * n + (k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)
  refine ⟨⟨hp1.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin (e + f * x)) n * B * b * (2 * a * d * n + 2 * a * d + b * c * (k1 : 𝕜) - 2 * b * c + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x) * (k1 : 𝕜)))) / (d * (2 * n + (k1 : 𝕜) + 2) * (a + b * I.sin (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin (e + f * x)) n * B * (c + d * I.sin (e + f * x)) * ((k1 : 𝕜) - 2)) / (d * (2 * n + (k1 : 𝕜) + 2) * (a + b * I.sin (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : (k1 : 𝕜) / 2 + n + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + n + 1 = (1 / 2) * (2 * n + (k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  rw [show 2 * n + (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + n + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_reduction Laws.real .real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_reduction Laws.complex .complex

end OSR.Rubi.S4_1_3_1
