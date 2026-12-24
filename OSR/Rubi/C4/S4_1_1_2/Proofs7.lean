module

public import OSR.Rubi.C4.S4_1_1_2.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.1.2: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_1_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule17_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.reduction (derivative% rule17) rfl (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2) * (g * I.cos (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) - 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * f * g * ((k1 : 𝕜) / 2 + -1 * 1) * (a + b * I.sin (e + f * x)) ≠ 0 := by
    rw [show a * f * g * ((k1 : 𝕜) / 2 + -1 * 1) * (a + b * I.sin (e + f * x)) = (1 / 2) * ((k1 : 𝕜) - 2) * a * f * g * (a + b * I.sin (e + f * x)) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (H2)) (H1)) (H7)
  have hn3 : a * ((k1 : 𝕜) / 2 + -1 * 1) ≠ 0 := by
    rw [show a * ((k1 : 𝕜) / 2 + -1 * 1) = (1 / 2) * ((k1 : 𝕜) - 2) * a by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)
  refine ⟨H6, ⟨⟨hp1.1, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_relation (((-1) * 2 * P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2) * b ^ 2) / (((k1 : 𝕜) - 2) * a * (a + b * I.sin (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((2 * P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2)) / (((k1 : 𝕜) - 2) * a * (a + b * I.sin (e + f * x)) ^ 2)) hq1 ?_
  have hn4 : (k1 : 𝕜) / 2 + -1 * 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + -1 * 1 = (1 / 2) * ((k1 : 𝕜) - 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  rw [show (k1 : 𝕜) - 2 = 2 * ((k1 : 𝕜) / 2 + -1 * 1) by ring]
  generalize I.cos (e + f * x) = X1 at *
  generalize P.pow (g * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.sin (e + f * x) = X3 at *
  generalize eD1 : (k1 : 𝕜) / 2 + -1 * 1 = D1 at *
  generalize eD2 : a + b * X3 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule17_fractional_real : rule17.HoldsF .real := rule17_reduction Laws.real .real

theorem rule17_fractional_complex : rule17.HoldsF .complex := rule17_reduction Laws.complex .complex

end OSR.Rubi.S4_1_1_2
