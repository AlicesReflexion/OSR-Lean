module

public import OSR.Rubi.C4.S4_1_1_3.Proofs2
public import OSR.Rubi.C4.S4_1_1_3.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.1.3: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_1_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result
      rule27.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨-, ⟨j, rfl⟩, k, hk⟩ := hc
  obtain rfl : p = 2 * k := by linear_combination 2 * hk
  obtain ⟨⟨ht, hp⟩, hm⟩ := hF
  have h0 := L.pow.ne_zero _ _ hp
  have hc0 := L.fn.tan_ne _ ht
  rw [L.fn.tan_eq] at h0
  have hs0 : I.sin (e + f * x) ≠ 0 := left_ne_zero_of_mul h0
  have h1 : 1 - I.sin (e + f * x) ^ 2 = I.cos (e + f * x) ^ 2 := by
    linear_combination -L.fn.sq (e + f * x)
  have h2 : (2 : 𝕜) * k * 2⁻¹ = k := by field_simp
  simp only [h1, h2, L.dom_two_mul_int, L.dom_int, L.pow_two_mul_int, L.pow_int, L.fn.tan_eq,
    mul_zpow, inv_zpow] at hm ⊢
  refine ⟨⟨⟨hs0, hm⟩, pow_ne_zero 2 hc0, zpow_ne_zero _ (pow_ne_zero 2 hc0)⟩, ?_⟩
  rw [pow_two (I.cos _), mul_zpow]
  ring

theorem rule27_fractional_complex : rule27.HoldsF .complex :=
  rule27_linear Laws.complex

end OSR.Rubi.S4_1_1_3
