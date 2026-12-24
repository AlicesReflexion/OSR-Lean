module

public import OSR.Rubi.C4.S4_7_6.Proofs1
public import OSR.Rubi.C4.S4_7_6.Stated
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.7.6: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_7_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule16_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result
      rule16.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule16, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨n, rfl⟩, -⟩ := hc
  simp only [L.dom_int, L.pow_int] at hF ⊢
  obtain ⟨⟨hm, hs, hs0⟩, ht, ht0⟩ := hF
  have S0 := L.fn.csc_ne _ hs
  have C0 := L.fn.sec_ne _ ht
  have h1 : I.sin (2 * a + 2 * b * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) := by
    rw [← L.fn.sin_two]
    congr 1
    ring
  have h2 : I.sin (2 * a + 2 * b * x) ≠ 0 := by
    rw [h1]
    exact mul_ne_zero (mul_ne_zero two_ne_zero S0) C0
  have h3 : I.fn .csc (a + b * x) * I.fn .sec (a + b * x) = 2 * I.fn .csc (2 * a + 2 * b * x) := by
    rw [L.fn.csc_eq, L.fn.sec_eq, L.fn.csc_eq, h1]
    field_simp
  have h4 : I.fn .csc (2 * a + 2 * b * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero h2
  have h5 := congrArg (· ^ n) h3
  simp only [mul_zpow] at h5
  refine ⟨⟨hm, L.fn.csc_of _ h2, h4⟩, two_ne_zero, ?_⟩
  linear_combination (-(P.pow (c + d * x) m)) * h5

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  rule16_linear Laws.complex

end OSR.Rubi.S4_7_6
