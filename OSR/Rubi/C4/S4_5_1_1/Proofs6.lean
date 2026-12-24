module

public import OSR.Rubi.C4.S4_5_1_1.Proofs
public import OSR.Rubi.C4.S4_5_1_1.Stated
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.5.1.1: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_5_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11_source.conditions rule11_source.body rule11_source.result
      rule11_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have r0 : I.root (0 : 𝕜) 2 = 0 := by simpa using L.root_sq 0 L.root_zero
  have a0 : a ≠ 0 := by
    rintro rfl
    obtain rfl : b = 0 := by simpa using (by tauto : (0 : 𝕜) ^ 2 - b ^ 2 = 0)
    exact absurd (by tauto) (by simpa [r0] using hF)
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (c + d * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rule11_source_fractional_real : rule11_source.HoldsF .real :=
  rule11_source_linear Laws.real

theorem rule11_source_fractional_complex : rule11_source.HoldsF .complex :=
  rule11_source_linear Laws.complex

theorem rule8_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result
      rule8.integrals := by
  refine L.reduction (derivative% rule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  exact ⟨⟨hF, hF⟩, by ring⟩

theorem rule8_fractional_real : rule8.HoldsF .real :=
  rule8_reduction Laws.real

theorem rule8_fractional_complex : rule8.HoldsF .complex :=
  rule8_reduction Laws.complex

end OSR.Rubi.S4_5_1_1
