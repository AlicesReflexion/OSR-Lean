module

public import OSR.Rubi.C4.S4_3_1_3.Proofs
public import OSR.Rubi.C4.S4_3_1_3.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.3.1.3: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_3_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result
      rule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨k, rfl⟩, -⟩ := hc
  simp only [L.dom_int, L.pow_int] at hF ⊢
  obtain ⟨hs, ht, hu⟩ := hF
  have C0 := L.fn.tan_ne _ ht
  have h1 : a + b * I.tan (e + f * x) =
      (a * I.cos (e + f * x) + b * I.sin (e + f * x)) * (I.cos (e + f * x))⁻¹ := by
    rw [L.fn.tan_eq]
    field_simp
  rw [h1] at hu ⊢
  rw [mul_zpow, inv_zpow]
  exact ⟨⟨⟨hs, left_ne_zero_of_mul hu⟩, C0, zpow_ne_zero _ C0⟩, by ring⟩

theorem rule3_fractional_real : rule3.HoldsF .real :=
  rule3_linear Laws.real

theorem rule3_fractional_complex : rule3.HoldsF .complex :=
  rule3_linear Laws.complex

end OSR.Rubi.S4_3_1_3
