module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_3.Stated3
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_3

end OSR.Rubi.S1_2_3_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_3_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule40_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule40, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, -, -, -, -, -, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  exact ⟨⟨⟨H11, H12⟩, ⟨H11, H14⟩, H15⟩, rfl⟩

theorem rule40_fractional_real : rule40.HoldsF .real := rule40_linear Laws.real

theorem rule40_fractional_complex : rule40.HoldsF .complex := rule40_linear Laws.complex

theorem rule41_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body rule41.result rule41.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule41, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, -, -, -, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  exact ⟨⟨⟨H9, H10⟩, H11, H12⟩, rfl⟩

theorem rule41_fractional_real : rule41.HoldsF .real := rule41_linear Laws.real

theorem rule41_fractional_complex : rule41.HoldsF .complex := rule41_linear Laws.complex

end

end OSR.Rubi.S1_2_3_3
