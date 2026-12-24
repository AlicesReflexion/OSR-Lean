module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_2_7.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi.S1_2_2_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule11_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule11_source.conditions listRule11_source.body listRule11_source.result listRule11_source.integrals := by
  refine L.reduction (derivative% listRule11_source) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule11_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := fun h => H4 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H3, hn1⟩, H3, H4⟩, ⟨mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2), mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H4 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem listRule11_source_fractional_real : listRule11_source.HoldsF .real := listRule11_source_reduction Laws.real

theorem listRule11_source_fractional_complex : listRule11_source.HoldsF .complex := listRule11_source_reduction Laws.complex

theorem listRule12_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule12_source.conditions listRule12_source.body listRule12_source.result listRule12_source.integrals := by
  refine L.reduction (derivative% listRule12_source) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule12_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hn1 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H4 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H3, hn1⟩, H3, H4⟩, ⟨mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2), mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H4 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem listRule12_source_fractional_real : listRule12_source.HoldsF .real := listRule12_source_reduction Laws.real

theorem listRule12_source_fractional_complex : listRule12_source.HoldsF .complex := listRule12_source_reduction Laws.complex

end

end OSR.Rubi.S1_2_2_7
