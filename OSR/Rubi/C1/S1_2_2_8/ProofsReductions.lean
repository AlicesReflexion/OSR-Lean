module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_2_8.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.8: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi.S1_2_2_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3_source.conditions rule3_source.body rule3_source.result rule3_source.integrals := by
  refine L.reduction (derivative% rule3_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  have hn1 := L.of_root_ne H4 H5
  have hp1 := L.shift (v := d + e * x) (e := q + 1) (r := P.pow (d + e * x) q * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := q + 1 + -1) (r := P.pow (d + e * x) q) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨hp1.1, H4, H5⟩, ⟨⟨⟨⟨hp1.1, H4⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (H2) (H1)⟩, fun _ => hn1⟩, ?_⟩
  have hs1 := L.root_sq _ H4
  generalize P.pow (d + e * x) q = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  generalize eD3 : c * d ^ 4 + b * d ^ 2 * e ^ 2 + (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) * e ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule3_source_fractional_real : rule3_source.HoldsF .real := rule3_source_reduction Laws.real

theorem rule3_source_fractional_complex : rule3_source.HoldsF .complex := rule3_source_reduction Laws.complex

theorem rule4_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4_source.conditions rule4_source.body rule4_source.result rule4_source.integrals := by
  refine L.reduction (derivative% rule4_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  have hn1 := L.of_root_ne H4 H5
  have hp1 := L.shift (v := d + e * x) (e := q + 1) (r := P.pow (d + e * x) q * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := q + 1 + -1) (r := P.pow (d + e * x) q) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨hp1.1, H4, H5⟩, ⟨⟨⟨⟨hp1.1, H4⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (H2) (H1)⟩, fun _ => hn1⟩, ?_⟩
  have hs1 := L.root_sq _ H4
  generalize P.pow (d + e * x) q = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  generalize eD3 : c * d ^ 4 + (-(c * x ^ 4) + X2 ^ 2) * e ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule4_source_fractional_real : rule4_source.HoldsF .real := rule4_source_reduction Laws.real

theorem rule4_source_fractional_complex : rule4_source.HoldsF .complex := rule4_source_reduction Laws.complex

end

end OSR.Rubi.S1_2_2_8
