module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_3.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi.S1_2_3_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule8_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.reduction (derivative% rule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "b" = b, env "c" = c, env "n2" = n2,
    env "p" = p at *
  obtain ⟨rfl, hq1, H1, H2⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := -1 * n + 1) (r := (P.pow x n)⁻¹ * x) (-1) 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := -1 * n + 1 + -1) (r := (P.pow x n)⁻¹) (-1) 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H7 ⊢
  have hp6 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := p + 1)
      (r := P.pow (b * P.pow x n + c * P.pow x n ^ 2) p * (b * P.pow x n + c * P.pow x n ^ 2))
      1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp7 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := p + 1 + -1)
      (r := P.pow (b * P.pow x n + c * P.pow x n ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  simp only [hp6.2, hp7.2, and_true]
  have hD : n * (2 * p + 1) + 1 ≠ 0 := fun h => H2 (by linear_combination h)
  refine ⟨⟨⟨hp2.1, ⟨H4, hp1.1⟩, hp6.1⟩, mul_ne_zero H1 hD⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := L.pow_ne H4
  have hx2 : x ≠ 0 := L.pow.ne_zero _ _ H4
  generalize P.pow x n = X1 at *
  generalize P.pow (b * X1 + c * X1 ^ 2) p = X2 at *
  generalize eD1 : n * (2 * p + 1) + 1 = D1 at *
  field_simp
  subst eD1
  linear_combination X2 * hq1

theorem rule8_fractional_real : rule8.HoldsF .real := (rule8_reduction Laws.real).noIntegrals

theorem rule8_fractional_complex : rule8.HoldsF .complex := (rule8_reduction Laws.complex).noIntegrals

end

end OSR.Rubi.S1_2_3_3
