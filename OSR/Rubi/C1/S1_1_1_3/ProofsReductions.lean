module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_1_3.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi.S1_1_1_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule70_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule70.conditions rule70.body rule70.result rule70.integrals := by
  refine L.reduction (derivative% rule70) rfl (by decide) fun env hc x hF => ?_
  simp only [rule70, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "f" = f, env "p" = p at *
  obtain ⟨k1, hi1⟩ := hc
  obtain rfl : m = n + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hz1 : (a + b * x) ^ (-k1) = ((a + b * x) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H1) (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (a + b * x) ^ (-k1) = ((a + b * x) ^ k1)⁻¹ := hz1
  have hp1 := L.shift (v := a + b * x) (e := n) (r := P.pow (a + b * x) (n + (k1 : 𝕜)) * ((a + b * x) ^ k1)⁻¹) 1 (-k1) H1 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.int_pow (v := a + b * x) (e := n + (k1 : 𝕜) + -1 * n) (r := (a + b * x) ^ k1) k1 ((L.pow.ne_zero _ _ H1))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, H2⟩, H3⟩, hp2.1⟩, ?_⟩
  have hx1 : (a + b * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H1))
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (f * x) p = X2 at *
  generalize P.pow (a + b * x) (n + (k1 : 𝕜)) = X3 at *
  generalize (a + b * x) ^ k1 = X4 at *
  field_simp

theorem rule70_fractional_real : rule70.HoldsF .real := rule70_reduction Laws.real

theorem rule70_fractional_complex : rule70.HoldsF .complex := rule70_reduction Laws.complex

theorem listRule60_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule60.conditions listRule60.body listRule60.result listRule60.integrals := by
  refine L.reduction (derivative% listRule60) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule60, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "f" = f, env "p" = p at *
  obtain ⟨k1, hi1⟩ := hc
  obtain rfl : m = n + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hz1 : (a + b * x) ^ (-k1) = ((a + b * x) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H1) (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (a + b * x) ^ (-k1) = ((a + b * x) ^ k1)⁻¹ := hz1
  have hp1 := L.shift (v := a + b * x) (e := n) (r := P.pow (a + b * x) (n + (k1 : 𝕜)) * ((a + b * x) ^ k1)⁻¹) 1 (-k1) H1 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.int_pow (v := a + b * x) (e := n + (k1 : 𝕜) + -1 * n) (r := (a + b * x) ^ k1) k1 ((L.pow.ne_zero _ _ H1))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, H2⟩, H3⟩, hp2.1⟩, ?_⟩
  have hx1 : (a + b * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H1))
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (f * x) p = X2 at *
  generalize P.pow (a + b * x) (n + (k1 : 𝕜)) = X3 at *
  generalize (a + b * x) ^ k1 = X4 at *
  field_simp

theorem listRule60_fractional_real : listRule60.HoldsF .real := listRule60_reduction Laws.real

theorem listRule60_fractional_complex : listRule60.HoldsF .complex := listRule60_reduction Laws.complex

end

end OSR.Rubi.S1_1_1_3
