module

public import OSR.FractionalPower.ComplexArccosh
public import OSR.Rubi.C1.S1_1_2_1.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.2.1 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_1_2_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule2` with a change: the condition a ≠ 0. Without it: the result divides by a, so it has no
value where that is 0, although the integrand has one. -/
def rule2_nondegenerate : CRule := {rule2 with
  id := rule2.id ++ "_nondegenerate"
  conditions := rule2.conditions ++ [.ne (.var "a") (.int 0)]}

theorem rule2_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.result rule2_nondegenerate.integrals := by
  refine L.reduction (derivative% rule2_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2_nondegenerate, rule2, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  replace H2 := H2.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H2 (by push_cast; ring)
  have hp1 := L.half_pow (v := a + b * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (a + b * x ^ 2) 2 * (a + b * x ^ 2)) 1 H2
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H3 ⊢
  have hn1 : a * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show a * I.root (a + b * x ^ 2) 2 = a * I.root (a + b * x ^ 2) 2 by ring]
    exact mul_ne_zero (H1) ((L.root_ne hr1 (L.pow.ne_zero _ _ H2)))
  refine ⟨⟨⟨hr1, hn1⟩, fun _ => (L.pow.ne_zero _ _ H2)⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H2))
  have hx2 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real := (rule2_nondegenerate_reduction Laws.real).noIntegrals

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex := (rule2_nondegenerate_reduction Laws.complex).noIntegrals

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule3` with a change: the condition a ≠ 0; the tests on p are replaced by p ≠ -1. Without it:
the result divides by 2 a (p + 1), so it has no value where that is 0, although the integrand has
one. -/
def rule3_nondegenerate : CRule := {rule3 with
  id := rule3.id ++ "_nondegenerate"
  conditions := [.ne (.var "a") (.int 0), .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]}

theorem rule3_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions rule3_nondegenerate.body rule3_nondegenerate.result rule3_nondegenerate.integrals := by
  refine L.reduction (derivative% rule3_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3_nondegenerate, rule3, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H1, H2⟩ := hc
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨hp1.1, ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real := rule3_nondegenerate_reduction Laws.real

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex := rule3_nondegenerate_reduction Laws.complex

end

end OSR.Rubi.S1_1_2_1
