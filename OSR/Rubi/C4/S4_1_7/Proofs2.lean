module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_7

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.7 #20: rewriting as the same integral. -/
theorem rubi417r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule48.conditions
      rule48.body rule48.result
      rule48.integrals := by
  intro env _ t hF
  simp [rule48, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule48_fractional_real : rule48.HoldsF .real :=
  rubi417r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule48_fractional_complex : rule48.HoldsF .complex :=
  rubi417r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule35_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.reduction (derivative% rule35) rfl (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨Ho1, Ho2, H1, H2⟩ := hc
  have hp1 := L.shift (v := b * I.sin (e + f * x) ^ 2) (e := p + -1) (r := P.pow (b * I.sin
      (e + f * x) ^ 2) p * (b * I.sin (e + f * x) ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := b * I.sin (e + f * x) ^ 2) (e := p + -1 * 1) (r := P.pow (b * I.sin
      (e + f * x) ^ 2) p * (b * I.sin (e + f * x) ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by
      linear_combination (b * I.sin (e + f * x)) * h)
  have hn3 : p ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho2 Ho2
      (by push_cast; linear_combination h)
  have hn4 : 2 * f * p ≠ 0 := by
    rw [show 2 * f * p = 2 * f * p by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn3)
  have hn5 : 2 * p ≠ 0 := by
    rw [show 2 * p = 2 * p by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  refine ⟨hp2.1, ⟨⟨⟨⟨(L.fn.cot_of _ hn1), hF⟩, hn4⟩, hn5⟩, fun _ => FnDeriv.cot L.fn
      (L.fn.cot_of _ hn1) rfl⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (b * I.sin (e + f * x) ^ 2) p * (2 * I.cos
      (e + f * x) * p - I.cos (e + f * x) - I.fn .cot (e + f * x) * I.sin (e + f * x)))) /
      (2 * p * I.sin (e + f * x))) (L.fn.cot_eq (e + f * x)) ?_
  refine eq_of_relation ((-(P.pow (b * I.sin (e + f * x) ^ 2) p * (2 * p - 1))) / (2 * p * I.sin
      (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (b * X1 ^ 2) p = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  field_simp
  ring

theorem rule35_fractional_real : rule35.HoldsF .real := rule35_reduction Laws.real .real

theorem rule35_fractional_complex : rule35.HoldsF .complex := rule35_reduction Laws.complex .complex

theorem rule36_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  refine L.reduction (derivative% rule36) rfl (by decide) fun env hc x hF => ?_
  simp only [rule36, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨Ho1, Ho2, H1, H2⟩ := hc
  have hp1 := L.shift (v := b * I.sin (e + f * x) ^ 2) (e := p + 1) (r := P.pow (b * I.sin
      (e + f * x) ^ 2) p * (b * I.sin (e + f * x) ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := b * I.sin (e + f * x) ^ 2) (e := p + 1 + -1) (r := P.pow (b * I.sin
      (e + f * x) ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by
      linear_combination (b * I.sin (e + f * x)) * h)
  have hn3 : 2 * p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn4 : b * f * (2 * p + 1) ≠ 0 := by
    rw [show b * f * (2 * p + 1) = b * f * (2 * p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H2)) (hn3)
  have hn5 : b * (2 * p + 1) ≠ 0 := by
    rw [show b * (2 * p + 1) = b * (2 * p + 1) by ring]
    exact mul_ne_zero (H1) (hn3)
  refine ⟨hp1.1, ⟨⟨⟨⟨(L.fn.cot_of _ hn1), hp1.1⟩, hn4⟩, hn5⟩, fun _ => FnDeriv.cot L.fn
      (L.fn.cot_of _ hn1) rfl⟩, ?_⟩
  refine eq_of_relation ((P.pow (b * I.sin (e + f * x) ^ 2) p * I.sin (e + f * x) * (2 * I.cos
      (e + f * x) * p + I.cos (e + f * x) - I.fn .cot (e + f * x) * I.sin (e + f * x))) /
      (2 * p + 1)) (L.fn.cot_eq (e + f * x)) ?_
  refine eq_of_relation (P.pow (b * I.sin (e + f * x) ^ 2) p) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn7 : 2 * p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (b * X1 ^ 2) p = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : 2 * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule36_fractional_real : rule36.HoldsF .real := rule36_reduction Laws.real .real

theorem rule36_fractional_complex : rule36.HoldsF .complex := rule36_reduction Laws.complex .complex

end

end OSR.Rubi.S4_1_7
