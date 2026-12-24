module

public import OSR.Rubi.C4.S4_1_0_3.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.0.3: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_1_0_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = 2 - n := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := (2 - n) + -1 * 1) (r := P.pow (a * (I.sin (e + f * x))⁻¹) (2 - n) * (a * (I.sin (e + f * x))⁻¹)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := b * (I.cos (e + f * x))⁻¹) (e := n + -1 * 1) (r := P.pow (b * (I.cos (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := (2 - n) + -1 * 1 + -1) (r := P.pow (a * (I.sin (e + f * x))⁻¹) (2 - n) * ((a * (I.sin (e + f * x))⁻¹) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := b * (I.cos (e + f * x))⁻¹) (e := n + -1 * 1 + -1) (r := P.pow (b * (I.cos (e + f * x))⁻¹) n * ((b * (I.cos (e + f * x))⁻¹) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : f * (n + -1 * 1) ≠ 0 := by
    rw [show f * (n + -1 * 1) = (n - 1) * f by ring]
    exact mul_ne_zero ((sub_ne_zero.2 H1)) (H3)
  refine ⟨⟨⟨⟨⟨H7, hp1.1⟩, H9, hp2.1⟩, hn1⟩, fun _ => FnDeriv.csc L.fn H7 rfl, fun _ => FnDeriv.sec L.fn H9 rfl⟩, ?_⟩
  refine eq_of_relation (P.pow (a * (I.sin (e + f * x))⁻¹) (2 - n) * P.pow (b * (I.cos (e + f * x))⁻¹) n) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H9)
  have hx2 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H7)
  have hn2 : n + -1 * 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (b * X2⁻¹) n = X3 at *
  generalize P.pow (a * X1⁻¹) (2 - n) = X4 at *
  generalize eD1 : n + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule1_fractional_real : rule1.HoldsF .real := (rule1_reduction Laws.real).noIntegrals

theorem rule1_fractional_complex : rule1.HoldsF .complex := (rule1_reduction Laws.complex).noIntegrals

end OSR.Rubi.S4_1_0_3
