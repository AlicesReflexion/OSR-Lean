module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_3_1_2.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_1_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.reduction (derivative% rule11) rfl (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, Ho1, Ho2, ⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) n * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (k1 : 𝕜) / 2 + 2) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .sec (e + f * x)) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 2) (r := P.pow (a + b * I.tan
      (e + f * x)) n * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : f * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2) = (f * (k1 : 𝕜)) / (2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (H2) (hn1)) (by norm_num)
  have hn3 : d ^ 2 * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show d ^ 2 * ((k1 : 𝕜) / 2) = ((k1 : 𝕜) * d ^ 2) / (2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (pow_ne_zero _ H1)) (by norm_num)
  refine ⟨⟨⟨H5, hp4.1⟩, H7, hp5.1⟩, ⟨⟨⟨⟨⟨H5, H6⟩, H7, hp1.1⟩, hn2⟩, hn3⟩,
      fun _ => FnDeriv.sec L.fn H5 rfl, fun _ => FnDeriv.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      ((k1 : 𝕜) / 2) * b ^ 2 * (4 * n + (k1 : 𝕜) - 4)) / ((k1 : 𝕜) * (a + b * I.tan
      (e + f * x)) ^ 2)) (L.fn.tan_sq_sec (L.fn.sec_ne _ H5)) ?_
  refine eq_of_relation ((-(P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      ((k1 : 𝕜) / 2))) / (a + b * I.tan (e + f * x)) ^ 2) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H5)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X3 at *
  generalize P.pow (a + b * X2) n = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_reduction Laws.complex .complex

/-- `rule15` where the denominators of the result are not zero. -/
def rule15_nondegenerate : CRule := {rule15 with
  id := rule15.id ++ "_nondegenerate"
  conditions := rule15.conditions ++ [.ne (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n")))
      (.int 0)]}

theorem rule15_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions rule15_nondegenerate.body
        rule15_nondegenerate.result rule15_nondegenerate.integrals := by
  refine L.reduction (derivative% rule15_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15_nondegenerate, rule15, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, Ho1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨k1,
      hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((k1 : 𝕜) / 2) * ((d * I.fn .sec (e + f * x)) ^ 2)⁻¹) 1
      (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2 + -1) (r :=
      P.pow (d * I.fn .sec (e + f * x)) ((k1 : 𝕜) / 2) * ((d * I.fn .sec (e + f * x)) ^ 3)⁻¹) 1
      (-3) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + 2) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x)) ^ 2) 1 2 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H7, hp1.1⟩, H9, hp5.1⟩, ⟨⟨⟨⟨⟨H7, hp1.1⟩, H9, hp2.1⟩, mul_ne_zero (mul_ne_zero (H5)
      (H2)) (H6)⟩, mul_ne_zero (pow_ne_zero _ (H5)) (H6)⟩, fun _ => FnDeriv.sec L.fn H7 rfl,
      fun _ => FnDeriv.tan L.fn H9 rfl⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      ((k1 : 𝕜) / 2)) / I.fn .sec (e + f * x) ^ 2) (L.fn.tan_sq_sec (L.fn.sec_ne _ H7)) ?_
  refine eq_of_relation ((-(P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      ((k1 : 𝕜) / 2) * ((k1 : 𝕜) - 4))) / (b ^ 2 * I.fn .sec (e + f * x) ^ 2 * (4 * n +
      (k1 : 𝕜)))) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H7)
  rw [show 4 * n + (k1 : 𝕜) = 2 * ((k1 : 𝕜) / 2 + 2 * n) by ring]
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X3 at *
  generalize P.pow (a + b * X2) n = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 2 * n = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule15_nondegenerate_fractional_complex : rule15_nondegenerate.HoldsF .complex :=
    rule15_nondegenerate_reduction Laws.complex

end

end OSR.Rubi.S4_3_1_2
