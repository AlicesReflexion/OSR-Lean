module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_1.Stated
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule9_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule9)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .sec (a + b * x) * h)
  have hc1 : PowerIs P (c ^ 2) m _ := (PowerIs.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hm1 : PowerIs P (c * I.cos (a + b * x)) m ((P.pow (c * I.fn .sec (a + b * x)) m)⁻¹ * P.pow
      (c ^ 2) m) := (Mo.mul (Mo.inv (PowerIs.of H2)) hc1).congr (by
      have hz0 : c ≠ 0 := hn1; simp only [L.fn.sec_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := c * I.cos (a + b * x)) (e := m) (r := (P.pow (c * I.fn .sec
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.fn .sec (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .sec
      (a + b * x)) m * (c * I.fn .sec (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c * I.cos (a + b * x)) (e := m + -1) (r := (P.pow (c * I.fn .sec
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m * (c * I.cos (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp1.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H2))) ((L.pow_ne hc1.1))⟩, ⟨⟨⟨H1, H2⟩,
      hp1.1⟩, fun _ => FnDeriv.sec L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_relation (P.pow (c ^ 2) m * b * m * ψ) (L.fn.tan_sec (a + b * x)) ?_
  refine eq_of_relation ((P.pow (c ^ 2) m * b * m * I.fn .sec (a + b * x) * I.sin
      (a + b * x) * ψ) / I.cos (a + b * x)) (L.fn.cos_sec (a + b * x)) ?_
  have hc2 : PowerIs P (c ^ 2) m _ := (PowerIs.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hm2 : PowerIs P (c ^ 2) m (P.pow (c ^ 2) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := c ^ 2) (e := m) (r := P.pow (c ^ 2) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c ^ 2) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.fn .sec (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ H1)
  have hx4 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize P.pow (c * X1) m = X2 at *
  generalize I.cos (a + b * x) = X3 at *
  generalize P.pow (c ^ 2) m = X4 at *
  generalize I.tan (a + b * x) = X5 at *
  generalize I.sin (a + b * x) = X6 at *
  field_simp
  ring

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by
      simp [Supported, rule9.heads], fun E _ => rule9_reduction (Laws.realWith E)
        (MonomialLaws.realWith E)⟩

theorem rule10_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule10)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .csc (a + b * x) * h)
  have hc1 : PowerIs P (c ^ 2) m _ := (PowerIs.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hm1 : PowerIs P (c * I.sin (a + b * x)) m ((P.pow (c * I.fn .csc (a + b * x)) m)⁻¹ * P.pow
      (c ^ 2) m) := (Mo.mul (Mo.inv (PowerIs.of H2)) hc1).congr (by
      have hz0 : c ≠ 0 := hn1; simp only [L.fn.csc_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := c * I.sin (a + b * x)) (e := m) (r := (P.pow (c * I.fn .csc
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.fn .csc (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .csc
      (a + b * x)) m * (c * I.fn .csc (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c * I.sin (a + b * x)) (e := m + -1) (r := (P.pow (c * I.fn .csc
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m * (c * I.sin (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp1.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H2))) ((L.pow_ne hc1.1))⟩, ⟨⟨⟨H1, H2⟩,
      hp1.1⟩, fun _ => FnDeriv.csc L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_relation (-(P.pow (c ^ 2) m * b * m * ψ)) (L.fn.cot_csc (a + b * x)) ?_
  refine eq_of_relation ((-(P.pow (c ^ 2) m * b * I.cos (a + b * x) * I.fn .csc
      (a + b * x) * m * ψ)) / I.sin (a + b * x)) (L.fn.sin_csc (a + b * x)) ?_
  have hc2 : PowerIs P (c ^ 2) m _ := (PowerIs.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hm2 : PowerIs P (c ^ 2) m (P.pow (c ^ 2) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := c ^ 2) (e := m) (r := P.pow (c ^ 2) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c ^ 2) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.fn .csc (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  have hx4 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ H1)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize P.pow (c * X1) m = X2 at *
  generalize I.sin (a + b * x) = X3 at *
  generalize P.pow (c ^ 2) m = X4 at *
  generalize I.fn .cot (a + b * x) = X5 at *
  generalize I.cos (a + b * x) = X6 at *
  field_simp
  ring

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by
      simp [Supported, rule10.heads], fun E _ => rule10_reduction (Laws.realWith E)
        (MonomialLaws.realWith E)⟩

end

end OSR.Rubi.S4_7_1
