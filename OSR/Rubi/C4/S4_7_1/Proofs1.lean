module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_1.Stated
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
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

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule1_nondegenerate : CRule := { rule1 with
  id := rule1.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0)), .or (.int (.var "m")) (.nint
      (.var "n"))] }

noncomputable def rule1_nondegenerate.heads : List OSR.HeadSem := rule1.heads

theorem rule1_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (S : ScaleLaws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule1_nondegenerate.conditions rule1_nondegenerate.body
        rule1_nondegenerate.result rule1_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule1_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule1_nondegenerate, rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hl1 : P.powDefined (d * I.sin (a + b * x)) m := Mo.lift L.pow H3 Ho2
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination I.tan (a + b * x) * h)
  have hc1 : PowerIs P (c) m _ := Mo.const Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hn3 : I.sin (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  have hn5 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.sin (a + b * x) * h)
  have hm1 : PowerIs P (d * I.cos (a + b * x)) m ((P.pow (c * I.tan (a + b * x)) m)⁻¹ * (P.pow
      (d * I.sin (a + b * x)) m * P.pow c m)) := (Mo.mul (Mo.inv (PowerIs.of H2)) (Mo.mul
      (PowerIs.of hl1) hc1)).congr (by
      have hz0 : I.sin (a + b * x) ≠ 0 := hn3; have hz1 : d ≠ 0 := hn5; have hz2 : c ≠ 0 :=
        hn1; simp only [L.fn.tan_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.cos (a + b * x)) (e := m) (r := (P.pow (c * I.tan
      (a + b * x)) m)⁻¹ * (P.pow (d * I.sin (a + b * x)) m * P.pow c m)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.tan (a + b * x)) (e := m + -1) (r := P.pow (c * I.tan
      (a + b * x)) m * (c * I.tan (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.cos (a + b * x)) (e := m + -1) (r := (P.pow (c * I.tan
      (a + b * x)) m)⁻¹ * (P.pow (d * I.sin (a + b * x)) m * P.pow c m) * (d * I.cos
      (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * I.sin (a + b * x)) (e := m + -1) (r := P.pow (d * I.sin
      (a + b * x)) m * (d * I.sin (a + b * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift₂ (v := d * I.sin (a + b * x)) (e := m + n) (r := P.pow (d * I.sin
      (a + b * x)) n * P.pow (d * I.sin (a + b * x)) m) 1 1 0 H3 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, hp1.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H2))) (mul_ne_zero ((L.pow_ne hl1))
      ((L.pow_ne hc1.1)))⟩, ⟨⟨⟨⟨H1, H2⟩, hp1.1⟩, hl1, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.tan L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_relation ((-(P.pow c m * b * m * ψ * (I.cos (a + b * x) - I.sin (a + b * x) * I.tan
      (a + b * x)))) / (I.sin (a + b * x) * I.tan (a + b * x))) (L.fn.tan_eq (a + b * x)) ?_
  have hsd1 := S.scale (c) (c * I.tan (a + b * x)) _ Ho1 hn1 H2
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H2
  have hx1 : P.pow (c * I.tan (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx2 : P.pow c m ≠ 0 := (L.pow_ne hc1.1)
  have hx3 : P.pow (d * I.sin (a + b * x)) m ≠ 0 := (L.pow_ne hl1)
  have hx4 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H1)
  have hn9 : I.tan (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination c * h)
  generalize I.tan (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize I.cos (a + b * x) = X5 at *
  generalize P.pow (d * X2) m = X6 at *
  generalize P.pow c m = X7 at *
  generalize X7 = X8 at *
  field_simp
  ring

theorem rule1_nondegenerate_v2fractional_real : CRule.HoldsFX rule1_nondegenerate.heads
    rule1_nondegenerate .real :=
  ⟨by
      simp [Supported, rule1_nondegenerate.heads, rule1.heads],
        fun E _ => rule1_nondegenerate_reduction (Laws.realWith E) (.realWith E)
        (MonomialLaws.realWith E)⟩

def rule2_nondegenerate : CRule := { rule2 with
  id := rule2.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "m")) (.nint (.var "n")), .or (.int (.var "m")) (.gt (.var "c")
      (.int 0))] }

noncomputable def rule2_nondegenerate.heads : List OSR.HeadSem := rule2.heads

theorem rule2_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
        rule2_nondegenerate.result rule2_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule2_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule2_nondegenerate, rule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hl1 : P.powDefined (d * I.cos (a + b * x)) m := Mo.lift L.pow H3 Ho1
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.cos (a + b * x) * h)
  have hn3 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  have hm1 : PowerIs P (d * I.cos (a + b * x)) m (P.pow (d * I.cos (a + b * x)) m) :=
      (PowerIs.of hl1).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.cos (a + b * x) ≠ 0 := hn3; first | ring1 |
        (field_simp <;> ring))
  have hn5 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination I.tan (a + b * x) * h)
  have hn6 : 1 / c ≠ 0 := by
    rw [show 1 / c = (1) / (c) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn5)
  have hc1 : PowerIs P (1 / c) m _ := Mo.const Ho2 (1 / c) hn6 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn5
  have hn11 : I.tan (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination c * h)
  have hn12 : I.sin (a + b * x) ≠ 0 := L.fn.sin_ne_zero_of_tan hn11
  have hm2 : PowerIs P (d * I.sin (a + b * x)) m (P.pow (c * I.tan (a + b * x)) m * (P.pow
      (d * I.cos (a + b * x)) m * P.pow (1 / c) m)) := (Mo.mul (PowerIs.of H2) (Mo.mul
      (PowerIs.of hm1.1) hc1)).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.cos (a + b * x) ≠ 0 := hn3; have hz2 : c ≠ 0 :=
        hn5; have hz3 : I.sin (a + b * x) ≠ 0 := hn12; simp only [L.fn.tan_eq]; first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.sin (a + b * x)) (e := m) (r := P.pow (c * I.tan (a + b * x)) m *
      (P.pow (d * I.cos (a + b * x)) m * P.pow (1 / c) m)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.tan (a + b * x)) (e := m + -1) (r := P.pow (c * I.tan
      (a + b * x)) m * (c * I.tan (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.cos (a + b * x)) (e := m + -1) (r := P.pow (d * I.cos
      (a + b * x)) m * (d * I.cos (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * I.sin (a + b * x)) (e := m + -1) (r := P.pow (c * I.tan
      (a + b * x)) m * (P.pow (d * I.cos (a + b * x)) m * P.pow (1 / c) m) * (d * I.sin
      (a + b * x))⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift₂ (v := d * I.cos (a + b * x)) (e := m + -1 * n) (r := P.pow (d * I.cos
      (a + b * x)) m * (P.pow (d * I.cos (a + b * x)) n)⁻¹) 1 (-1) 0 hm1.1 H3
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp1.1, hp5.1, mul_ne_zero ((L.pow_ne hl1)) (inv_ne_zero ((L.pow_ne H3)))⟩, ⟨⟨⟨⟨H1, H2⟩,
      hm1.1⟩, hp1.1, mul_ne_zero ((L.pow_ne H2)) (mul_ne_zero ((L.pow_ne hl1))
      ((L.pow_ne hc1.1)))⟩, fun _ => FnDeriv.tan L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_relation ((-(b * m * ψ * (I.cos (a + b * x) - I.sin (a + b * x) * I.tan
      (a + b * x)))) / (P.pow (1 / c) m * I.sin (a + b * x) * I.tan (a + b * x))) (L.fn.tan_eq
      (a + b * x)) ?_
  have hc2 : PowerIs P (1 / c) m _ := Mo.const Ho2 (1 / c) hn6 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn5
  have hm3 : PowerIs P (1 / c) m (P.pow (1 / c) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn5; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := 1 / c) (e := m) (r := P.pow (1 / c) m) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / c) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.tan (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (d * I.cos (a + b * x)) m ≠ 0 := (L.pow_ne hl1)
  have hx4 : P.pow (d * I.cos (a + b * x)) n ≠ 0 := (L.pow_ne H3)
  generalize I.tan (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (d * X2) m = X5 at *
  generalize I.sin (a + b * x) = X6 at *
  generalize P.pow (1 / c) m = X7 at *
  field_simp
  ring

theorem rule2_nondegenerate_v2fractional_real : CRule.HoldsFX rule2_nondegenerate.heads
    rule2_nondegenerate .real :=
  ⟨by
      simp [Supported, rule2_nondegenerate.heads, rule2.heads],
        fun E _ => rule2_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)⟩

def rule3_nondegenerate : CRule := { rule3 with
  id := rule3.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "m")) (.nint (.var "n")), .or (.int (.var "m")) (.gt (.var "c")
      (.int 0))] }

noncomputable def rule3_nondegenerate.heads : List OSR.HeadSem := rule3.heads

theorem rule3_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions rule3_nondegenerate.body
        rule3_nondegenerate.result rule3_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule3_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule3_nondegenerate, rule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hl1 : P.powDefined (d * I.sin (a + b * x)) m := Mo.lift L.pow H3 Ho1
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.sin (a + b * x) * h)
  have hn3 : I.sin (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  have hm1 : PowerIs P (d * I.sin (a + b * x)) m (P.pow (d * I.sin (a + b * x)) m) :=
      (PowerIs.of hl1).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.sin (a + b * x) ≠ 0 := hn3; first | ring1 |
        (field_simp <;> ring))
  have hn5 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .cot (a + b * x) * h)
  have hn6 : 1 / c ≠ 0 := by
    rw [show 1 / c = (1) / (c) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn5)
  have hc1 : PowerIs P (1 / c) m _ := Mo.const Ho2 (1 / c) hn6 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn5
  have hn10 : I.fn .cot (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2)
      (by linear_combination c * h)
  have hn11 : I.cos (a + b * x) ≠ 0 := L.fn.cos_ne_zero_of_cot hn10
  have hm2 : PowerIs P (d * I.cos (a + b * x)) m (P.pow (c * I.fn .cot (a + b * x)) m * (P.pow
      (d * I.sin (a + b * x)) m * P.pow (1 / c) m)) := (Mo.mul (PowerIs.of H2) (Mo.mul
      (PowerIs.of hm1.1) hc1)).congr (by
      have hz0 : I.sin (a + b * x) ≠ 0 := hn3; have hz1 : d ≠ 0 := hn1; have hz2 : I.cos
        (a + b * x) ≠ 0 := hn11; have hz3 : c ≠ 0 := hn5; simp only [L.fn.cot_eq]; first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.cos (a + b * x)) (e := m) (r := P.pow (c * I.fn .cot
      (a + b * x)) m * (P.pow (d * I.sin (a + b * x)) m * P.pow (1 / c) m)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.fn .cot (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .cot
      (a + b * x)) m * (c * I.fn .cot (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.sin (a + b * x)) (e := m + -1) (r := P.pow (d * I.sin
      (a + b * x)) m * (d * I.sin (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * I.cos (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .cot
      (a + b * x)) m * (P.pow (d * I.sin (a + b * x)) m * P.pow (1 / c) m) * (d * I.cos
      (a + b * x))⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift₂ (v := d * I.sin (a + b * x)) (e := m + -1 * n) (r := P.pow (d * I.sin
      (a + b * x)) m * (P.pow (d * I.sin (a + b * x)) n)⁻¹) 1 (-1) 0 hm1.1 H3
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp1.1, hp5.1, mul_ne_zero ((L.pow_ne hl1)) (inv_ne_zero ((L.pow_ne H3)))⟩, ⟨⟨⟨⟨H1, H2⟩,
      hm1.1⟩, hp1.1, mul_ne_zero ((L.pow_ne H2)) (mul_ne_zero ((L.pow_ne hl1))
      ((L.pow_ne hc1.1)))⟩, fun _ => FnDeriv.cot L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_relation ((-(b * m * ψ * (I.cos (a + b * x) * I.fn .cot (a + b * x) - I.sin
      (a + b * x)))) / (P.pow (1 / c) m * I.cos (a + b * x) * I.fn .cot (a + b * x))) (L.fn.cot_eq
      (a + b * x)) ?_
  have hc2 : PowerIs P (1 / c) m _ := Mo.const Ho2 (1 / c) hn6 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn5
  have hm3 : PowerIs P (1 / c) m (P.pow (1 / c) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn5; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := 1 / c) (e := m) (r := P.pow (1 / c) m) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / c) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.fn .cot (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (d * I.sin (a + b * x)) m ≠ 0 := (L.pow_ne hl1)
  have hx4 : P.pow (d * I.sin (a + b * x)) n ≠ 0 := (L.pow_ne H3)
  generalize I.fn .cot (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (d * X2) m = X5 at *
  generalize I.cos (a + b * x) = X6 at *
  generalize P.pow (1 / c) m = X7 at *
  field_simp
  ring

theorem rule3_nondegenerate_v2fractional_real : CRule.HoldsFX rule3_nondegenerate.heads
    rule3_nondegenerate .real :=
  ⟨by
      simp [Supported, rule3_nondegenerate.heads, rule3.heads],
        fun E _ => rule3_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)⟩

def rule4_nondegenerate : CRule := { rule4 with
  id := rule4.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0)), .or (.int (.var "m")) (.nint
      (.var "n"))] }

noncomputable def rule4_nondegenerate.heads : List OSR.HeadSem := rule4.heads

theorem rule4_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (S : ScaleLaws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule4_nondegenerate.conditions rule4_nondegenerate.body
        rule4_nondegenerate.result rule4_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule4_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule4_nondegenerate, rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hl1 : P.powDefined (d * I.cos (a + b * x)) m := Mo.lift L.pow H3 Ho2
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .cot (a + b * x) * h)
  have hc1 : PowerIs P (c) m _ := Mo.const Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.cos (a + b * x) * h)
  have hn5 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  have hm1 : PowerIs P (d * I.sin (a + b * x)) m ((P.pow (c * I.fn .cot (a + b * x)) m)⁻¹ * (P.pow
      (d * I.cos (a + b * x)) m * P.pow c m)) := (Mo.mul (Mo.inv (PowerIs.of H2)) (Mo.mul
      (PowerIs.of hl1) hc1)).congr (by
      have hz0 : d ≠ 0 := hn3; have hz1 : I.cos (a + b * x) ≠ 0 := hn5; have hz2 : c ≠ 0 :=
        hn1; simp only [L.fn.cot_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.sin (a + b * x)) (e := m) (r := (P.pow (c * I.fn .cot
      (a + b * x)) m)⁻¹ * (P.pow (d * I.cos (a + b * x)) m * P.pow c m)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.fn .cot (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .cot
      (a + b * x)) m * (c * I.fn .cot (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.sin (a + b * x)) (e := m + -1) (r := (P.pow (c * I.fn .cot
      (a + b * x)) m)⁻¹ * (P.pow (d * I.cos (a + b * x)) m * P.pow c m) * (d * I.sin
      (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * I.cos (a + b * x)) (e := m + -1) (r := P.pow (d * I.cos
      (a + b * x)) m * (d * I.cos (a + b * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift₂ (v := d * I.cos (a + b * x)) (e := m + n) (r := P.pow (d * I.cos
      (a + b * x)) n * P.pow (d * I.cos (a + b * x)) m) 1 1 0 H3 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, hp1.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H2))) (mul_ne_zero ((L.pow_ne hl1))
      ((L.pow_ne hc1.1)))⟩, ⟨⟨⟨⟨H1, H2⟩, hp1.1⟩, hl1, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.cot L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_relation ((-(P.pow c m * b * m * ψ * (I.cos (a + b * x) * I.fn .cot
      (a + b * x) - I.sin (a + b * x)))) / (I.cos (a + b * x) * I.fn .cot (a + b * x)))
      (L.fn.cot_eq (a + b * x)) ?_
  have hsd1 := S.scale (c) (c * I.fn .cot (a + b * x)) _ Ho1 hn1 H2
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H2
  have hx1 : P.pow (c * I.fn .cot (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx2 : P.pow (d * I.cos (a + b * x)) m ≠ 0 := (L.pow_ne hl1)
  have hx3 : P.pow c m ≠ 0 := (L.pow_ne hc1.1)
  have hn9 : I.fn .cot (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2)
      (by linear_combination c * h)
  have hx4 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H1)
  generalize I.fn .cot (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize I.sin (a + b * x) = X5 at *
  generalize P.pow (d * X2) m = X6 at *
  generalize P.pow c m = X7 at *
  generalize X7 = X8 at *
  field_simp
  ring

theorem rule4_nondegenerate_v2fractional_real : CRule.HoldsFX rule4_nondegenerate.heads
    rule4_nondegenerate .real :=
  ⟨by
      simp [Supported, rule4_nondegenerate.heads, rule4.heads],
        fun E _ => rule4_nondegenerate_reduction (Laws.realWith E) (.realWith E)
        (MonomialLaws.realWith E)⟩

def rule5_nondegenerate : CRule := { rule5 with
  id := rule5.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.app2 .mul (.var "c") (.var "d")) (.int 0))] }

noncomputable def rule5_nondegenerate.heads : List OSR.HeadSem := rule5.heads

theorem rule5_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
        rule5_nondegenerate.result rule5_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule5_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule5_nondegenerate, rule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have Ho1 := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .sec (a + b * x) * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.cos (a + b * x) * h)
  have hn3 : c * d ≠ 0 := by
    rw [show c * d = c * d by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hc1 : PowerIs P (c * d) m _ := Mo.const Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hn5 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  have hm1 : PowerIs P (d * I.cos (a + b * x)) m ((P.pow (c * I.fn .sec (a + b * x)) m)⁻¹ * P.pow
      (c * d) m) := (Mo.mul (Mo.inv (PowerIs.of H2)) hc1).congr (by
      have hz0 : d ≠ 0 := hn2; have hz1 : I.cos (a + b * x) ≠ 0 := hn5; have hz2 : c ≠ 0 :=
        hn1; simp only [L.fn.sec_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.cos (a + b * x)) (e := m) (r := (P.pow (c * I.fn .sec
      (a + b * x)) m)⁻¹ * P.pow (c * d) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.fn .sec (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .sec
      (a + b * x)) m * (c * I.fn .sec (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.cos (a + b * x)) (e := m + -1) (r := (P.pow (c * I.fn .sec
      (a + b * x)) m)⁻¹ * P.pow (c * d) m * (d * I.cos (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift₂ (v := d * I.cos (a + b * x)) (e := n + -1 * m) (r := P.pow (d * I.cos
      (a + b * x)) n * ((P.pow (c * I.fn .sec (a + b * x)) m)⁻¹ * P.pow (c * d) m)⁻¹) 1
      (-1) 0 H3 hm1.1
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨hp4.1, ⟨⟨⟨H1, H2⟩, hp1.1⟩, fun _ => FnDeriv.sec L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_relation (P.pow (c * d) m * b * m * ψ) (L.fn.tan_sec (a + b * x)) ?_
  refine eq_of_relation ((P.pow (c * d) m * b * m * I.fn .sec (a + b * x) * I.sin
      (a + b * x) * ψ) / I.cos (a + b * x)) (L.fn.cos_sec (a + b * x)) ?_
  have hc2 : PowerIs P (c * d) m _ := Mo.const Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm2 : PowerIs P (c * d) m (P.pow (c * d) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : d ≠ 0 := hn2; first | ring1 | (field_simp <;> ring))
  have hp5 := L.shift (v := c * d) (e := m) (r := P.pow (c * d) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c * d) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.fn .sec (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (c * d) m = X5 at *
  generalize I.tan (a + b * x) = X6 at *
  generalize I.sin (a + b * x) = X7 at *
  field_simp
  ring

theorem rule5_nondegenerate_v2fractional_real : CRule.HoldsFX rule5_nondegenerate.heads
    rule5_nondegenerate .real :=
  ⟨by
      simp [Supported, rule5_nondegenerate.heads, rule5.heads],
        fun E _ => rule5_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)⟩

end

end OSR.Rubi.S4_7_1
