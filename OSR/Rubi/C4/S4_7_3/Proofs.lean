module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_3.Stated
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule7)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by linear_combination I.sin (a + b * x) * h)
  have hc1 : PowerIs P (c ^ 2) m _ := (PowerIs.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hn4 : I.sin (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by linear_combination c * h)
  have hm1 : PowerIs P (c * (I.sin (a + b * x))⁻¹) m ((P.pow (c * I.sin (a + b * x)) m)⁻¹ * P.pow
      (c ^ 2) m) := (Mo.mul (Mo.inv (PowerIs.of hF)) hc1).congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : I.sin (a + b * x) ≠ 0 := hn4; first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := c * (I.sin (a + b * x))⁻¹) (e := m) (r := (P.pow (c * I.sin
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * (I.sin (a + b * x))⁻¹) (e := m + -1) (r := (P.pow (c * I.sin
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m * (c * (I.sin (a + b * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := c * I.sin (a + b * x)) (e := m + -1) (r := P.pow (c * I.sin
      (a + b * x)) m * (c * I.sin (a + b * x))⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨(L.fn.csc_of _ hn4), hp1.1⟩, mul_ne_zero (inv_ne_zero ((L.pow_ne hF)))
      ((L.pow_ne hc1.1))⟩, ⟨⟨⟨(L.fn.csc_of _ hn4), hp1.1⟩, hF⟩, fun _ => FnDeriv.csc L.fn
      (L.fn.csc_of _ hn4) rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerIs P (c ^ 2) m _ := (PowerIs.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hm2 : PowerIs P (c ^ 2) m (P.pow (c ^ 2) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := c ^ 2) (e := m) (r := P.pow (c ^ 2) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c ^ 2) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.sin (a + b * x)) m ≠ 0 := (L.pow_ne hF)
  generalize I.sin (a + b * x) = X1 at *
  generalize P.pow (c * X1) m = X2 at *
  generalize P.pow (c ^ 2) m = X3 at *
  generalize I.cos (a + b * x) = X4 at *
  field_simp
  ring

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by
      simp [Supported, rule7.heads], fun E _ => rule7_reduction (Laws.realWith E)
        (MonomialLaws.realWith E)⟩

theorem rule8_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule8)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by linear_combination I.cos (a + b * x) * h)
  have hc1 : PowerIs P (c ^ 2) m _ := (PowerIs.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hn4 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by linear_combination c * h)
  have hm1 : PowerIs P (c * (I.cos (a + b * x))⁻¹) m ((P.pow (c * I.cos (a + b * x)) m)⁻¹ * P.pow
      (c ^ 2) m) := (Mo.mul (Mo.inv (PowerIs.of hF)) hc1).congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : I.cos (a + b * x) ≠ 0 := hn4; first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := c * (I.cos (a + b * x))⁻¹) (e := m) (r := (P.pow (c * I.cos
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.cos (a + b * x)) (e := m + -1) (r := P.pow (c * I.cos
      (a + b * x)) m * (c * I.cos (a + b * x))⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c * (I.cos (a + b * x))⁻¹) (e := m + -1) (r := (P.pow (c * I.cos
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m * (c * (I.cos (a + b * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨(L.fn.sec_of _ hn4), hp1.1⟩, mul_ne_zero (inv_ne_zero ((L.pow_ne hF)))
      ((L.pow_ne hc1.1))⟩, ⟨⟨hF, (L.fn.sec_of _ hn4), hp1.1⟩, fun _ => FnDeriv.sec L.fn
      (L.fn.sec_of _ hn4) rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerIs P (c ^ 2) m _ := (PowerIs.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hm2 : PowerIs P (c ^ 2) m (P.pow (c ^ 2) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := c ^ 2) (e := m) (r := P.pow (c ^ 2) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c ^ 2) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.cos (a + b * x)) m ≠ 0 := (L.pow_ne hF)
  generalize I.cos (a + b * x) = X1 at *
  generalize P.pow (c * X1) m = X2 at *
  generalize P.pow (c ^ 2) m = X3 at *
  generalize I.sin (a + b * x) = X4 at *
  field_simp
  ring

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by
      simp [Supported, rule8.heads], fun E _ => rule8_reduction (Laws.realWith E)
        (MonomialLaws.realWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule1_nondegenerate : CRule := { rule1 with
  id := rule1.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.app2 .mul (.var "c") (.var "d")) (.int 0))] }

noncomputable def rule1_nondegenerate.heads : List OSR.HeadSem := rule1.heads

theorem rule1_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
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
  have Ho1 := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.sin (a + b * x) * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination I.fn .csc (a + b * x) * h)
  have hn3 : c * d ≠ 0 := by
    rw [show c * d = c * d by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hc1 : PowerIs P (c * d) m _ := Mo.const Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hn6 : I.sin (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination c * h)
  have hm1 : PowerIs P (d * I.fn .csc (a + b * x)) m ((P.pow (c * I.sin (a + b * x)) m)⁻¹ * P.pow
      (c * d) m) := (Mo.mul (Mo.inv (PowerIs.of H1)) hc1).congr (by
      have hz0 : d ≠ 0 := hn2; have hz1 : c ≠ 0 := hn1; have hz2 : I.sin (a + b * x) ≠ 0 :=
        hn6; simp only [L.fn.csc_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.fn .csc (a + b * x)) (e := m) (r := (P.pow (c * I.sin
      (a + b * x)) m)⁻¹ * P.pow (c * d) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.sin (a + b * x)) (e := m + -1) (r := P.pow (c * I.sin
      (a + b * x)) m * (c * I.sin (a + b * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (a + b * x)) (e := m + -1) (r := (P.pow (c * I.sin
      (a + b * x)) m)⁻¹ * P.pow (c * d) m * (d * I.fn .csc (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift₂ (v := d * I.fn .csc (a + b * x)) (e := n + -1 * m) (r := P.pow
      (d * I.fn .csc (a + b * x)) n * ((P.pow (c * I.sin (a + b * x)) m)⁻¹ * P.pow (c * d) m)⁻¹) 1
      (-1) 0 H3 hm1.1
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H2, hp4.1⟩, ⟨⟨H1, H2, hp1.1⟩, fun _ => FnDeriv.csc L.fn H2 rfl⟩, fun ψ => ?_⟩
  refine eq_of_relation (-(P.pow (c * d) m * b * m * ψ)) (L.fn.cot_csc (a + b * x)) ?_
  refine eq_of_relation ((-(P.pow (c * d) m * b * I.cos (a + b * x) * I.fn .csc
      (a + b * x) * m * ψ)) / I.sin (a + b * x)) (L.fn.sin_csc (a + b * x)) ?_
  have hc2 : PowerIs P (c * d) m _ := Mo.const Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm2 : PowerIs P (c * d) m (P.pow (c * d) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : d ≠ 0 := hn2; first | ring1 | (field_simp <;> ring))
  have hp5 := L.shift (v := c * d) (e := m) (r := P.pow (c * d) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c * d) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.sin (a + b * x)) m ≠ 0 := (L.pow_ne H1)
  have hx3 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H2)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.fn .csc (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (c * d) m = X5 at *
  generalize I.cos (a + b * x) = X6 at *
  generalize I.fn .cot (a + b * x) = X7 at *
  field_simp
  ring

theorem rule1_nondegenerate_v2fractional_real : CRule.HoldsFX rule1_nondegenerate.heads
    rule1_nondegenerate .real :=
  ⟨by
      simp [Supported, rule1_nondegenerate.heads, rule1.heads],
        fun E _ => rule1_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)⟩

def rule2_nondegenerate : CRule := { rule2 with
  id := rule2.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.app2 .mul (.var "c") (.var "d")) (.int 0))] }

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
  have Ho1 := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.cos (a + b * x) * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination I.fn .sec (a + b * x) * h)
  have hn3 : c * d ≠ 0 := by
    rw [show c * d = c * d by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hc1 : PowerIs P (c * d) m _ := Mo.const Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hn5 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination c * h)
  have hm1 : PowerIs P (d * I.fn .sec (a + b * x)) m ((P.pow (c * I.cos (a + b * x)) m)⁻¹ * P.pow
      (c * d) m) := (Mo.mul (Mo.inv (PowerIs.of H1)) hc1).congr (by
      have hz0 : d ≠ 0 := hn2; have hz1 : I.cos (a + b * x) ≠ 0 := hn5; have hz2 : c ≠ 0 :=
        hn1; simp only [L.fn.sec_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.fn .sec (a + b * x)) (e := m) (r := (P.pow (c * I.cos
      (a + b * x)) m)⁻¹ * P.pow (c * d) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.cos (a + b * x)) (e := m + -1) (r := P.pow (c * I.cos
      (a + b * x)) m * (c * I.cos (a + b * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .sec (a + b * x)) (e := m + -1) (r := (P.pow (c * I.cos
      (a + b * x)) m)⁻¹ * P.pow (c * d) m * (d * I.fn .sec (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift₂ (v := d * I.fn .sec (a + b * x)) (e := n + -1 * m) (r := P.pow
      (d * I.fn .sec (a + b * x)) n * ((P.pow (c * I.cos (a + b * x)) m)⁻¹ * P.pow (c * d) m)⁻¹) 1
      (-1) 0 H3 hm1.1
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H2, hp4.1⟩, ⟨⟨H1, H2, hp1.1⟩, fun _ => FnDeriv.sec L.fn H2 rfl⟩, fun ψ => ?_⟩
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
  have hx1 : P.pow (c * I.cos (a + b * x)) m ≠ 0 := (L.pow_ne H1)
  have hx2 : P.pow (c * d) m ≠ 0 := (L.pow_ne hc1.1)
  have hx3 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H2)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.fn .sec (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (c * d) m = X5 at *
  generalize I.sin (a + b * x) = X6 at *
  generalize I.tan (a + b * x) = X7 at *
  field_simp
  ring

theorem rule2_nondegenerate_v2fractional_real : CRule.HoldsFX rule2_nondegenerate.heads
    rule2_nondegenerate .real :=
  ⟨by
      simp [Supported, rule2_nondegenerate.heads, rule2.heads],
        fun E _ => rule2_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)⟩

def rule3_nondegenerate : CRule := { rule3 with
  id := rule3.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0)), .or (.int (.var "m")) (.nint
      (.var "n"))] }

noncomputable def rule3_nondegenerate.heads : List OSR.HeadSem := rule3.heads

theorem rule3_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (S : ScaleLaws I P)
    (Mo : MonomialLaws I P) :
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
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hl1 : P.powDefined (d * (I.cos (a + b * x))⁻¹) m := Mo.lift L.pow H4 Ho2
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H1)
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹) = c * (I.sin (a + b * x) / I.cos
        (a + b * x)) by
        (generalize I.sin (a + b * x) = X2 at *; generalize I.cos
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hc1 : PowerIs P (c) m _ := Mo.const Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show d * (I.cos (a + b * x))⁻¹ = d * (1 / I.cos (a + b * x)) by
        (generalize I.cos (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn6 : I.sin (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹) = I.sin (a + b * x) * (c / I.cos
        (a + b * x)) by
        (generalize I.sin (a + b * x) = X2 at *; generalize I.cos
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hm1 : PowerIs P (d * (I.sin (a + b * x))⁻¹) m ((P.pow (c * (I.sin (a + b * x) * (I.cos
      (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.cos (a + b * x))⁻¹) m * P.pow c m)) := (Mo.mul (Mo.inv
      (PowerIs.of H2)) (Mo.mul (PowerIs.of hl1) hc1)).congr (by
      have hz0 : d ≠ 0 := hn3; have hz1 : I.cos (a + b * x) ≠ 0 :=
        (L.fn.tan_ne _ H1); have hz2 : c ≠ 0 := hn1; have hz3 : I.sin (a + b * x) ≠ 0 :=
        hn6; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m) (r := (P.pow (c * (I.sin
      (a + b * x) * (I.cos (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.cos
      (a + b * x))⁻¹) m * P.pow c m)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) (e := m + -1) (r :=
      P.pow (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) m * (c * (I.sin (a + b * x) * (I.cos
      (a + b * x))⁻¹))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m + -1) (r := (P.pow (c * (I.sin
      (a + b * x) * (I.cos (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.cos
      (a + b * x))⁻¹) m * P.pow c m) * (d * (I.sin (a + b * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m + -1) (r := P.pow (d * (I.cos
      (a + b * x))⁻¹) m * (d * (I.cos (a + b * x))⁻¹)⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift₂ (v := d * (I.cos (a + b * x))⁻¹) (e := m + n) (r := P.pow (d * (I.cos
      (a + b * x))⁻¹) n * P.pow (d * (I.cos (a + b * x))⁻¹) m) 1 1 0 H4 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H3, hp5.1⟩, ⟨(L.fn.csc_of _ hn6), hp1.1⟩, mul_ne_zero (inv_ne_zero ((L.pow_ne H2)))
      (mul_ne_zero ((L.pow_ne hl1)) ((L.pow_ne hc1.1)))⟩, ⟨⟨⟨⟨H1, H2⟩, (L.fn.csc_of _ hn6), hp1.1⟩,
      ⟨H3, hl1⟩, (L.pow_ne hl1)⟩, ⟨fun _ => FnDeriv.tan L.fn H1 rfl, fun _ => FnDeriv.csc L.fn
      (L.fn.csc_of _ hn6) rfl⟩, fun _ => FnDeriv.sec L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hsd1 := S.scale (c) (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) _ Ho1 hn1 H2
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H2
  have hx2 : P.pow (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow c m ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (d * (I.cos (a + b * x))⁻¹) m ≠ 0 := (L.pow_ne hl1)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (d * X1⁻¹) n = X4 at *
  generalize P.pow (d * X1⁻¹) m = X5 at *
  generalize P.pow c m = X6 at *
  generalize X6 = X7 at *
  field_simp
  ring

theorem rule3_nondegenerate_v2fractional_real : CRule.HoldsFX rule3_nondegenerate.heads
    rule3_nondegenerate .real :=
  ⟨by
      simp [Supported, rule3_nondegenerate.heads, rule3.heads],
        fun E _ => rule3_nondegenerate_reduction (Laws.realWith E) (.realWith E)
        (MonomialLaws.realWith E)⟩

def rule4_nondegenerate : CRule := { rule4 with
  id := rule4.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "m")) (.nint (.var "n")), .or (.int (.var "m")) (.gt (.var "c")
      (.int 0))] }

noncomputable def rule4_nondegenerate.heads : List OSR.HeadSem := rule4.heads

theorem rule4_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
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
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hl1 : P.powDefined (d * (I.sin (a + b * x))⁻¹) m := Mo.lift L.pow H4 Ho1
  have hx1 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ H3)
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show d * (I.sin (a + b * x))⁻¹ = d * (1 / I.sin (a + b * x)) by
        (generalize I.sin (a + b * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hm1 : PowerIs P (d * (I.sin (a + b * x))⁻¹) m (P.pow (d * (I.sin (a + b * x))⁻¹) m) :=
      (PowerIs.of hl1).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.sin (a + b * x) ≠ 0 :=
        (L.fn.csc_ne _ H3); first | ring1 | (field_simp <;> ring))
  have hx2 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H1)
  have hn3 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹) = c * (I.sin (a + b * x) / I.cos
        (a + b * x)) by
        (generalize I.sin (a + b * x) = X2 at *; generalize I.cos
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn4 : 1 / c ≠ 0 := by
    rw [show 1 / c = (1) / (c) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn3)
  have hc1 : PowerIs P (1 / c) m _ := Mo.const Ho2 (1 / c) hn4 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm2 : PowerIs P (d * (I.cos (a + b * x))⁻¹) m (P.pow (c * (I.sin (a + b * x) * (I.cos
      (a + b * x))⁻¹)) m * (P.pow (d * (I.sin (a + b * x))⁻¹) m * P.pow (1 / c) m)) := (Mo.mul
      (PowerIs.of H2) (Mo.mul (PowerIs.of hm1.1) hc1)).congr (by
      have hz0 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ H3); have hz1 : d ≠ 0 :=
        hn1; have hz2 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H1); have hz3 : c ≠ 0 :=
        hn3; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m) (r := P.pow (c * (I.sin
      (a + b * x) * (I.cos (a + b * x))⁻¹)) m * (P.pow (d * (I.sin (a + b * x))⁻¹) m * P.pow
      (1 / c) m)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) (e := m + -1) (r :=
      P.pow (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) m * (c * (I.sin (a + b * x) * (I.cos
      (a + b * x))⁻¹))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m + -1) (r := P.pow (d * (I.sin
      (a + b * x))⁻¹) m * (d * (I.sin (a + b * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m + -1) (r := P.pow (c * (I.sin
      (a + b * x) * (I.cos (a + b * x))⁻¹)) m * (P.pow (d * (I.sin (a + b * x))⁻¹) m * P.pow
      (1 / c) m) * (d * (I.cos (a + b * x))⁻¹)⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift₂ (v := d * (I.sin (a + b * x))⁻¹) (e := m + -1 * n) (r := P.pow (d * (I.sin
      (a + b * x))⁻¹) m * (P.pow (d * (I.sin (a + b * x))⁻¹) n)⁻¹) 1 (-1) 0 hm1.1 H4
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨(L.fn.sec_of _ (L.fn.tan_ne _ H1)), hp1.1⟩, ⟨H3, hp5.1⟩, mul_ne_zero ((L.pow_ne hl1))
      (inv_ne_zero ((L.pow_ne H4)))⟩, ⟨⟨⟨⟨H1, H2⟩, H3, hm1.1⟩, ⟨(L.fn.sec_of _ (L.fn.tan_ne _ H1)),
      hp1.1⟩, mul_ne_zero ((L.pow_ne H2)) (mul_ne_zero ((L.pow_ne hl1)) ((L.pow_ne hc1.1)))⟩,
      ⟨fun _ => FnDeriv.tan L.fn H1 rfl, fun _ => FnDeriv.csc L.fn H3 rfl⟩,
      fun _ => FnDeriv.sec L.fn (L.fn.sec_of _ (L.fn.tan_ne _ H1)) rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerIs P (1 / c) m _ := Mo.const Ho2 (1 / c) hn4 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm3 : PowerIs P (1 / c) m (P.pow (1 / c) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn3; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := 1 / c) (e := m) (r := P.pow (1 / c) m) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx3 : P.pow (1 / c) m ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx5 : P.pow (d * (I.sin (a + b * x))⁻¹) m ≠ 0 := (L.pow_ne hl1)
  have hx6 : P.pow (d * (I.sin (a + b * x))⁻¹) n ≠ 0 := (L.pow_ne H4)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (d * X2⁻¹) n = X4 at *
  generalize P.pow (d * X2⁻¹) m = X5 at *
  generalize P.pow (1 / c) m = X6 at *
  field_simp
  ring

theorem rule4_nondegenerate_v2fractional_real : CRule.HoldsFX rule4_nondegenerate.heads
    rule4_nondegenerate .real :=
  ⟨by
      simp [Supported, rule4_nondegenerate.heads, rule4.heads],
        fun E _ => rule4_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)⟩

def rule5_nondegenerate : CRule := { rule5 with
  id := rule5.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "m")) (.nint (.var "n")), .or (.int (.var "m")) (.gt (.var "c")
      (.int 0))] }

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
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hl1 : P.powDefined (d * (I.cos (a + b * x))⁻¹) m := Mo.lift L.pow H4 Ho1
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ H3)
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show d * (I.cos (a + b * x))⁻¹ = d * (1 / I.cos (a + b * x)) by
        (generalize I.cos (a + b * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hm1 : PowerIs P (d * (I.cos (a + b * x))⁻¹) m (P.pow (d * (I.cos (a + b * x))⁻¹) m) :=
      (PowerIs.of hl1).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.cos (a + b * x) ≠ 0 :=
        (L.fn.sec_ne _ H3); first | ring1 | (field_simp <;> ring))
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H1)
  have hn3 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹) = c * (I.cos (a + b * x) / I.sin
        (a + b * x)) by
        (generalize I.cos (a + b * x) = X2 at *; generalize I.sin
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn4 : 1 / c ≠ 0 := by
    rw [show 1 / c = (1) / (c) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn3)
  have hc1 : PowerIs P (1 / c) m _ := Mo.const Ho2 (1 / c) hn4 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm2 : PowerIs P (d * (I.sin (a + b * x))⁻¹) m (P.pow (c * (I.cos (a + b * x) * (I.sin
      (a + b * x))⁻¹)) m * (P.pow (d * (I.cos (a + b * x))⁻¹) m * P.pow (1 / c) m)) := (Mo.mul
      (PowerIs.of H2) (Mo.mul (PowerIs.of hm1.1) hc1)).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.cos (a + b * x) ≠ 0 :=
        (L.fn.sec_ne _ H3); have hz2 : c ≠ 0 := hn3; have hz3 : I.sin (a + b * x) ≠ 0 :=
        (L.fn.cot_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m) (r := P.pow (c * (I.cos
      (a + b * x) * (I.sin (a + b * x))⁻¹)) m * (P.pow (d * (I.cos (a + b * x))⁻¹) m * P.pow
      (1 / c) m)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) (e := m + -1) (r :=
      P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m * (c * (I.cos (a + b * x) * (I.sin
      (a + b * x))⁻¹))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m + -1) (r := P.pow (d * (I.cos
      (a + b * x))⁻¹) m * (d * (I.cos (a + b * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m + -1) (r := P.pow (c * (I.cos
      (a + b * x) * (I.sin (a + b * x))⁻¹)) m * (P.pow (d * (I.cos (a + b * x))⁻¹) m * P.pow
      (1 / c) m) * (d * (I.sin (a + b * x))⁻¹)⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift₂ (v := d * (I.cos (a + b * x))⁻¹) (e := m + -1 * n) (r := P.pow (d * (I.cos
      (a + b * x))⁻¹) m * (P.pow (d * (I.cos (a + b * x))⁻¹) n)⁻¹) 1 (-1) 0 hm1.1 H4
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨(L.fn.csc_of _ (L.fn.cot_ne _ H1)), hp1.1⟩, ⟨H3, hp5.1⟩, mul_ne_zero ((L.pow_ne hl1))
      (inv_ne_zero ((L.pow_ne H4)))⟩, ⟨⟨⟨⟨H1, H2⟩, H3, hm1.1⟩, ⟨(L.fn.csc_of _ (L.fn.cot_ne _ H1)),
      hp1.1⟩, mul_ne_zero ((L.pow_ne H2)) (mul_ne_zero ((L.pow_ne hl1)) ((L.pow_ne hc1.1)))⟩,
      ⟨fun _ => FnDeriv.cot L.fn H1 rfl, fun _ => FnDeriv.sec L.fn H3 rfl⟩,
      fun _ => FnDeriv.csc L.fn (L.fn.csc_of _ (L.fn.cot_ne _ H1)) rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerIs P (1 / c) m _ := Mo.const Ho2 (1 / c) hn4 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm3 : PowerIs P (1 / c) m (P.pow (1 / c) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn3; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := 1 / c) (e := m) (r := P.pow (1 / c) m) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx3 : P.pow (1 / c) m ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx5 : P.pow (d * (I.cos (a + b * x))⁻¹) m ≠ 0 := (L.pow_ne hl1)
  have hx6 : P.pow (d * (I.cos (a + b * x))⁻¹) n ≠ 0 := (L.pow_ne H4)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (d * X2⁻¹) n = X4 at *
  generalize P.pow (d * X2⁻¹) m = X5 at *
  generalize P.pow (1 / c) m = X6 at *
  field_simp
  ring

theorem rule5_nondegenerate_v2fractional_real : CRule.HoldsFX rule5_nondegenerate.heads
    rule5_nondegenerate .real :=
  ⟨by
      simp [Supported, rule5_nondegenerate.heads, rule5.heads],
        fun E _ => rule5_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)⟩

def rule6_nondegenerate : CRule := { rule6 with
  id := rule6.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0)), .or (.int (.var "m")) (.nint
      (.var "n"))] }

noncomputable def rule6_nondegenerate.heads : List OSR.HeadSem := rule6.heads

theorem rule6_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (S : ScaleLaws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
        rule6_nondegenerate.result rule6_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule6_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule6_nondegenerate, rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hl1 : P.powDefined (d * (I.sin (a + b * x))⁻¹) m := Mo.lift L.pow H4 Ho2
  have hx1 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H1)
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹) = c * (I.cos (a + b * x) / I.sin
        (a + b * x)) by
        (generalize I.cos (a + b * x) = X2 at *; generalize I.sin
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hc1 : PowerIs P (c) m _ := Mo.const Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show d * (I.sin (a + b * x))⁻¹ = d * (1 / I.sin (a + b * x)) by
        (generalize I.sin (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹) = I.cos (a + b * x) * (c / I.sin
        (a + b * x)) by
        (generalize I.cos (a + b * x) = X2 at *; generalize I.sin
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hm1 : PowerIs P (d * (I.cos (a + b * x))⁻¹) m ((P.pow (c * (I.cos (a + b * x) * (I.sin
      (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.sin (a + b * x))⁻¹) m * P.pow c m)) := (Mo.mul (Mo.inv
      (PowerIs.of H2)) (Mo.mul (PowerIs.of hl1) hc1)).congr (by
      have hz0 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H1); have hz1 : d ≠ 0 :=
        hn3; have hz2 : I.cos (a + b * x) ≠ 0 := hn5; have hz3 : c ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m) (r := (P.pow (c * (I.cos
      (a + b * x) * (I.sin (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.sin
      (a + b * x))⁻¹) m * P.pow c m)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) (e := m + -1) (r :=
      P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m * (c * (I.cos (a + b * x) * (I.sin
      (a + b * x))⁻¹))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m + -1) (r := (P.pow (c * (I.cos
      (a + b * x) * (I.sin (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.sin
      (a + b * x))⁻¹) m * P.pow c m) * (d * (I.cos (a + b * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m + -1) (r := P.pow (d * (I.sin
      (a + b * x))⁻¹) m * (d * (I.sin (a + b * x))⁻¹)⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift₂ (v := d * (I.sin (a + b * x))⁻¹) (e := m + n) (r := P.pow (d * (I.sin
      (a + b * x))⁻¹) n * P.pow (d * (I.sin (a + b * x))⁻¹) m) 1 1 0 H4 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H3, hp5.1⟩, ⟨(L.fn.sec_of _ hn5), hp1.1⟩, mul_ne_zero (inv_ne_zero ((L.pow_ne H2)))
      (mul_ne_zero ((L.pow_ne hl1)) ((L.pow_ne hc1.1)))⟩, ⟨⟨⟨⟨H1, H2⟩, (L.fn.sec_of _ hn5), hp1.1⟩,
      ⟨H3, hl1⟩, (L.pow_ne hl1)⟩, ⟨fun _ => FnDeriv.cot L.fn H1 rfl, fun _ => FnDeriv.sec L.fn
      (L.fn.sec_of _ hn5) rfl⟩, fun _ => FnDeriv.csc L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hsd1 := S.scale (c) (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) _ Ho1 hn1 H2
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H2
  have hx2 : P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow c m ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (d * (I.sin (a + b * x))⁻¹) m ≠ 0 := (L.pow_ne hl1)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (d * X1⁻¹) n = X4 at *
  generalize P.pow (d * X1⁻¹) m = X5 at *
  generalize P.pow c m = X6 at *
  generalize X6 = X7 at *
  field_simp
  ring

theorem rule6_nondegenerate_v2fractional_real : CRule.HoldsFX rule6_nondegenerate.heads
    rule6_nondegenerate .real :=
  ⟨by
      simp [Supported, rule6_nondegenerate.heads, rule6.heads],
        fun E _ => rule6_nondegenerate_reduction (Laws.realWith E) (.realWith E)
        (MonomialLaws.realWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_reduction [CharZero 𝕜] (L : Laws I P) :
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
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .sec (a + b * x)) (e := n + -1 * 1) (r := P.pow (c * I.fn .sec
      (a + b * x)) n * (c * I.fn .sec (a + b * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  refine eq_of_relation (-(P.pow (c * I.fn .sec (a + b * x)) n * B * u)) (L.fn.cos_sec
      (a + b * x)) ?_
  have hx1 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.cos (a + b * x) = X3 at *
  field_simp
  ring

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_reduction (Laws.realWith E)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_reduction (Laws.complexWith E)⟩

theorem rule12_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.reduction (derivative% rule12) rfl (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .csc (a + b * x)) (e := n + -1 * 1) (r := P.pow (c * I.fn .csc
      (a + b * x)) n * (c * I.fn .csc (a + b * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  refine eq_of_relation (-(P.pow (c * I.fn .csc (a + b * x)) n * B * u)) (L.fn.sin_csc
      (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.sin (a + b * x) = X3 at *
  field_simp
  ring

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_reduction (Laws.realWith E)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_reduction (Laws.complexWith E)⟩

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B,
      env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .sec (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.fn .sec
      (a + b * x)) n * ((c * I.fn .sec (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6, H6⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (c * I.fn .sec (a + b * x)) n * u * (B * I.fn .sec
      (a + b * x) + C * I.cos (a + b * x) * I.fn .sec (a + b * x) + C))) / I.fn .sec (a + b * x))
      (L.fn.cos_sec (a + b * x)) ?_
  have hx1 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.cos (a + b * x) = X3 at *
  field_simp
  ring

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ => rule15_reduction (Laws.realWith E)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads], fun E _ => rule15_reduction (Laws.complexWith E)⟩

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.reduction (derivative% rule16) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B,
      env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .csc (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.fn .csc
      (a + b * x)) n * ((c * I.fn .csc (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6, H6⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (c * I.fn .csc (a + b * x)) n * u * (B * I.fn .csc
      (a + b * x) + C * I.fn .csc (a + b * x) * I.sin (a + b * x) + C))) / I.fn .csc (a + b * x))
      (L.fn.sin_csc (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.sin (a + b * x) = X3 at *
  field_simp
  ring

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads], fun E _ => rule16_reduction (Laws.realWith E)⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads], fun E _ => rule16_reduction (Laws.complexWith E)⟩

theorem rule17_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.reduction (derivative% rule17) rfl (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .sec (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.fn .sec
      (a + b * x)) n * ((c * I.fn .sec (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (c * I.fn .sec (a + b * x)) n * C * u * (I.cos
      (a + b * x) * I.fn .sec (a + b * x) + 1))) / I.fn .sec (a + b * x)) (L.fn.cos_sec
      (a + b * x)) ?_
  have hx1 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.cos (a + b * x) = X3 at *
  field_simp
  ring

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_reduction (Laws.realWith E)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_reduction (Laws.complexWith E)⟩

theorem rule18_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.reduction (derivative% rule18) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .csc (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.fn .csc
      (a + b * x)) n * ((c * I.fn .csc (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (c * I.fn .csc (a + b * x)) n * C * u * (I.fn .csc
      (a + b * x) * I.sin (a + b * x) + 1))) / I.fn .csc (a + b * x)) (L.fn.sin_csc (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.sin (a + b * x) = X3 at *
  field_simp
  ring

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_reduction (Laws.realWith E)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_reduction (Laws.complexWith E)⟩

theorem rule23_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.reduction (derivative% rule23) rfl (by decide) fun env hc x hF => ?_
  simp only [rule23, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "a" = a, env "b" = b, env "n" = n, env "B" = B, env "n1" = n1,
      env "C" = C, env "n2" = n2 at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨rfl, rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := I.fn .sec (a + b * x)) (e := n + 1) (r := P.pow (I.fn .sec
      (a + b * x)) n * I.fn .sec (a + b * x)) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.fn .sec (a + b * x)) (e := n + 2) (r := P.pow (I.fn .sec
      (a + b * x)) n * I.fn .sec (a + b * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H12, H9⟩, H12, H12⟩, ?_⟩
  ring

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun E _ => rule23_reduction (Laws.realWith E)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads], fun E _ => rule23_reduction (Laws.complexWith E)⟩

theorem rule24_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  refine L.reduction (derivative% rule24) rfl (by decide) fun env hc x hF => ?_
  simp only [rule24, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "a" = a, env "b" = b, env "n" = n, env "B" = B, env "n1" = n1,
      env "C" = C, env "n2" = n2 at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨rfl, rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := I.fn .csc (a + b * x)) (e := n + 1) (r := P.pow (I.fn .csc
      (a + b * x)) n * I.fn .csc (a + b * x)) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.fn .csc (a + b * x)) (e := n + 2) (r := P.pow (I.fn .csc
      (a + b * x)) n * I.fn .csc (a + b * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H12, H9⟩, H12, H12⟩, ?_⟩
  ring

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads], fun E _ => rule24_reduction (Laws.realWith E)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads], fun E _ => rule24_reduction (Laws.complexWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule13_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rule13.body)
      rule13.result rule13.integrals := by
  refine L.reduction (derivative% rule13) rfl (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨(L.fn.sec_of _ hF), (L.fn.sec_of _ hF), inv_ne_zero (hF)⟩, ?_⟩
  generalize I.cos (a + b * x) = X1 at *
  field_simp
  ring

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by
      simp [Supported, rule13.heads], fun E _ => ⟨excludedIsolatedF_cos (FunCalc.realWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule13_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by
      simp [Supported, rule13.heads], fun E _ => ⟨excludedIsolatedF_cos (FunCalc.complexWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule13_reduction (Laws.complexWith E)).away_one _)⟩⟩

theorem rule14_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rule14.body)
      rule14.result rule14.integrals := by
  refine L.reduction (derivative% rule14) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨(L.fn.csc_of _ hF), (L.fn.csc_of _ hF), inv_ne_zero (hF)⟩, ?_⟩
  generalize I.sin (a + b * x) = X1 at *
  field_simp
  ring

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by
      simp [Supported, rule14.heads], fun E _ => ⟨excludedIsolatedF_sin (FunCalc.realWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule14_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by
      simp [Supported, rule14.heads], fun E _ => ⟨excludedIsolatedF_sin (FunCalc.complexWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule14_reduction (Laws.complexWith E)).away_one _)⟩⟩

theorem rule19_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rule19.body)
      rule19.result rule19.integrals := by
  refine L.reduction (derivative% rule19) rfl (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨⟨(L.fn.sec_of _ hF), (L.fn.sec_of _ hF)⟩, (L.fn.sec_of _ hF), pow_ne_zero _ (inv_ne_zero
      (hF))⟩, ?_⟩
  generalize I.cos (a + b * x) = X1 at *
  field_simp
  ring

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by
      simp [Supported, rule19.heads], fun E _ => ⟨excludedIsolatedF_cos (FunCalc.realWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rule19_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by
      simp [Supported, rule19.heads], fun E _ => ⟨excludedIsolatedF_cos (FunCalc.complexWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rule19_reduction (Laws.complexWith E)).away_one _)⟩⟩

theorem rule20_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rule20.body)
      rule20.result rule20.integrals := by
  refine L.reduction (derivative% rule20) rfl (by decide) fun env hc x hF => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨⟨(L.fn.csc_of _ hF), (L.fn.csc_of _ hF)⟩, (L.fn.csc_of _ hF), pow_ne_zero _ (inv_ne_zero
      (hF))⟩, ?_⟩
  generalize I.sin (a + b * x) = X1 at *
  field_simp
  ring

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by
      simp [Supported, rule20.heads], fun E _ => ⟨excludedIsolatedF_sin (FunCalc.realWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rule20_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by
      simp [Supported, rule20.heads], fun E _ => ⟨excludedIsolatedF_sin (FunCalc.complexWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rule20_reduction (Laws.complexWith E)).away_one _)⟩⟩

theorem rule21_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rule21.body)
      rule21.result rule21.integrals := by
  refine L.reduction (derivative% rule21) rfl (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨(L.fn.sec_of _ hF), (L.fn.sec_of _ hF), pow_ne_zero _ (inv_ne_zero (hF))⟩, ?_⟩
  generalize I.cos (a + b * x) = X1 at *
  field_simp
  ring

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by
      simp [Supported, rule21.heads], fun E _ => ⟨excludedIsolatedF_cos (FunCalc.realWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule21_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by
      simp [Supported, rule21.heads], fun E _ => ⟨excludedIsolatedF_cos (FunCalc.complexWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule21_reduction (Laws.complexWith E)).away_one _)⟩⟩

theorem rule22_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rule22.body)
      rule22.result rule22.integrals := by
  refine L.reduction (derivative% rule22) rfl (by decide) fun env hc x hF => ?_
  simp only [rule22, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨(L.fn.csc_of _ hF), (L.fn.csc_of _ hF), pow_ne_zero _ (inv_ne_zero (hF))⟩, ?_⟩
  generalize I.sin (a + b * x) = X1 at *
  field_simp
  ring

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by
      simp [Supported, rule22.heads], fun E _ => ⟨excludedIsolatedF_sin (FunCalc.realWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule22_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by
      simp [Supported, rule22.heads], fun E _ => ⟨excludedIsolatedF_sin (FunCalc.complexWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule22_reduction (Laws.complexWith E)).away_one _)⟩⟩

end

end OSR.Rubi.S4_7_3
