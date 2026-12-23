module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_2.Stated
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule3)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
  obtain ⟨H1, H2⟩ := hF
  have hx1 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H1)
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹) = c * (I.cos (a + b * x) / I.sin
        (a + b * x)) by
        (generalize I.cos (a + b * x) = X2 at *; generalize I.sin
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hc1 : PowerIs P (c ^ 2) m _ := (PowerIs.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hn4 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹) = I.cos (a + b * x) * (c / I.sin
        (a + b * x)) by
        (generalize I.cos (a + b * x) = X2 at *; generalize I.sin
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hm1 : PowerIs P (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) m ((P.pow (c * (I.cos
      (a + b * x) * (I.sin (a + b * x))⁻¹)) m)⁻¹ * P.pow (c ^ 2) m) := (Mo.mul (Mo.inv
      (PowerIs.of H2)) hc1).congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : I.sin (a + b * x) ≠ 0 :=
        (L.fn.cot_ne _ H1); have hz2 : I.cos (a + b * x) ≠ 0 := hn4; first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) (e := m) (r := (P.pow
      (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m)⁻¹ * P.pow (c ^ 2) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) (e := m + -1) (r :=
      P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m * (c * (I.cos (a + b * x) * (I.sin
      (a + b * x))⁻¹))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) (e := m + -1) (r :=
      (P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m)⁻¹ * P.pow (c ^ 2) m * (c * (I.sin
      (a + b * x) * (I.cos (a + b * x))⁻¹))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨(L.fn.tan_of _ hn4), hp1.1⟩, mul_ne_zero (inv_ne_zero ((L.pow_ne H2)))
      ((L.pow_ne hc1.1))⟩, ⟨⟨⟨H1, H2⟩, (L.fn.tan_of _ hn4), hp1.1⟩,
      fun _ => FnDeriv.cot L.fn H1 rfl, fun _ => FnDeriv.tan L.fn (L.fn.tan_of _ hn4) rfl⟩,
      fun ψ => ?_⟩
  have hc2 : PowerIs P (c ^ 2) m _ := (PowerIs.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hm2 : PowerIs P (c ^ 2) m (P.pow (c ^ 2) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := c ^ 2) (e := m) (r := P.pow (c ^ 2) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx2 : P.pow (c ^ 2) m ≠ 0 := (L.pow_ne hc1.1)
  have hx3 : P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (c ^ 2) m = X4 at *
  field_simp
  ring

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by
      simp [Supported, rule3.heads], fun E _ => rule3_reduction (Laws.realWith E)
        (MonomialLaws.realWith E)⟩

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule4)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
  obtain ⟨H1, H2⟩ := hF
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H1)
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹) = c * (I.sin (a + b * x) / I.cos
        (a + b * x)) by
        (generalize I.sin (a + b * x) = X2 at *; generalize I.cos
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hc1 : PowerIs P (c ^ 2) m _ := (PowerIs.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hn4 : I.sin (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹) = I.sin (a + b * x) * (c / I.cos
        (a + b * x)) by
        (generalize I.sin (a + b * x) = X2 at *; generalize I.cos
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hm1 : PowerIs P (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m ((P.pow (c * (I.sin
      (a + b * x) * (I.cos (a + b * x))⁻¹)) m)⁻¹ * P.pow (c ^ 2) m) := (Mo.mul (Mo.inv
      (PowerIs.of H2)) hc1).congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : I.sin (a + b * x) ≠ 0 := hn4; have hz2 : I.cos
        (a + b * x) ≠ 0 := (L.fn.tan_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) (e := m) (r := (P.pow
      (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) m)⁻¹ * P.pow (c ^ 2) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) (e := m + -1) (r :=
      (P.pow (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) m)⁻¹ * P.pow (c ^ 2) m * (c * (I.cos
      (a + b * x) * (I.sin (a + b * x))⁻¹))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) (e := m + -1) (r :=
      P.pow (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) m * (c * (I.sin (a + b * x) * (I.cos
      (a + b * x))⁻¹))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨(L.fn.cot_of _ hn4), hp1.1⟩, mul_ne_zero (inv_ne_zero ((L.pow_ne H2)))
      ((L.pow_ne hc1.1))⟩, ⟨⟨⟨(L.fn.cot_of _ hn4), hp1.1⟩, H1, H2⟩, fun _ => FnDeriv.cot L.fn
      (L.fn.cot_of _ hn4) rfl, fun _ => FnDeriv.tan L.fn H1 rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerIs P (c ^ 2) m _ := (PowerIs.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hm2 : PowerIs P (c ^ 2) m (P.pow (c ^ 2) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := c ^ 2) (e := m) (r := P.pow (c ^ 2) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx2 : P.pow (c ^ 2) m ≠ 0 := (L.pow_ne hc1.1)
  have hx3 : P.pow (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (c ^ 2) m = X4 at *
  field_simp
  ring

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by
      simp [Supported, rule4.heads], fun E _ => rule4_reduction (Laws.realWith E)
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
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .cot (a + b * x) * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by linear_combination I.tan (a + b * x) * h)
  have hn3 : c * d ≠ 0 := by
    rw [show c * d = c * d by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hc1 : PowerIs P (c * d) m _ := Mo.const Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hn5 : I.fn .cot (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2)
      (by linear_combination c * h)
  have hn6 : I.cos (a + b * x) ≠ 0 := L.fn.cos_ne_zero_of_cot hn5
  have hn9 : I.tan (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by linear_combination d * h)
  have hn10 : I.sin (a + b * x) ≠ 0 := L.fn.sin_ne_zero_of_tan hn9
  have hm1 : PowerIs P (d * I.tan (a + b * x)) m ((P.pow (c * I.fn .cot (a + b * x)) m)⁻¹ * P.pow
      (c * d) m) := (Mo.mul (Mo.inv (PowerIs.of H2)) hc1).congr (by
      have hz0 : d ≠ 0 := hn2; have hz1 : I.cos (a + b*x) ≠ 0 := hn6; have hz2 : c ≠ 0 :=
        hn1; have hz3 : I.sin (a + b*x) ≠ 0 := hn10; simp only [L.fn.tan_eq,
        L.fn.cot_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.tan (a + b * x)) (e := m) (r := (P.pow (c * I.fn .cot
      (a + b * x)) m)⁻¹ * P.pow (c * d) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.fn .cot (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .cot
      (a + b * x)) m * (c * I.fn .cot (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.tan (a + b * x)) (e := m + -1) (r := (P.pow (c * I.fn .cot
      (a + b * x)) m)⁻¹ * P.pow (c * d) m * (d * I.tan (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift₂ (v := d * I.tan (a + b * x)) (e := n + -1 * m) (r := P.pow (d * I.tan
      (a + b * x)) n * ((P.pow (c * I.fn .cot (a + b * x)) m)⁻¹ * P.pow (c * d) m)⁻¹) 1
      (-1) 0 H4 hm1.1
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H3, hp4.1⟩, ⟨⟨⟨H1, H2⟩, H3, hp1.1⟩, fun _ => FnDeriv.cot L.fn H1 rfl,
      fun _ => FnDeriv.tan L.fn H3 rfl⟩, fun ψ => ?_⟩
  refine eq_of_relation ((-(P.pow (c * d) m * b * m * ψ * (I.fn .cot (a + b * x) - I.tan
      (a + b * x)))) / I.fn .cot (a + b * x)) (L.fn.cot_tan (a + b * x)) ?_
  have hc2 : PowerIs P (c * d) m _ := Mo.const Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm2 : PowerIs P (c * d) m (P.pow (c * d) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : d ≠ 0 := hn2; first | ring1 | (field_simp <;> ring))
  have hp5 := L.shift (v := c * d) (e := m) (r := P.pow (c * d) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c * I.fn .cot (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx2 : P.pow (c * d) m ≠ 0 := (L.pow_ne hc1.1)
  generalize I.fn .cot (a + b * x) = X1 at *
  generalize I.tan (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (c * d) m = X5 at *
  field_simp
  ring

theorem rule1_nondegenerate_v2fractional_real : CRule.HoldsFX rule1_nondegenerate.heads
    rule1_nondegenerate .real :=
  ⟨by
      simp [Supported, rule1_nondegenerate.heads, rule1.heads],
        fun E _ => rule1_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)⟩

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

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.reduction (derivative% rule5) rfl (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := c * I.tan (a + b * x)) (e := n + -1 * 1) (r := P.pow (c * I.tan
      (a + b * x)) n * (c * I.tan (a + b * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  refine eq_of_relation (-(P.pow (c * I.tan (a + b * x)) n * B * u)) (L.fn.cot_tan (a + b * x)) ?_
  have hn1 : I.tan (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination c * h)
  generalize I.tan (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .cot (a + b * x) = X3 at *
  field_simp
  ring

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_reduction (Laws.realWith E)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_reduction (Laws.complexWith E)⟩

theorem rule6_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.reduction (derivative% rule6) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) (e := n + -1 * 1)
      (r := P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) n * (c * (I.cos (a + b * x) *
      (I.sin (a + b * x))⁻¹))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H8)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H6)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) n = X3 at *
  field_simp
  ring

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_reduction (Laws.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_reduction (Laws.complexWith E)⟩

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rule7.body)
      rule7.result rule7.integrals := by
  refine L.reduction (derivative% rule7) rfl (by decide) fun env hc x hF => ?_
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
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨(L.fn.tan_of _ H4), (L.fn.tan_of _ H4), mul_ne_zero ((L.fn.cot_ne _ H5)) (inv_ne_zero
      (H4))⟩, ?_⟩
  have hx1 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H5)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  field_simp
  ring

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by
      simp [Supported, rule7.heads], fun E _ => ⟨excludedIsolatedF_cos (FunCalc.realWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule7_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by
      simp [Supported, rule7.heads], fun E _ => ⟨excludedIsolatedF_cos (FunCalc.complexWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule7_reduction (Laws.complexWith E)).away_one _)⟩⟩

theorem rule8_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rule8.body)
      rule8.result rule8.integrals := by
  refine L.reduction (derivative% rule8) rfl (by decide) fun env hc x hF => ?_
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
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨(L.fn.cot_of _ H4), (L.fn.cot_of _ H4), mul_ne_zero ((L.fn.tan_ne _ H5)) (inv_ne_zero
      (H4))⟩, ?_⟩
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H5)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  field_simp
  ring

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by
      simp [Supported, rule8.heads], fun E _ => ⟨excludedIsolatedF_sin (FunCalc.realWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule8_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by
      simp [Supported, rule8.heads], fun E _ => ⟨excludedIsolatedF_sin (FunCalc.complexWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule8_reduction (Laws.complexWith E)).away_one _)⟩⟩

theorem rule9_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.reduction (derivative% rule9) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := c * I.tan (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.tan
      (a + b * x)) n * ((c * I.tan (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6, H6⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (c * I.tan (a + b * x)) n * u * (B * I.tan
      (a + b * x) + C * I.fn .cot (a + b * x) * I.tan (a + b * x) + C))) / I.tan (a + b * x))
      (L.fn.cot_tan (a + b * x)) ?_
  have hn1 : I.tan (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination c * h)
  generalize I.tan (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .cot (a + b * x) = X3 at *
  field_simp
  ring

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads], fun E _ => rule9_reduction (Laws.realWith E)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads], fun E _ => rule9_reduction (Laws.complexWith E)⟩

theorem rule10_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.reduction (derivative% rule10) rfl (by decide) fun env hc x hF => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B,
      env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) (e := n + -1 * 2)
      (r := P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) n * ((c * (I.cos (a + b * x) *
      (I.sin (a + b * x))⁻¹)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6, H6⟩, ?_⟩
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H8)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H6)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) n = X3 at *
  field_simp
  ring

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_reduction (Laws.realWith E)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_reduction (Laws.complexWith E)⟩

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
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := c * I.tan (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.tan
      (a + b * x)) n * ((c * I.tan (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (c * I.tan (a + b * x)) n * C * u * (I.fn .cot
      (a + b * x) * I.tan (a + b * x) + 1))) / I.tan (a + b * x)) (L.fn.cot_tan (a + b * x)) ?_
  have hn1 : I.tan (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination c * h)
  generalize I.tan (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .cot (a + b * x) = X3 at *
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
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) (e := n + -1 * 2)
      (r := P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) n * ((c * (I.cos (a + b * x) *
      (I.sin (a + b * x))⁻¹)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H8)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H6)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) n = X3 at *
  field_simp
  ring

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_reduction (Laws.realWith E)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_reduction (Laws.complexWith E)⟩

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
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  refine ⟨⟨⟨(L.fn.tan_of _ H4), (L.fn.tan_of _ H4)⟩, (L.fn.tan_of _ H4), pow_ne_zero _ (mul_ne_zero
      ((L.fn.cot_ne _ H5)) (inv_ne_zero (H4)))⟩, ?_⟩
  have hx1 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H5)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  field_simp
  ring

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by
      simp [Supported, rule13.heads], fun E _ => ⟨excludedIsolatedF_cos (FunCalc.realWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rule13_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by
      simp [Supported, rule13.heads], fun E _ => ⟨excludedIsolatedF_cos (FunCalc.complexWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl)),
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
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  refine ⟨⟨⟨(L.fn.cot_of _ H4), (L.fn.cot_of _ H4)⟩, (L.fn.cot_of _ H4), pow_ne_zero _ (mul_ne_zero
      ((L.fn.tan_ne _ H5)) (inv_ne_zero (H4)))⟩, ?_⟩
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H5)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  field_simp
  ring

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by
      simp [Supported, rule14.heads], fun E _ => ⟨excludedIsolatedF_sin (FunCalc.realWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rule14_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by
      simp [Supported, rule14.heads], fun E _ => ⟨excludedIsolatedF_sin (FunCalc.complexWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rule14_reduction (Laws.complexWith E)).away_one _)⟩⟩

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rule15.body)
      rule15.result rule15.integrals := by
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
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨(L.fn.tan_of _ H4), (L.fn.tan_of _ H4), pow_ne_zero _ (mul_ne_zero ((L.fn.cot_ne _ H5))
      (inv_ne_zero (H4)))⟩, ?_⟩
  have hx1 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H5)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  field_simp
  ring

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by
      simp [Supported, rule15.heads], fun E _ => ⟨excludedIsolatedF_cos (FunCalc.realWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule15_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by
      simp [Supported, rule15.heads], fun E _ => ⟨excludedIsolatedF_cos (FunCalc.complexWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule15_reduction (Laws.complexWith E)).away_one _)⟩⟩

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule16.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rule16.body)
      rule16.result rule16.integrals := by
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
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨(L.fn.cot_of _ H4), (L.fn.cot_of _ H4), pow_ne_zero _ (mul_ne_zero ((L.fn.tan_ne _ H5))
      (inv_ne_zero (H4)))⟩, ?_⟩
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H5)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  field_simp
  ring

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by
      simp [Supported, rule16.heads], fun E _ => ⟨excludedIsolatedF_sin (FunCalc.realWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule16_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by
      simp [Supported, rule16.heads], fun E _ => ⟨excludedIsolatedF_sin (FunCalc.complexWith E)
        (by decide) (by decide)
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rule16_reduction (Laws.complexWith E)).away_one _)⟩⟩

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
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨H4, H4⟩, H4, mul_ne_zero ((L.fn.cot_ne _ H5)) (inv_ne_zero ((L.fn.tan_ne _ H4)))⟩, ?_⟩
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H4)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H5)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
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
  generalize env "A" = A, env "a" = a, env "b" = b, env "n" = n, env "B" = B, env "n1" = n1,
      env "C" = C, env "n2" = n2 at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨rfl, rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := I.tan (a + b * x)) (e := n + 1) (r := P.pow (I.tan
      (a + b * x)) n * I.tan (a + b * x)) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.tan (a + b * x)) (e := n + 2) (r := P.pow (I.tan
      (a + b * x)) n * I.tan (a + b * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H12, H9⟩, H12, H12⟩, ?_⟩
  ring

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_reduction (Laws.realWith E)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_reduction (Laws.complexWith E)⟩

theorem rule19_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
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
  generalize env "A" = A, env "a" = a, env "b" = b, env "n" = n, env "B" = B, env "n1" = n1,
      env "C" = C, env "n2" = n2 at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨rfl, rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := I.fn .cot (a + b * x)) (e := n + 1) (r := P.pow (I.fn .cot
      (a + b * x)) n * I.fn .cot (a + b * x)) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.fn .cot (a + b * x)) (e := n + 2) (r := P.pow (I.fn .cot
      (a + b * x)) n * I.fn .cot (a + b * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H12, H9⟩, H12, H12⟩, ?_⟩
  ring

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_reduction (Laws.realWith E)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_reduction (Laws.complexWith E)⟩

end

end OSR.Rubi.S4_7_2
