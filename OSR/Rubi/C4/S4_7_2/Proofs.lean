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

end OSR.Rubi.S4_7_2
