module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_0_2.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_0_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule15)) rfl
      (by decide) fun env hc x hF _ => ?_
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
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.cos (e + f * x) * h)
  have hz1 : a ^ (-k1) = (a ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.cos (e + f * x) ^ (-k1) = (I.cos (e + f * x) ^ k1)⁻¹ := zpow_shift (n := k1)
      (L.fn.tan_ne _ H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (a * I.cos (e + f * x)) ^ (-k1) = (a ^ k1)⁻¹ * (I.cos (e + f * x) ^ k1)⁻¹ := by
    rw [show a * I.cos (e + f * x) = a * I.cos (e + f * x) by ring, mul_zpow, hz1, hz2]
  have hp1 := L.shift (v := a * I.cos (e + f * x)) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (a * I.cos
      (e + f * x)) m * ((a ^ k1)⁻¹ * (I.cos (e + f * x) ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hm1 : PowerIs P ((I.cos (e + f * x))⁻¹ * a⁻¹) (m + -1 * (k1 : 𝕜)) ((P.pow (a * I.cos
      (e + f * x)) m * ((a ^ k1)⁻¹ * (I.cos (e + f * x) ^ k1)⁻¹))⁻¹) := (Mo.inv hp1).congr
      (by
      have hz0 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H2); have hz1 : a ≠ 0 :=
        hn1; first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := (I.cos (e + f * x))⁻¹ * a⁻¹) (e := m + -1 * (k1 : 𝕜)) (r := (P.pow
      (a * I.cos (e + f * x)) m * ((a ^ k1)⁻¹ * (I.cos (e + f * x) ^ k1)⁻¹))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : a ^ (-k1 - 1) = (a ^ k1)⁻¹ * a⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : I.cos (e + f * x) ^ (-k1 - 1) = (I.cos (e + f * x) ^ k1)⁻¹ * (I.cos (e + f * x))⁻¹ :=
      zpow_shift (n := k1) (L.fn.tan_ne _ H2) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a * I.cos (e + f * x)) ^ (-k1 - 1) = (a ^ k1)⁻¹ * a⁻¹ * ((I.cos (e + f * x) ^ k1)⁻¹ *
      (I.cos (e + f * x))⁻¹) := by
    rw [show a * I.cos (e + f * x) = a * I.cos (e + f * x) by ring, mul_zpow, hz3, hz4]
  have hp3 := L.shift (v := a * I.cos (e + f * x)) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (a * I.cos (e + f * x)) m * ((a ^ k1)⁻¹ * a⁻¹ * ((I.cos (e + f * x) ^ k1)⁻¹ * (I.cos
      (e + f * x))⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := (I.cos (e + f * x))⁻¹ * a⁻¹) (e := m + -1 * (k1 : 𝕜) + -1) (r := (P.pow
      (a * I.cos (e + f * x)) m * ((a ^ k1)⁻¹ * (I.cos (e + f * x) ^ k1)⁻¹))⁻¹ * ((I.cos
      (e + f * x))⁻¹ * a⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H2)
  have hb3 : ((I.cos (e + f * x))⁻¹ * a⁻¹) ^ k1 = (a ^ k1)⁻¹ * (I.cos (e + f * x) ^ k1)⁻¹ := by
    rw [show (I.cos (e + f * x))⁻¹ * a⁻¹ = a ^ (-1 : ℤ) * I.cos (e + f * x) ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul a,
          ← zpow_mul (I.cos (e + f * x)), show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2]
  have hp5 := L.shift (v := (I.cos (e + f * x))⁻¹ * a⁻¹) (e := m) (r := (P.pow (a * I.cos
      (e + f * x)) m * ((a ^ k1)⁻¹ * (I.cos (e + f * x) ^ k1)⁻¹))⁻¹ * ((a ^ k1)⁻¹ * (I.cos
      (e + f * x) ^ k1)⁻¹)) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H2, H3⟩, ⟨⟨(L.fn.sec_of _ (L.fn.tan_ne _ H2)), hn1⟩, hp5.1⟩, mul_ne_zero (inv_ne_zero
      (mul_ne_zero ((L.pow_ne H1)) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero
      ((zpow_ne_zero k1 (L.fn.tan_ne _ H2))))))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1)))
      (inv_ne_zero ((zpow_ne_zero k1 (L.fn.tan_ne _ H2)))))⟩, ⟨⟨hp1.1, ⟨(L.fn.sec_of _
      (L.fn.tan_ne _ H2)), hn1⟩, hp2.1⟩, fun _ => FnDeriv.sec L.fn (L.fn.sec_of _
      (L.fn.tan_ne _ H2)) rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (a * I.cos (e + f * x)) m ≠ 0 := (L.pow_ne H1)
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.tan_ne _ H2))
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (a * X1) m = X3 at *
  generalize P.pow (b * (X2 * X1⁻¹)) n = X4 at *
  generalize a ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  field_simp
  ring

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by
      simp [Supported, rule15.heads], fun E _ => rule15_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

theorem rule31_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule31)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show a * (I.sin (e + f * x))⁻¹ = a * (1 / I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : a ^ (-k1) = (a ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (a * (I.sin (e + f * x))⁻¹) ^ (-k1) = (a ^ k1)⁻¹ * I.sin (e + f * x) ^ k1 := by
    rw [show a * (I.sin (e + f * x))⁻¹ = a * I.sin (e + f * x) ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring, hz1]
  have hp1 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (a *
      (I.sin (e + f * x))⁻¹) m * ((a ^ k1)⁻¹ * I.sin (e + f * x) ^ k1)) 1 (-k1) H2 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hm1 : PowerIs P (I.sin (e + f * x) * a⁻¹) (m + -1 * (k1 : 𝕜)) ((P.pow (a * (I.sin
      (e + f * x))⁻¹) m * ((a ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹) := (Mo.inv hp1).congr
      (by
      have hz0 : a ≠ 0 := hn1; have hz1 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.csc_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := I.sin (e + f * x) * a⁻¹) (e := m + -1 * (k1 : 𝕜)) (r := (P.pow (a *
      (I.sin (e + f * x))⁻¹) m * ((a ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : a ^ (-k1 - 1) = (a ^ k1)⁻¹ * a⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : I.sin (e + f * x) ^ (k1 + 1) = I.sin (e + f * x) ^ k1 * I.sin (e + f * x) :=
      zpow_shift (n := k1) (L.fn.csc_ne _ H1) 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a * (I.sin (e + f * x))⁻¹) ^ (-k1 - 1) = (a ^ k1)⁻¹ * a⁻¹ * (I.sin
      (e + f * x) ^ k1 * I.sin (e + f * x)) := by
    rw [show a * (I.sin (e + f * x))⁻¹ = a * I.sin (e + f * x) ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1 - 1) = k1 + 1 by ring, hz2, hz3]
  have hp3 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (a * (I.sin (e + f * x))⁻¹) m * ((a ^ k1)⁻¹ * a⁻¹ * (I.sin (e + f * x) ^ k1 * I.sin
      (e + f * x)))) 1 (-k1 - 1) H2 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := I.sin (e + f * x) * a⁻¹) (e := m + -1 * (k1 : 𝕜) + -1) (r := (P.pow
      (a * (I.sin (e + f * x))⁻¹) m * ((a ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * (I.sin
      (e + f * x) * a⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : (I.sin (e + f * x) * a⁻¹) ^ k1 = I.sin (e + f * x) ^ k1 * (a ^ k1)⁻¹ := by
    rw [show I.sin (e + f * x) * a⁻¹ = I.sin (e + f * x) * a ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul a, show
          (-1 : ℤ) * k1 = -k1 by ring, hz1]
  have hp5 := L.shift (v := I.sin (e + f * x) * a⁻¹) (e := m) (r := (P.pow (a * (I.sin
      (e + f * x))⁻¹) m * ((a ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * (I.sin (e + f * x) ^ k1 *
      (a ^ k1)⁻¹)) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H3, H4⟩, ⟨hn1, hp5.1⟩, mul_ne_zero (inv_ne_zero (mul_ne_zero ((L.pow_ne H2))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) ((zpow_ne_zero k1 (L.fn.csc_ne _ H1))))))
      (mul_ne_zero ((zpow_ne_zero k1 (L.fn.csc_ne _ H1))) (inv_ne_zero ((zpow_ne_zero k1 hn1))))⟩,
      ⟨⟨⟨H1, hp1.1⟩, hn1, hp2.1⟩, fun _ => FnDeriv.csc L.fn H1 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (a * (I.sin (e + f * x))⁻¹) m ≠ 0 := (L.pow_ne H2)
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H1))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (a * X1⁻¹) m = X3 at *
  generalize P.pow (b * (X1 * X2⁻¹)) n = X4 at *
  generalize a ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  field_simp
  ring

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by
      simp [Supported, rule31.heads], fun E _ => rule31_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

end

end OSR.Rubi.S4_1_0_2
