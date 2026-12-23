module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_12.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_12

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule75_v2fractional_real : CRule.HoldsFX rule75.heads rule75 .real :=
  ⟨by simp [Supported, rule75.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule75_v2fractional_complex : CRule.HoldsFX rule75.heads rule75 .complex :=
  ⟨by simp [Supported, rule75.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule76_v2fractional_real : CRule.HoldsFX rule76.heads rule76 .real :=
  ⟨by simp [Supported, rule76.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule76_v2fractional_complex : CRule.HoldsFX rule76.heads rule76 .complex :=
  ⟨by simp [Supported, rule76.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule68_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule68.conditions rule68.body rule68.result rule68.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule68)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule68, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp1 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn3 : 1 / e ≠ 0 := by
    rw [show 1 / e = (1) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hc1 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerIs P (x) (m + -1 * (k1 : 𝕜)) (P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜))) := (Mo.mul hp2 hc1).congr (by
      have hz0 : x ≠ 0 := (L.pow.ne_zero _ _ H2); have hz1 : e ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : e ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : x ^ (-k1 - 1) = (x ^ k1)⁻¹ * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1)
      (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (e * x) ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m *
      ((e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜)) * x⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp6 := L.shift (v := x) (e := m) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜)) * x ^ k1) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp6.1, H2, H3⟩, ⟨⟨hp1.1, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H1))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H2)))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm2 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) (P.pow (1 / e) (m + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : e ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / e) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (1 / e) (m + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / e) (m + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (e * x) m ≠ 0 := (L.pow_ne H1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H2))
  have hx5 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (1 / e) (m + -1 * (k1 : 𝕜)) = X5 at *
  generalize I.cos (c + d * X2) = X6 at *
  generalize P.pow (a + b * X6) p = X7 at *
  field_simp
  ring

theorem rule68_v2fractional_real : CRule.HoldsFX rule68.heads rule68 .real :=
  ⟨by
      simp [Supported, rule68.heads], fun E _ => rule68_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

theorem rule71_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule71.conditions rule71.body rule71.result rule71.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule71)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule71, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp1 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn3 : 1 / e ≠ 0 := by
    rw [show 1 / e = (1) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hc1 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerIs P (x) (m + -1 * (k1 : 𝕜)) (P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜))) := (Mo.mul hp2 hc1).congr (by
      have hz0 : x ≠ 0 := (L.pow.ne_zero _ _ H2); have hz1 : e ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : e ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : x ^ (-k1 - 1) = (x ^ k1)⁻¹ * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1)
      (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (e * x) ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m *
      ((e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜)) * x⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp6 := L.shift (v := x) (e := m) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜)) * x ^ k1) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp6.1, H2, H3⟩, ⟨⟨hp1.1, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H1))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H2)))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm2 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) (P.pow (1 / e) (m + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : e ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / e) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (1 / e) (m + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / e) (m + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (e * x) m ≠ 0 := (L.pow_ne H1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H2))
  have hx5 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (1 / e) (m + -1 * (k1 : 𝕜)) = X5 at *
  generalize I.sin (c + d * X2) = X6 at *
  generalize P.pow (a + b * X6) p = X7 at *
  field_simp
  ring

theorem rule71_v2fractional_real : CRule.HoldsFX rule71.heads rule71 .real :=
  ⟨by
      simp [Supported, rule71.heads], fun E _ => rule71_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

theorem rule72_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule72.conditions rule72.body rule72.result rule72.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule72)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule72, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp1 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn3 : 1 / e ≠ 0 := by
    rw [show 1 / e = (1) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hc1 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerIs P (x) (m + -1 * (k1 : 𝕜)) (P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜))) := (Mo.mul hp2 hc1).congr (by
      have hz0 : x ≠ 0 := (L.pow.ne_zero _ _ H2); have hz1 : e ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : e ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : x ^ (-k1 - 1) = (x ^ k1)⁻¹ * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1)
      (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (e * x) ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m *
      ((e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜)) * x⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp6 := L.shift (v := x) (e := m) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜)) * x ^ k1) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp6.1, H2, H3⟩, ⟨⟨hp1.1, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H1))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H2)))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm2 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) (P.pow (1 / e) (m + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : e ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / e) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (1 / e) (m + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / e) (m + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (e * x) m ≠ 0 := (L.pow_ne H1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H2))
  have hx5 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (1 / e) (m + -1 * (k1 : 𝕜)) = X5 at *
  generalize I.cos (c + d * X2) = X6 at *
  generalize P.pow (a + b * X6) p = X7 at *
  field_simp
  ring

theorem rule72_v2fractional_real : CRule.HoldsFX rule72.heads rule72 .real :=
  ⟨by
      simp [Supported, rule72.heads], fun E _ => rule72_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule73_reduction [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule73.imaginaryVar "ι").conditions (rule73.imaginaryVar "ι").body (rule73.imaginaryVar "ι").result (rule73.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule73.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule73, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H5, H6⟩ := hF
  refine ⟨⟨⟨H5, H6⟩, H5, H6⟩, ?_⟩
  refine eq_of_relation ((P.pow (e * x) m * ι) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  refine eq_of_relation ((-(P.pow (e * x) m * ι)) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  refine eq_of_relation (-(P.pow (e * x) m * I.sin (c + d * P.pow x n))) hq1 ?_
  ring

theorem rule73_v2fractional_complex : CRule.HoldsFX rule73.heads rule73 .complex :=
  ⟨by simp [Supported, rule73.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule73.heads]) rule73 (by decide) (by decide)
      (rule73_reduction (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule74_reduction [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule74.imaginaryVar "ι").conditions (rule74.imaginaryVar "ι").body (rule74.imaginaryVar "ι").result (rule74.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule74.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule74, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H5, H6⟩ := hF
  refine ⟨⟨⟨H5, H6⟩, H5, H6⟩, ?_⟩
  refine eq_of_relation ((P.pow (e * x) m) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  refine eq_of_relation ((P.pow (e * x) m) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  ring

theorem rule74_v2fractional_complex : CRule.HoldsFX rule74.heads rule74 .complex :=
  ⟨by simp [Supported, rule74.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule74.heads]) rule74 (by decide) (by decide)
      (rule74_reduction (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end

end OSR.Rubi.S4_1_12
