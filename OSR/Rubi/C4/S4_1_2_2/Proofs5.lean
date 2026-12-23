module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_2_2.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_2_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule94_v2fractional_real : CRule.HoldsFX rule94.heads rule94 .real :=
  ⟨by simp [Supported, rule94.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule94_v2fractional_complex : CRule.HoldsFX rule94.heads rule94 .complex :=
  ⟨by simp [Supported, rule94.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule67_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule67.conditions rule67.body rule67.result rule67.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule67, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, ⟨k1, rfl⟩, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := I.sin (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, and_true]
  refine ⟨⟨H8, hp1.1, H10⟩, ?_⟩
  ring

theorem rule67_v2fractional_real : CRule.HoldsFX rule67.heads rule67 .real :=
  ⟨by simp [Supported, rule67.heads], fun E _ => rule67_linear (Laws.realWith E)⟩

theorem rule67_v2fractional_complex : CRule.HoldsFX rule67.heads rule67 .complex :=
  ⟨by simp [Supported, rule67.heads], fun E _ => rule67_linear (Laws.complexWith E)⟩

theorem rule82_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule82.conditions rule82.body rule82.result rule82.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule82, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨H1, ⟨k1, rfl⟩, -, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, and_true]
  refine ⟨⟨H10, H11, hp1.1⟩, ?_⟩
  ring

theorem rule82_v2fractional_real : CRule.HoldsFX rule82.heads rule82 .real :=
  ⟨by simp [Supported, rule82.heads], fun E _ => rule82_linear (Laws.realWith E)⟩

theorem rule82_v2fractional_complex : CRule.HoldsFX rule82.heads rule82 .complex :=
  ⟨by simp [Supported, rule82.heads], fun E _ => rule82_linear (Laws.complexWith E)⟩

theorem rule41_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body rule41.result rule41.integrals := by
  refine L.reduction (derivative% rule41) rfl (by decide) fun env hc x hF => ?_
  simp only [rule41, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, and_true]
  refine ⟨⟨H8, H9, hp1.1⟩, ?_⟩
  ring

theorem rule41_fractional_real : rule41.HoldsF .real := rule41_reduction Laws.real

theorem rule41_fractional_complex : rule41.HoldsF .complex := rule41_reduction Laws.complex

theorem rule52_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule52.conditions rule52.body rule52.result rule52.integrals := by
  refine L.reduction (derivative% rule52) rfl (by decide) fun env hc x hF => ?_
  simp only [rule52, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, -, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, and_true]
  refine ⟨⟨H8, H9, hp1.1⟩, ?_⟩
  ring

theorem rule52_fractional_real : rule52.HoldsF .real := rule52_reduction Laws.real

theorem rule52_fractional_complex : rule52.HoldsF .complex := rule52_reduction Laws.complex

theorem rule89_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule89.conditions rule89.body rule89.result rule89.integrals := by
  refine L.reduction (derivative% rule89) rfl (by decide) fun env hc x hF => ?_
  simp only [rule89, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, -, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.int_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, and_true]
  refine ⟨⟨H9, hp1.1, H11⟩, ?_⟩
  ring

theorem rule89_fractional_real : rule89.HoldsF .real := rule89_reduction Laws.real

theorem rule89_fractional_complex : rule89.HoldsF .complex := rule89_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule96_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule96.conditions rule96.body rule96.result rule96.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule96)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule96, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [p] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [p] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4⟩ := hF
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H1)
  have hn1 : g ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show g * (I.cos (e + f * x))⁻¹ = g * (1 / I.cos (e + f * x)) by
        (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : g ^ (2 * k1) = (g ^ k1) ^ 2 := zpow_shift (n := k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := g) (e := 2 * (k1 : 𝕜)) (r := (g ^ k1) ^ 2) (2 * k1) (hn1)
      (by push_cast; ring) (hz1)
  have hz2 : g ^ (-k1) = (g ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (g * (I.cos (e + f * x))⁻¹) ^ (-k1) = (g ^ k1)⁻¹ * I.cos (e + f * x) ^ k1 := by
    rw [show g * (I.cos (e + f * x))⁻¹ = g * I.cos (e + f * x) ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos
          (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring, hz2]
  have hp2 := L.shift (v := g * (I.cos (e + f * x))⁻¹) (e := p + -1 * (k1 : 𝕜)) (r := P.pow (g *
      (I.cos (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.cos (e + f * x) ^ k1)) 1 (-k1) H2 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hc1 : PowerIs P (g ^ 2) (p + -1 * (k1 : 𝕜)) _ := (PowerIs.of (Mo.sq (p + -1 * (k1 : 𝕜))
      (u := g) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm1 : PowerIs P (g * I.cos (e + f * x)) (p + -1 * (k1 : 𝕜)) ((P.pow (g * (I.cos
      (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.cos (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜))) := (Mo.mul (Mo.inv hp2) hc1).congr (by
      have hz0 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H1); have hz1 : g ≠ 0 :=
        hn1; first | ring1 | (field_simp <;> ring))
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * (k1 : 𝕜)) (r := (P.pow (g *
      (I.cos (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.cos (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * (k1 : 𝕜) + -1) (r := (P.pow (g *
      (I.cos (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.cos (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜)) * (g * I.cos (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : g ^ (-k1 - 1) = (g ^ k1)⁻¹ * g⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : I.cos (e + f * x) ^ (k1 + 1) = I.cos (e + f * x) ^ k1 * I.cos (e + f * x) :=
      zpow_shift (n := k1) (L.fn.sec_ne _ H1) 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (g * (I.cos (e + f * x))⁻¹) ^ (-k1 - 1) = (g ^ k1)⁻¹ * g⁻¹ * (I.cos
      (e + f * x) ^ k1 * I.cos (e + f * x)) := by
    rw [show g * (I.cos (e + f * x))⁻¹ = g * I.cos (e + f * x) ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos
          (e + f * x)), show (-1 : ℤ) * (-k1 - 1) = k1 + 1 by ring, hz3, hz4]
  have hp5 := L.shift (v := g * (I.cos (e + f * x))⁻¹) (e := p + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (g * (I.cos (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * g⁻¹ * (I.cos (e + f * x) ^ k1 * I.cos
      (e + f * x)))) 1 (-k1 - 1) H2 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : (g * I.cos (e + f * x)) ^ k1 = I.cos (e + f * x) ^ k1 * g ^ k1 := by
    rw [show g * I.cos (e + f * x) = I.cos (e + f * x) * g by ring, mul_zpow]
  have hp6 := L.shift (v := g * I.cos (e + f * x)) (e := p) (r := (P.pow (g * (I.cos
      (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.cos (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜)) * (I.cos (e + f * x) ^ k1 * g ^ k1)) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H3, H4⟩, hp6.1, mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero ((L.pow_ne H2))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) ((zpow_ne_zero k1 (L.fn.sec_ne _ H1))))))
      ((L.pow_ne hc1.1))) (mul_ne_zero ((zpow_ne_zero k1 (L.fn.sec_ne _ H1)))
      ((zpow_ne_zero k1 hn1)))⟩, ⟨⟨⟨hp1.1, hp3.1⟩, H1, hp2.1⟩, fun _ => FnDeriv.sec L.fn H1 rfl⟩,
      fun ψ => ?_⟩
  have hc2 : PowerIs P (g ^ 2) (p + -1 * (k1 : 𝕜)) _ := (PowerIs.of (Mo.sq (p + -1 * (k1 : 𝕜))
      (u := g) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm2 : PowerIs P (g ^ 2) (p + -1 * (k1 : 𝕜)) (P.pow (g ^ 2) (p + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : g ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := g ^ 2) (e := p + -1 * (k1 : 𝕜)) (r := P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx2 : P.pow (g ^ 2) (p + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx3 : P.pow (g * (I.cos (e + f * x))⁻¹) p ≠ 0 := (L.pow_ne H2)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.sec_ne _ H1))
  have hx5 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1⁻¹) p = X3 at *
  generalize P.pow (a + b * X2) m = X4 at *
  generalize P.pow (c + d * X2) n = X5 at *
  generalize g ^ k1 = X6 at *
  generalize X1 ^ k1 = X7 at *
  generalize P.pow (g ^ 2) (p + -1 * (k1 : 𝕜)) = X8 at *
  field_simp
  ring

theorem rule96_v2fractional_real : CRule.HoldsFX rule96.heads rule96 .real :=
  ⟨by
      simp [Supported, rule96.heads], fun E _ => rule96_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

theorem rule97_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule97.conditions rule97.body rule97.result rule97.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule97)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule97, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [p] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [p] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4⟩ := hF
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hn1 : g ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show g * (I.sin (e + f * x))⁻¹ = g * (1 / I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : g ^ (2 * k1) = (g ^ k1) ^ 2 := zpow_shift (n := k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := g) (e := 2 * (k1 : 𝕜)) (r := (g ^ k1) ^ 2) (2 * k1) (hn1)
      (by push_cast; ring) (hz1)
  have hz2 : g ^ (-k1) = (g ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (g * (I.sin (e + f * x))⁻¹) ^ (-k1) = (g ^ k1)⁻¹ * I.sin (e + f * x) ^ k1 := by
    rw [show g * (I.sin (e + f * x))⁻¹ = g * I.sin (e + f * x) ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring, hz2]
  have hp2 := L.shift (v := g * (I.sin (e + f * x))⁻¹) (e := p + -1 * (k1 : 𝕜)) (r := P.pow (g *
      (I.sin (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.sin (e + f * x) ^ k1)) 1 (-k1) H2 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hc1 : PowerIs P (g ^ 2) (p + -1 * (k1 : 𝕜)) _ := (PowerIs.of (Mo.sq (p + -1 * (k1 : 𝕜))
      (u := g) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm1 : PowerIs P (g * I.sin (e + f * x)) (p + -1 * (k1 : 𝕜)) ((P.pow (g * (I.sin
      (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜))) := (Mo.mul (Mo.inv hp2) hc1).congr (by
      have hz0 : g ≠ 0 := hn1; have hz1 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.csc_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp3 := L.shift (v := g * I.sin (e + f * x)) (e := p + -1 * (k1 : 𝕜)) (r := (P.pow (g *
      (I.sin (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := g * I.sin (e + f * x)) (e := p + -1 * (k1 : 𝕜) + -1) (r := (P.pow (g *
      (I.sin (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜)) * (g * I.sin (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : g ^ (-k1 - 1) = (g ^ k1)⁻¹ * g⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : I.sin (e + f * x) ^ (k1 + 1) = I.sin (e + f * x) ^ k1 * I.sin (e + f * x) :=
      zpow_shift (n := k1) (L.fn.csc_ne _ H1) 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (g * (I.sin (e + f * x))⁻¹) ^ (-k1 - 1) = (g ^ k1)⁻¹ * g⁻¹ * (I.sin
      (e + f * x) ^ k1 * I.sin (e + f * x)) := by
    rw [show g * (I.sin (e + f * x))⁻¹ = g * I.sin (e + f * x) ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1 - 1) = k1 + 1 by ring, hz3, hz4]
  have hp5 := L.shift (v := g * (I.sin (e + f * x))⁻¹) (e := p + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (g * (I.sin (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * g⁻¹ * (I.sin (e + f * x) ^ k1 * I.sin
      (e + f * x)))) 1 (-k1 - 1) H2 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : (g * I.sin (e + f * x)) ^ k1 = g ^ k1 * I.sin (e + f * x) ^ k1 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring, mul_zpow]
  have hp6 := L.shift (v := g * I.sin (e + f * x)) (e := p) (r := (P.pow (g * (I.sin
      (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜)) * (g ^ k1 * I.sin (e + f * x) ^ k1)) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H3, H4⟩, hp6.1, mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero ((L.pow_ne H2))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) ((zpow_ne_zero k1 (L.fn.csc_ne _ H1))))))
      ((L.pow_ne hc1.1))) (mul_ne_zero ((zpow_ne_zero k1 hn1)) ((zpow_ne_zero k1
      (L.fn.csc_ne _ H1))))⟩, ⟨⟨⟨hp1.1, hp3.1⟩, H1, hp2.1⟩, fun _ => FnDeriv.csc L.fn H1 rfl⟩,
      fun ψ => ?_⟩
  have hc2 : PowerIs P (g ^ 2) (p + -1 * (k1 : 𝕜)) _ := (PowerIs.of (Mo.sq (p + -1 * (k1 : 𝕜))
      (u := g) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm2 : PowerIs P (g ^ 2) (p + -1 * (k1 : 𝕜)) (P.pow (g ^ 2) (p + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : g ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := g ^ 2) (e := p + -1 * (k1 : 𝕜)) (r := P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx2 : P.pow (g ^ 2) (p + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx3 : P.pow (g * (I.sin (e + f * x))⁻¹) p ≠ 0 := (L.pow_ne H2)
  have hx4 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx5 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H1))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X1⁻¹) p = X3 at *
  generalize P.pow (a + b * X2) m = X4 at *
  generalize P.pow (c + d * X2) n = X5 at *
  generalize g ^ k1 = X6 at *
  generalize X1 ^ k1 = X7 at *
  generalize P.pow (g ^ 2) (p + -1 * (k1 : 𝕜)) = X8 at *
  field_simp
  ring

theorem rule97_v2fractional_real : CRule.HoldsFX rule97.heads rule97 .real :=
  ⟨by
      simp [Supported, rule97.heads], fun E _ => rule97_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule66_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule66.conditions rule66.body rule66.result rule66.integrals := by
  refine L.reduction (derivative% rule66) rfl (by decide) fun env hc x hF => ?_
  simp only [rule66, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "m" = m at *
  have key0 : 1 + -1 * I.sin (e + f * x) ^ 2 = I.cos (e + f * x) ^ 2 := by
    linear_combination -L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨H1, ⟨k1, rfl⟩, ⟨k2, hi1⟩, ⟨k3, hi2⟩, -, Ho1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : p = 2 * (k3 : 𝕜) := by linear_combination 2 * hi2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : I.cos (e + f * x) ^ (2 * k3) = (I.cos (e + f * x) ^ k3) ^ 2 := zpow_shift (n := k3)
      (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := I.cos (e + f * x)) (e := 2 * (k3 : 𝕜)) (r := (I.cos
      (e + f * x) ^ k3) ^ 2) (2 * k3) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp2 := L.int_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (rfl)
  have hp3 := L.int_pow (v := I.cos (e + f * x) ^ 2) (e := 2 * (k3 : 𝕜) * 2⁻¹) (r := (I.cos
      (e + f * x) ^ k3) ^ 2) k3 (pow_ne_zero _ ((L.pow.ne_zero _ _ H9)))
      (by push_cast; ring) (by
      rw [show I.cos (e + f * x) ^ 2 = I.cos (e + f * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.cos (e + f * x)), show
            (2 : ℤ) * k3 = 2 * k3 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H10, hp2.1⟩, hp3.1⟩, ?_⟩
  ring

theorem rule66_fractional_real : rule66.HoldsF .real := rule66_reduction Laws.real

theorem rule66_fractional_complex : rule66.HoldsF .complex := rule66_reduction Laws.complex

theorem rule93_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule93.conditions rule93.body rule93.result rule93.integrals := by
  refine L.reduction (derivative% rule93) rfl (by decide) fun env hc x hF => ?_
  simp only [rule93, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "m" = m,
      env "c" = c, env "d" = d, env "n" = n at *
  have key0 : 1 + -1 * I.sin (e + f * x) ^ 2 = I.cos (e + f * x) ^ 2 := by
    linear_combination -L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨H1, ⟨k1, hi1⟩, Hg1, -, -, Ho1, Ho2, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hz1 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_shift (n := k1)
      (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := I.cos (e + f * x)) (e := 2 * (k1 : 𝕜)) (r := (I.cos
      (e + f * x) ^ k1) ^ 2) (2 * k1) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz1)
  have hp2 := L.int_pow (v := I.cos (e + f * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.cos
      (e + f * x) ^ k1) ^ 2) k1 (pow_ne_zero _ ((L.pow.ne_zero _ _ H10)))
      (by push_cast; ring) (by
      rw [show I.cos (e + f * x) ^ 2 = I.cos (e + f * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.cos (e + f * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H11, H12⟩, hp2.1⟩, ?_⟩
  ring

theorem rule93_fractional_real : rule93.HoldsF .real := rule93_reduction Laws.real

theorem rule93_fractional_complex : rule93.HoldsF .complex := rule93_reduction Laws.complex

end

end OSR.Rubi.S4_1_2_2
