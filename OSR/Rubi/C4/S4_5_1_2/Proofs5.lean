module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_5_1_2.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_1_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule86_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule86.conditions rule86.body rule86.result rule86.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule86)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule86, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hz1 : I.cos (e + f * x) ^ (-k1) = (I.cos (e + f * x) ^ k1)⁻¹ := zpow_shift (n := k1)
      (L.fn.sec_ne _ H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.cos (e + f * x) * h)
  have hz2 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (d * I.cos (e + f * x)) ^ (-k1) = (I.cos (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹ := by
    rw [show d * I.cos (e + f * x) = I.cos (e + f * x) * d by ring, mul_zpow, hz1, hz2]
  have hp1 := L.shift (v := d * I.cos (e + f * x)) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (d * I.cos
      (e + f * x)) m * ((I.cos (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hm1 : PowerIs P ((I.cos (e + f * x))⁻¹ * d⁻¹) (m + -1 * (k1 : 𝕜)) ((P.pow (d * I.cos
      (e + f * x)) m * ((I.cos (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹))⁻¹) := (Mo.inv hp1).congr
      (by
      have hz0 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H2); have hz1 : d ≠ 0 :=
        hn1; first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := (I.cos (e + f * x))⁻¹ * d⁻¹) (e := m + -1 * (k1 : 𝕜)) (r := (P.pow
      (d * I.cos (e + f * x)) m * ((I.cos (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : I.cos (e + f * x) ^ (-k1 - 1) = (I.cos (e + f * x) ^ k1)⁻¹ * (I.cos (e + f * x))⁻¹ :=
      zpow_shift (n := k1) (L.fn.sec_ne _ H2) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : d ^ (-k1 - 1) = (d ^ k1)⁻¹ * d⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (d * I.cos (e + f * x)) ^ (-k1 - 1) = (I.cos (e + f * x) ^ k1)⁻¹ * (I.cos
      (e + f * x))⁻¹ * ((d ^ k1)⁻¹ * d⁻¹) := by
    rw [show d * I.cos (e + f * x) = I.cos (e + f * x) * d by ring, mul_zpow, hz3, hz4]
  have hp3 := L.shift (v := d * I.cos (e + f * x)) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (d * I.cos (e + f * x)) m * ((I.cos (e + f * x) ^ k1)⁻¹ * (I.cos (e + f * x))⁻¹ *
      ((d ^ k1)⁻¹ * d⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := (I.cos (e + f * x))⁻¹ * d⁻¹) (e := m + -1 * (k1 : 𝕜) + -1) (r := (P.pow
      (d * I.cos (e + f * x)) m * ((I.cos (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹))⁻¹ * ((I.cos
      (e + f * x))⁻¹ * d⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H2)
  have hb3 : ((I.cos (e + f * x))⁻¹ * d⁻¹) ^ (-k1) = I.cos (e + f * x) ^ k1 * d ^ k1 := by
    rw [show (I.cos (e + f * x))⁻¹ * d⁻¹ = I.cos (e + f * x) ^ (-1 : ℤ) * d ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos
          (e + f * x)), ← zpow_mul d, show (-1 : ℤ) * (-k1) = k1 by ring]
  have hp5 := L.shift (v := (I.cos (e + f * x))⁻¹ * d⁻¹) (e := -1 * m) (r := (P.pow (d * I.cos
      (e + f * x)) m * ((I.cos (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹))⁻¹⁻¹ * (I.cos
      (e + f * x) ^ k1 * d ^ k1)) (-1) (-k1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H2, hn1⟩, hp5.1⟩, H2, H3⟩, ⟨⟨hp1.1, ⟨H2, hn1⟩, hp2.1⟩,
      fun _ => FnDeriv.sec L.fn H2 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (d * I.cos (e + f * x)) m ≠ 0 := (L.pow_ne H1)
  have hx3 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.sec_ne _ H2))
  have hx4 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  generalize I.cos (e + f * x) = X1 at *
  generalize P.pow (d * X1) m = X2 at *
  generalize P.pow (a + b * X1⁻¹) p = X3 at *
  generalize X1 ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize I.sin (e + f * x) = X6 at *
  field_simp
  ring

theorem rule86_v2fractional_real : CRule.HoldsFX rule86.heads rule86 .real :=
  ⟨by
      simp [Supported, rule86.heads], fun E _ => rule86_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule42_nondegenerate : CRule := { rule42 with
  id := rule42.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "m")])), .or (.int (.var "m")) (.gt (.var "a")
      (.int 0)), .ne (.var "a") (.int 0)] }

noncomputable def rule42_nondegenerate.heads : List OSR.HeadSem := rule42.heads

theorem rule42_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule42_nondegenerate.conditions rule42_nondegenerate.body
        rule42_nondegenerate.result rule42_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule42_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule42_nondegenerate, rule42, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1⟩ := hc
  obtain ⟨⟨H2, H3⟩, H4, H5⟩ := hF
  have hp1 := L.int_pow (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H1)
      (by push_cast; ring) (rfl)
  have hz1 : (a + b * I.fn .csc (e + f * x)) ^ (-k1) = ((a + b * I.fn .csc (e + f * x)) ^ k1)⁻¹ :=
      zpow_shift (n := k1) (L.pow.ne_zero _ _ H3) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (a + b * I.fn .csc (e + f * x)) ^ (-k1) = ((a + b * I.fn .csc (e + f * x)) ^ k1)⁻¹ :=
      hz1
  have hp2 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1 * (k1 : 𝕜)) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * ((a + b * I.fn .csc (e + f * x)) ^ k1)⁻¹) 1 (-k1) H3 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn1 : 1 / a ≠ 0 := by
    rw [show 1 / a = (1) / (a) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (H1)
  have hc1 : PowerIs P (1 / a) (m + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / a) hn1 (by first | ring1 | (field_simp <;> ring)) L.pow H1
  have hm1 : PowerIs P (1 + b * a⁻¹ * I.fn .csc (e + f * x)) (m + -1 * (k1 : 𝕜)) (P.pow
      (a + b * I.fn .csc (e + f * x)) m * ((a + b * I.fn .csc (e + f * x)) ^ k1)⁻¹ * P.pow (1 / a)
      (m + -1 * (k1 : 𝕜))) := (Mo.mul hp2 hc1).congr (by
      have hz0 : a ≠ 0 := H1; simp only [L.fn.csc_eq]; first | ring1 | (field_simp <;> ring))
  have hp3 := L.shift (v := 1 + b * a⁻¹ * I.fn .csc (e + f * x)) (e := m + -1 * (k1 : 𝕜)) (r :=
      P.pow (a + b * I.fn .csc (e + f * x)) m * ((a + b * I.fn .csc (e + f * x)) ^ k1)⁻¹ * P.pow
      (1 / a) (m + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : (a + b * I.fn .csc (e + f * x)) ^ (-k1 - 1) = ((a + b * I.fn .csc
      (e + f * x)) ^ k1)⁻¹ * (a + b * I.fn .csc (e + f * x))⁻¹ := zpow_shift (n := k1)
      (L.pow.ne_zero _ _ H3) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.fn .csc (e + f * x)) ^ (-k1 - 1) = ((a + b * I.fn .csc
      (e + f * x)) ^ k1)⁻¹ * (a + b * I.fn .csc (e + f * x))⁻¹ := hz2
  have hp4 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1 * (k1 : 𝕜) + -1) (r :=
      P.pow (a + b * I.fn .csc (e + f * x)) m * (((a + b * I.fn .csc (e + f * x)) ^ k1)⁻¹ *
      (a + b * I.fn .csc (e + f * x))⁻¹)) 1 (-k1 - 1) H3 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := 1 + b * a⁻¹ * I.fn .csc (e + f * x)) (e := m + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (a + b * I.fn .csc (e + f * x)) m * ((a + b * I.fn .csc
      (e + f * x)) ^ k1)⁻¹ * P.pow (1 / a) (m + -1 * (k1 : 𝕜)) * (1 + b * a⁻¹ * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : a ^ (-k1) = (a ^ k1)⁻¹ := zpow_shift (n := k1) H1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (1 + b * a⁻¹ * I.fn .csc (e + f * x)) ^ k1 = (a + b * I.fn .csc (e + f * x)) ^ k1 *
      (a ^ k1)⁻¹ := by
    rw [show 1 + b * a⁻¹ * I.fn .csc (e + f * x) = (a + b * I.fn .csc (e + f * x)) * a ^
        (-1 : ℤ) by
        (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul a,
          show (-1 : ℤ) * k1 = -k1 by ring, hz3]
  have hp6 := L.shift (v := 1 + b * a⁻¹ * I.fn .csc (e + f * x)) (e := m) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * ((a + b * I.fn .csc (e + f * x)) ^ k1)⁻¹ * P.pow (1 / a)
      (m + -1 * (k1 : 𝕜)) * ((a + b * I.fn .csc (e + f * x)) ^ k1 * (a ^ k1)⁻¹)) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨⟨H1, H4⟩, hp6.1⟩, H4, H5⟩, ⟨⟨⟨hp1.1, H4, hp2.1⟩, ⟨⟨H1, H4⟩, hp3.1⟩, mul_ne_zero
      (mul_ne_zero ((L.pow_ne H3)) (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H3)))))
      ((L.pow_ne hc1.1))⟩, fun _ => FnDeriv.csc L.fn H4 rfl, fun _ => FnDeriv.csc L.fn H4 rfl⟩,
      fun ψ => ?_⟩
  have hc2 : PowerIs P (1 / a) (m + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / a) hn1 (by first | ring1 | (field_simp <;> ring)) L.pow H1
  have hm2 : PowerIs P (1 / a) (m + -1 * (k1 : 𝕜)) (P.pow (1 / a) (m + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : a ≠ 0 := H1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / a) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (1 / a) (m + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / a) (m + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (a + b * I.fn .csc (e + f * x)) m ≠ 0 := (L.pow_ne H3)
  have hx3 : (a + b * I.fn .csc (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H3))
  have hx4 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx5 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hn2 : 1 + b * a⁻¹ * I.fn .csc (e + f * x) ≠ 0 := by
    rw [show 1 + b * a⁻¹ * I.fn .csc (e + f * x) = ((a + b * I.fn .csc (e + f * x))) / (a) by
        (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero ((L.pow.ne_zero _ _ H3)) (H1)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize a ^ k1 = X4 at *
  generalize (a + b * X1) ^ k1 = X5 at *
  generalize P.pow (1 / a) (m + -1 * (k1 : 𝕜)) = X6 at *
  generalize I.fn .cot (e + f * x) = X7 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + b * a⁻¹ * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule42_nondegenerate_v2fractional_real : CRule.HoldsFX rule42_nondegenerate.heads
    rule42_nondegenerate .real :=
  ⟨by
      simp [Supported, rule42_nondegenerate.heads, rule42.heads],
        fun E _ => rule42_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

end

end OSR.Rubi.S4_5_1_2
