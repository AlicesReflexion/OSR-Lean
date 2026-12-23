module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_0_1.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_0_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule30_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule30)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule30, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho⟩ := hc
  rcases or_or_distrib_left.mp Ho with Ho1 | Ho1
  · obtain ⟨H1, H2, H3⟩ := hF
    have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by
        linear_combination I.sin (e + f * x) * h)
    have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H2)
    have hn2 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      rw [show b * (I.sin (e + f * x))⁻¹ = b * (1 / I.sin (e + f * x)) by
          (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
    have hn3 : a * b ≠ 0 := by
      rw [show a * b = a * b by ring]
      exact mul_ne_zero (hn1) (hn2)
    have hp1 := L.int_pow (v := a * b) (e := (k1 : 𝕜)) (r := a ^ k1 * b ^ k1) k1 (hn3)
        (by push_cast; ring) (by
        rw [show a * b = a * b by ring, mul_zpow])
    have hl1 : P.powDefined (a * I.sin (e + f * x)) (n + -1 * (k1 : 𝕜)) := Mo.lift L.pow H1
        (int_or Ho1 Ho1 1 0 (-k1) (by push_cast; ring))
    have hm1 : PowerIs P (a * I.sin (e + f * x)) (n + -1 * (k1 : 𝕜)) (P.pow (a * I.sin (e + f * x))
        (n + -1 * (k1 : 𝕜))) := (PowerIs.of hl1).congr (by
        have hz0 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H2); have hz1 : a ≠ 0 :=
          hn1; first | ring1 | (field_simp <;> ring))
    have hz1 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_shift (n := k1) hn2 (-1) 0 (by ring) (by
        simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
    have hb1 : (b * (I.sin (e + f * x))⁻¹) ^ (-k1) = (b ^ k1)⁻¹ * I.sin (e + f * x) ^ k1 := by
      rw [show b * (I.sin (e + f * x))⁻¹ = b * I.sin (e + f * x) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul
            (I.sin (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring, hz1]
    have hp2 := L.shift (v := b * (I.sin (e + f * x))⁻¹) (e := n + -1 * (k1 : 𝕜)) (r := P.pow (b *
        (I.sin (e + f * x))⁻¹) n * ((b ^ k1)⁻¹ * I.sin (e + f * x) ^ k1)) 1 (-k1) H3 rfl
        (by push_cast; ring) (by
            rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
              pow_zero, pow_one, mul_one, one_mul])
    have hp3 := L.shift (v := a * I.sin (e + f * x)) (e := n + -1 * (k1 : 𝕜) + -1) (r := P.pow
        (a * I.sin (e + f * x)) (n + -1 * (k1 : 𝕜)) * (a * I.sin (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
        (by push_cast; ring) (by
            rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
              pow_zero, pow_one, mul_one, one_mul])
    have hz2 : b ^ (-k1 - 1) = (b ^ k1)⁻¹ * b⁻¹ := zpow_shift (n := k1) hn2 (-1) (-1) (by ring)
        (by
        simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
    have hz3 : I.sin (e + f * x) ^ (k1 + 1) = I.sin (e + f * x) ^ k1 * I.sin (e + f * x) :=
        zpow_shift (n := k1) (L.fn.csc_ne _ H2) 1 1 (by ring) (by
        simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
    have hb2 : (b * (I.sin (e + f * x))⁻¹) ^ (-k1 - 1) = (b ^ k1)⁻¹ * b⁻¹ * (I.sin
        (e + f * x) ^ k1 * I.sin (e + f * x)) := by
      rw [show b * (I.sin (e + f * x))⁻¹ = b * I.sin (e + f * x) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul
            (I.sin (e + f * x)), show (-1 : ℤ) * (-k1 - 1) = k1 + 1 by ring, hz2, hz3]
    have hp4 := L.shift (v := b * (I.sin (e + f * x))⁻¹) (e := n + -1 * (k1 : 𝕜) + -1) (r := P.pow
        (b * (I.sin (e + f * x))⁻¹) n * ((b ^ k1)⁻¹ * b⁻¹ * (I.sin (e + f * x) ^ k1 * I.sin
        (e + f * x)))) 1 (-k1 - 1) H3 rfl
        (by push_cast; ring) (by
            rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
              pow_zero, pow_one, mul_one, one_mul])
    have hz4 : a ^ (-k1) = (a ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
        simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
    have hz5 : I.sin (e + f * x) ^ (-k1) = (I.sin (e + f * x) ^ k1)⁻¹ := zpow_shift (n := k1)
        (L.fn.csc_ne _ H2) (-1) 0 (by ring) (by
        simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
    have hb3 : (a * I.sin (e + f * x)) ^ (-k1) = (a ^ k1)⁻¹ * (I.sin (e + f * x) ^ k1)⁻¹ := by
      rw [show a * I.sin (e + f * x) = a * I.sin (e + f * x) by ring, mul_zpow, hz4, hz5]
    have hp5 := L.shift₂ (v := a * I.sin (e + f * x)) (e := m + -1 * n) (r := P.pow (a * I.sin
        (e + f * x)) m * (P.pow (a * I.sin (e + f * x)) (n + -1 * (k1 : 𝕜)))⁻¹ * ((a ^ k1)⁻¹ *
        (I.sin (e + f * x) ^ k1)⁻¹)) 1 (-1) (-k1) H1 hm1.1
        rfl (by push_cast; ring) (by
            rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
              pow_zero, pow_one, mul_one, one_mul])
    simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
    refine ⟨hp5.1, ⟨⟨⟨hp1.1, hm1.1⟩, H2, hp2.1⟩, fun _ => FnDeriv.csc L.fn H2 rfl⟩, fun ψ => ?_⟩
    have hx2 : P.pow (a * I.sin (e + f * x)) (n + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hl1)
    have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
    have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx5 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H2))
    generalize I.sin (e + f * x) = X1 at *
    generalize P.pow (a * X1) m = X2 at *
    generalize P.pow (b * X1⁻¹) n = X3 at *
    generalize a ^ k1 = X4 at *
    generalize b ^ k1 = X5 at *
    generalize P.pow (a * X1) (n + -1 * (k1 : 𝕜)) = X6 at *
    generalize X1 ^ k1 = X7 at *
    generalize I.cos (e + f * x) = X8 at *
    field_simp
    ring
  · obtain ⟨H1, H2, H3⟩ := hF
    have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by
        linear_combination I.sin (e + f * x) * h)
    have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H2)
    have hn2 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      rw [show b * (I.sin (e + f * x))⁻¹ = b * (1 / I.sin (e + f * x)) by
          (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
    have hn3 : a * b ≠ 0 := by
      rw [show a * b = a * b by ring]
      exact mul_ne_zero (hn1) (hn2)
    have hp1 := L.int_pow (v := a * b) (e := (k1 : 𝕜)) (r := a ^ k1 * b ^ k1) k1 (hn3)
        (by push_cast; ring) (by
        rw [show a * b = a * b by ring, mul_zpow])
    have hz1 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_shift (n := k1) hn2 (-1) 0 (by ring) (by
        simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
    have hb1 : (b * (I.sin (e + f * x))⁻¹) ^ (-k1) = (b ^ k1)⁻¹ * I.sin (e + f * x) ^ k1 := by
      rw [show b * (I.sin (e + f * x))⁻¹ = b * I.sin (e + f * x) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul
            (I.sin (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring, hz1]
    have hp2 := L.shift (v := b * (I.sin (e + f * x))⁻¹) (e := n + -1 * (k1 : 𝕜)) (r := P.pow (b *
        (I.sin (e + f * x))⁻¹) n * ((b ^ k1)⁻¹ * I.sin (e + f * x) ^ k1)) 1 (-k1) H3 rfl
        (by push_cast; ring) (by
            rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
              pow_zero, pow_one, mul_one, one_mul])
    have hc1 : PowerIs P (a * b) (n + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
        (by push_cast; ring)) (1) one_ne_zero (by first | ring1 | (field_simp <;> ring)) L.pow hn3
    have hm1 : PowerIs P (a * I.sin (e + f * x)) (n + -1 * (k1 : 𝕜)) ((P.pow (b * (I.sin
        (e + f * x))⁻¹) n * ((b ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * P.pow (a * b) (n + -1 *
        (k1 : 𝕜))) := (Mo.mul (Mo.inv hp2) hc1).congr (by
        have hz0 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H2); have hz1 : b ≠ 0 :=
          hn2; have hz2 : a ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
    have hp3 := L.shift (v := a * I.sin (e + f * x)) (e := n + -1 * (k1 : 𝕜)) (r := (P.pow (b *
        (I.sin (e + f * x))⁻¹) n * ((b ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * P.pow (a * b)
        (n + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
        (by push_cast; ring) (by
            rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
              pow_zero, pow_one, mul_one, one_mul])
    have hp4 := L.shift (v := a * I.sin (e + f * x)) (e := n + -1 * (k1 : 𝕜) + -1) (r := (P.pow
        (b * (I.sin (e + f * x))⁻¹) n * ((b ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * P.pow (a * b)
        (n + -1 * (k1 : 𝕜)) * (a * I.sin (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
        (by push_cast; ring) (by
            rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
              pow_zero, pow_one, mul_one, one_mul])
    have hz2 : b ^ (-k1 - 1) = (b ^ k1)⁻¹ * b⁻¹ := zpow_shift (n := k1) hn2 (-1) (-1) (by ring)
        (by
        simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
    have hz3 : I.sin (e + f * x) ^ (k1 + 1) = I.sin (e + f * x) ^ k1 * I.sin (e + f * x) :=
        zpow_shift (n := k1) (L.fn.csc_ne _ H2) 1 1 (by ring) (by
        simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
    have hb2 : (b * (I.sin (e + f * x))⁻¹) ^ (-k1 - 1) = (b ^ k1)⁻¹ * b⁻¹ * (I.sin
        (e + f * x) ^ k1 * I.sin (e + f * x)) := by
      rw [show b * (I.sin (e + f * x))⁻¹ = b * I.sin (e + f * x) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul
            (I.sin (e + f * x)), show (-1 : ℤ) * (-k1 - 1) = k1 + 1 by ring, hz2, hz3]
    have hp5 := L.shift (v := b * (I.sin (e + f * x))⁻¹) (e := n + -1 * (k1 : 𝕜) + -1) (r := P.pow
        (b * (I.sin (e + f * x))⁻¹) n * ((b ^ k1)⁻¹ * b⁻¹ * (I.sin (e + f * x) ^ k1 * I.sin
        (e + f * x)))) 1 (-k1 - 1) H3 rfl
        (by push_cast; ring) (by
            rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
              pow_zero, pow_one, mul_one, one_mul])
    have hz4 : a ^ (-k1) = (a ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
        simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
    have hz5 : I.sin (e + f * x) ^ (-k1) = (I.sin (e + f * x) ^ k1)⁻¹ := zpow_shift (n := k1)
        (L.fn.csc_ne _ H2) (-1) 0 (by ring) (by
        simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
    have hb3 : (a * I.sin (e + f * x)) ^ (-k1) = (a ^ k1)⁻¹ * (I.sin (e + f * x) ^ k1)⁻¹ := by
      rw [show a * I.sin (e + f * x) = a * I.sin (e + f * x) by ring, mul_zpow, hz4, hz5]
    have hp6 := L.shift₂ (v := a * I.sin (e + f * x)) (e := m + -1 * n) (r := P.pow (a * I.sin
        (e + f * x)) m * ((P.pow (b * (I.sin (e + f * x))⁻¹) n * ((b ^ k1)⁻¹ * I.sin
        (e + f * x) ^ k1))⁻¹ * P.pow (a * b) (n + -1 * (k1 : 𝕜)))⁻¹ * ((a ^ k1)⁻¹ * (I.sin
        (e + f * x) ^ k1)⁻¹)) 1 (-1) (-k1) H1 hm1.1
        rfl (by push_cast; ring) (by
            rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
              pow_zero, pow_one, mul_one, one_mul])
    simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
    refine ⟨hp6.1, ⟨⟨⟨hp1.1, hp3.1⟩, H2, hp2.1⟩, fun _ => FnDeriv.csc L.fn H2 rfl⟩, fun ψ => ?_⟩
    have hc2 : PowerIs P (a * b) (n + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
        (by push_cast; ring)) (1) one_ne_zero (by first | ring1 | (field_simp <;> ring)) L.pow hn3
    have hm2 : PowerIs P (a * b) (n + -1 * (k1 : 𝕜)) (P.pow (a * b) (n + -1 * (k1 : 𝕜))) :=
        hc2.congr (by
        have hz0 : b ≠ 0 := hn2; have hz1 : a ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
    have hp7 := L.shift (v := a * b) (e := n + -1 * (k1 : 𝕜)) (r := P.pow (a * b) (n + -1 *
        (k1 : 𝕜))) 1 0 hm2.1 rfl
        (by push_cast; ring) (by
            rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
              pow_zero, pow_one, mul_one, one_mul])
    have hx2 : P.pow (a * b) (n + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
    have hx3 : P.pow (b * (I.sin (e + f * x))⁻¹) n ≠ 0 := (L.pow_ne H3)
    have hx4 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
    have hx5 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx6 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H2))
    generalize I.sin (e + f * x) = X1 at *
    generalize P.pow (a * X1) m = X2 at *
    generalize P.pow (b * X1⁻¹) n = X3 at *
    generalize a ^ k1 = X4 at *
    generalize b ^ k1 = X5 at *
    generalize X1 ^ k1 = X6 at *
    generalize P.pow (a * b) (n + -1 * (k1 : 𝕜)) = X7 at *
    generalize I.cos (e + f * x) = X8 at *
    field_simp
    ring

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by
      simp [Supported, rule30.heads], fun E _ => rule30_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

end

end OSR.Rubi.S4_1_0_1
