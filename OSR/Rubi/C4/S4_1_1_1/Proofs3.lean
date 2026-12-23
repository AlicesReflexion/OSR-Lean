module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_1_1.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_1_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule22_nondegenerate : CRule := { rule22 with
  id := rule22.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.var "n")) (.gt (.var "a")
      (.int 0)), .ne (.var "a") (.int 0)] }

noncomputable def rule22_nondegenerate.heads : List OSR.HeadSem := rule22.heads

theorem rule22_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule22_nondegenerate.conditions rule22_nondegenerate.body
        rule22_nondegenerate.result rule22_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule22_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule22_nondegenerate, rule22, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1⟩ := hc
  have hp1 := L.int_pow (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H1)
      (by push_cast; ring) (rfl)
  have hz1 : (a + b * I.sin (c + d * x)) ^ (-k1) = ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ :=
      zpow_shift (n := k1) (L.pow.ne_zero _ _ hF) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (a + b * I.sin (c + d * x)) ^ (-k1) = ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ := hz1
  have hp2 := L.shift (v := a + b * I.sin (c + d * x)) (e := n + -1 * (k1 : 𝕜)) (r := P.pow
      (a + b * I.sin (c + d * x)) n * ((a + b * I.sin (c + d * x)) ^ k1)⁻¹) 1 (-k1) hF rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn1 : 1 / a ≠ 0 := by
    rw [show 1 / a = (1) / (a) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (H1)
  have hc1 : PowerIs P (1 / a) (n + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / a) hn1 (by first | ring1 | (field_simp <;> ring)) L.pow H1
  have hm1 : PowerIs P (1 + b * a⁻¹ * I.sin (c + d * x)) (n + -1 * (k1 : 𝕜)) (P.pow (a + b * I.sin
      (c + d * x)) n * ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ * P.pow (1 / a) (n + -1 * (k1 : 𝕜))) :=
      (Mo.mul hp2 hc1).congr (by
      have hz0 : a ≠ 0 := H1; have hz1 : a + b * I.sin (c + d * x) ≠ 0 :=
        (L.pow.ne_zero _ _ hF); first | ring1 | (field_simp <;> ring))
  have hp3 := L.shift (v := 1 + b * a⁻¹ * I.sin (c + d * x)) (e := n + -1 * (k1 : 𝕜)) (r := P.pow
      (a + b * I.sin (c + d * x)) n * ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ * P.pow (1 / a)
      (n + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : (a + b * I.sin (c + d * x)) ^ (-k1 - 1) = ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ *
      (a + b * I.sin (c + d * x))⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ hF) (-1) (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (c + d * x)) ^ (-k1 - 1) = ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ *
      (a + b * I.sin (c + d * x))⁻¹ := hz2
  have hp4 := L.shift (v := a + b * I.sin (c + d * x)) (e := n + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (a + b * I.sin (c + d * x)) n * (((a + b * I.sin (c + d * x)) ^ k1)⁻¹ * (a + b * I.sin
      (c + d * x))⁻¹)) 1 (-k1 - 1) hF rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := 1 + b * a⁻¹ * I.sin (c + d * x)) (e := n + -1 * (k1 : 𝕜) + -1) (r :=
      P.pow (a + b * I.sin (c + d * x)) n * ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ * P.pow (1 / a)
      (n + -1 * (k1 : 𝕜)) * (1 + b * a⁻¹ * I.sin (c + d * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : a ^ (-k1) = (a ^ k1)⁻¹ := zpow_shift (n := k1) H1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (1 + b * a⁻¹ * I.sin (c + d * x)) ^ k1 = (a + b * I.sin (c + d * x)) ^ k1 *
      (a ^ k1)⁻¹ := by
    rw [show 1 + b * a⁻¹ * I.sin (c + d * x) = (a + b * I.sin (c + d * x)) * a ^ (-1 : ℤ) by
        (generalize I.sin (c + d * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul a, show
          (-1 : ℤ) * k1 = -k1 by ring, hz3]
  have hp6 := L.shift (v := 1 + b * a⁻¹ * I.sin (c + d * x)) (e := n) (r := P.pow (a + b * I.sin
      (c + d * x)) n * ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ * P.pow (1 / a) (n + -1 * (k1 : 𝕜)) *
      ((a + b * I.sin (c + d * x)) ^ k1 * (a ^ k1)⁻¹)) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨H1, hp6.1⟩, ⟨⟨hp1.1, hp2.1⟩, ⟨H1, hp3.1⟩, mul_ne_zero (mul_ne_zero ((L.pow_ne hF))
      (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ hF))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerIs P (1 / a) (n + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / a) hn1 (by first | ring1 | (field_simp <;> ring)) L.pow H1
  have hm2 : PowerIs P (1 / a) (n + -1 * (k1 : 𝕜)) (P.pow (1 / a) (n + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : a ≠ 0 := H1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / a) (e := n + -1 * (k1 : 𝕜)) (r := P.pow (1 / a) (n + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / a) (n + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (a + b * I.sin (c + d * x)) n ≠ 0 := (L.pow_ne hF)
  have hx3 : (a + b * I.sin (c + d * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ hF))
  have hx4 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx5 : a + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ hF)
  have hn2 : 1 + b * a⁻¹ * I.sin (c + d * x) ≠ 0 := by
    rw [show 1 + b * a⁻¹ * I.sin (c + d * x) = ((a + b * I.sin (c + d * x))) / (a) by
        (generalize I.sin (c + d * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero ((L.pow.ne_zero _ _ hF)) (H1)
  generalize I.sin (c + d * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize a ^ k1 = X3 at *
  generalize (a + b * X1) ^ k1 = X4 at *
  generalize P.pow (1 / a) (n + -1 * (k1 : 𝕜)) = X5 at *
  generalize I.cos (c + d * x) = X6 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + b * a⁻¹ * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule22_nondegenerate_v2fractional_real : CRule.HoldsFX rule22_nondegenerate.heads
    rule22_nondegenerate .real :=
  ⟨by
      simp [Supported, rule22_nondegenerate.heads, rule22.heads],
        fun E _ => rule22_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

end

end OSR.Rubi.S4_1_1_1
