module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_1_2.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_1_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule39_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule39)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule39, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
      env "m" = m at *
  have hdk : I.ext.fnDefined "k" [p] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [p] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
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
  refine ⟨⟨H3, hp6.1, mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero ((L.pow_ne H2))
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
  generalize g ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  generalize P.pow (g ^ 2) (p + -1 * (k1 : 𝕜)) = X7 at *
  field_simp
  ring

theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by
      simp [Supported, rule39.heads], fun E _ => rule39_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

end

end OSR.Rubi.S4_1_1_2
