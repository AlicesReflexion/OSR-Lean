module

public import OSR.HeadSemantics
public import OSR.Rubi.C4.S4_1_0_1.Stated
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_0_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule29_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule29)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule29, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hF
  have hp1 := L.shift (v := b * I.fn .sec (e + f * x)) (e := n + -1 * 1) (r := P.pow (b * I.fn .sec
      (e + f * x)) n * (b * I.fn .sec (e + f * x))⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination I.fn .sec (e + f * x) * h)
  have hc1 : PowerIs P (b ^ 2) (n + -1 * 1) _ := (PowerIs.of (Mo.sq (n + -1 * 1) (u :=
      b) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm1 : PowerIs P (b * I.cos (e + f * x)) (n + -1 * 1) ((P.pow (b * I.fn .sec (e + f * x)) n *
      (b * I.fn .sec (e + f * x))⁻¹)⁻¹ * P.pow (b ^ 2) (n + -1 * 1)) := (Mo.mul
      (Mo.inv hp1) hc1).congr (by
      have hz0 : b ≠ 0 := hn1; simp only [L.fn.sec_eq]; first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := b * I.cos (e + f * x)) (e := n + -1 * 1) (r := (P.pow (b * I.fn .sec
      (e + f * x)) n * (b * I.fn .sec (e + f * x))⁻¹)⁻¹ * P.pow (b ^ 2) (n + -1 * 1)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := b * I.cos (e + f * x)) (e := n + -1 * 1 + -1) (r := (P.pow
      (b * I.fn .sec (e + f * x)) n * (b * I.fn .sec (e + f * x))⁻¹)⁻¹ * P.pow (b ^ 2)
      (n + -1 * 1) * (b * I.cos (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := b * I.fn .sec (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (b * I.fn .sec (e + f * x)) n * ((b * I.fn .sec (e + f * x)) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := b * I.cos (e + f * x)) (e := n) (r := (P.pow (b * I.fn .sec
      (e + f * x)) n * (b * I.fn .sec (e + f * x))⁻¹)⁻¹ * P.pow (b ^ 2) (n + -1 * 1) * (b * I.cos
      (e + f * x))) 1 1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hx1 : P.pow (b * I.fn .sec (e + f * x)) n ≠ 0 := (L.pow_ne H3)
  have hn4 : (P.pow (b * I.fn .sec (e + f * x)) n * (b * I.fn .sec (e + f * x))⁻¹)⁻¹ * P.pow
      (b ^ 2) (n + -1 * 1) * (b * I.cos (e + f * x)) ≠ 0 := by
    rw [show (P.pow (b * I.fn .sec (e + f * x)) n * (b * I.fn .sec (e + f * x))⁻¹)⁻¹ * P.pow
        (b ^ 2) (n + -1 * 1) * (b * I.cos (e + f * x)) = (P.pow (b ^ 2) (n + -1 * 1) * I.cos
        (e + f * x) * I.fn .sec (e + f * x) * b ^ 2) / (P.pow (b * I.fn .sec (e + f * x)) n) by
        (generalize P.pow (b ^ 2) (n + -1 * 1) = X6 at *; generalize I.cos
          (e + f * x) = X5 at *; generalize P.pow (b * I.fn .sec
          (e + f * x)) n = X4 at *; generalize I.fn .sec (e + f * x) = X2 at *; field_simp <;>
          ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.pow_ne hc1.1))
        ((L.fn.sec_ne _ H2))) ((L.fn.sec_ne_zero H2))) (pow_ne_zero _ hn1)) ((L.pow_ne H3))
  refine ⟨⟨H1, hp5.1, hn4⟩, ⟨⟨hp2.1, H2, hp1.1⟩, fun _ => FnDeriv.sec L.fn H2 rfl⟩, fun ψ => ?_⟩
  refine eq_of_relation (P.pow (b ^ 2) (n + -1 * 1) * b ^ 2 * f * ψ * (n - 1)) (L.fn.tan_sec
      (e + f * x)) ?_
  refine eq_of_relation ((-(P.pow (a * I.sin (e + f * x)) m * P.pow (b * I.fn .sec
      (e + f * x)) n) + P.pow (b ^ 2) (n + -1 * 1) * b ^ 2 * f * n * I.fn .sec (e + f * x) * I.sin
      (e + f * x) * ψ - P.pow (b ^ 2) (n + -1 * 1) * b ^ 2 * f * I.fn .sec (e + f * x) * I.sin
      (e + f * x) * ψ) / I.cos (e + f * x)) (L.fn.cos_sec (e + f * x)) ?_
  have hc2 : PowerIs P (b ^ 2) (n + -1 * 1) _ := (PowerIs.of (Mo.sq (n + -1 * 1) (u :=
      b) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm2 : PowerIs P (b ^ 2) (n + -1 * 1) (P.pow (b ^ 2) (n + -1 * 1)) := hc2.congr
      (by have hz0 : b ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := b ^ 2) (e := n + -1 * 1) (r := P.pow (b ^ 2) (n + -1 * 1)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx2 : P.pow (b ^ 2) (n + -1 * 1) ≠ 0 := (L.pow_ne hc1.1)
  have hx3 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H2)
  have hx4 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H2)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.fn .sec (e + f * x) = X2 at *
  generalize P.pow (a * X1) m = X3 at *
  generalize P.pow (b * X2) n = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize P.pow (b ^ 2) (n + -1 * 1) = X6 at *
  generalize I.tan (e + f * x) = X7 at *
  field_simp
  ring

theorem rule29_fractional_real : rule29.HoldsF .real := rule29_reduction Laws.real .real

end

end OSR.Rubi.S4_1_0_1
