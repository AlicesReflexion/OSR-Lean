module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_5_7.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule7)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "n" = n, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  have hdk : I.ext.fnDefined "k" [p] := hc.1.1
  simp only [hdu, hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  generalize I.ext.fn "k" [p] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := c * I.fn .sec (e + f * x)) (e := n + -1) (r := P.pow (c * I.fn .sec
      (e + f * x)) n * (c * I.fn .sec (e + f * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (c * I.fn .sec (e + f * x)) n * h)
  have hp2 := L.int_pow (v := b) (e := (k1 : 𝕜)) (r := b ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (c * I.fn .sec (e + f * x)) n ^ (-k1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (b * P.pow (c * I.fn .sec (e + f * x)) n) ^ (-k1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (b ^ k1)⁻¹ := by
    rw [show b * P.pow (c * I.fn .sec (e + f * x)) n = P.pow (c * I.fn .sec
        (e + f * x)) n * b by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := b * P.pow (c * I.fn .sec (e + f * x)) n) (e := p + -1 * (k1 : 𝕜)) (r :=
      P.pow (b * P.pow (c * I.fn .sec (e + f * x)) n) p * ((P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (b ^ k1)⁻¹)) 1 (-k1) H3 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (b * P.pow (c * I.fn .sec (e + f * x)) n) p := (show b * P.pow
      (c * I.fn .sec (e + f * x)) n = b * P.pow (c * I.fn .sec (e + f * x)) n by ring) ▸ H3
  have hl1 : P.powDefined (c * I.fn .sec (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) :=
      Mo.nested_one H2 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * n) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, n = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, n = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (c * I.fn .sec (e + f * x)) n ^ (-k1 - 1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.fn .sec (e + f * x)) n)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H2) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : b ^ (-k1 - 1) = (b ^ k1)⁻¹ * b⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (b * P.pow (c * I.fn .sec (e + f * x)) n) ^ (-k1 - 1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.fn .sec (e + f * x)) n)⁻¹ * ((b ^ k1)⁻¹ * b⁻¹) := by
    rw [show b * P.pow (c * I.fn .sec (e + f * x)) n = P.pow (c * I.fn .sec
        (e + f * x)) n * b by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := b * P.pow (c * I.fn .sec (e + f * x)) n) (e := p + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (b * P.pow (c * I.fn .sec (e + f * x)) n) p * ((P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.fn .sec (e + f * x)) n)⁻¹ * ((b ^ k1)⁻¹ * b⁻¹))) 1
      (-k1 - 1) H3 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := c * I.fn .sec (e + f * x)) (e := n * (p + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (c * I.fn .sec (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) * (c * I.fn .sec
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := c * I.fn .sec (e + f * x)) (e := n * p) (r := P.pow (c * I.fn .sec
      (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) * P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1) 1 k1 0 hl1 H2
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨H1, hp6.1⟩, ⟨⟨⟨hp2.1, ⟨H1, H2⟩, hp3.1⟩, ⟨H1, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.sec L.fn H1 rfl, fun _ => FnDeriv.sec L.fn H1 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (c * I.fn .sec (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (c * I.fn .sec (e + f * x)) n ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (c * I.fn .sec (e + f * x)) n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H2))
  have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .sec (e + f * x) * h)
  have hx5 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize P.pow (b * X2) p = X3 at *
  generalize b ^ k1 = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize P.pow (c * X1) (n * (p + -1 * (k1 : 𝕜))) = X6 at *
  generalize I.tan (e + f * x) = X7 at *
  field_simp
  ring

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by
      simp [Supported, rule7.heads], fun E _ => rule7_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

theorem rule18_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule18)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
      env "c" = c, env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨H1, ⟨H2, H3⟩, H4⟩ := hF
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
  refine ⟨⟨⟨⟨H2, hn1⟩, hp5.1⟩, ⟨H2, H3⟩, H4⟩, ⟨⟨hp1.1, ⟨H2, hn1⟩, hp2.1⟩,
      fun _ => FnDeriv.sec L.fn H2 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (d * I.cos (e + f * x)) m ≠ 0 := (L.pow_ne H1)
  have hx3 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.sec_ne _ H2))
  have hx4 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  generalize I.cos (e + f * x) = X1 at *
  generalize P.pow (d * X1) m = X2 at *
  generalize P.pow (c * X1⁻¹) n = X3 at *
  generalize X1 ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize P.pow (a + b * X3) p = X6 at *
  generalize I.sin (e + f * x) = X7 at *
  field_simp
  ring

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by
      simp [Supported, rule18.heads], fun E _ => rule18_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

theorem rule26_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule26)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
      env "c" = c, env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.cot_ne _ H1)
  have hz1 : I.cos (e + f * x) ^ (-k1) = (I.cos (e + f * x) ^ k1)⁻¹ := zpow_shift (n := k1)
      (L.fn.sec_ne _ H3) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) = d * (I.cos (e + f * x) / I.sin
        (e + f * x)) by
        (generalize I.cos (e + f * x) = X2 at *; generalize I.sin
          (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz2 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) ^ (-k1) = (I.cos
      (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1 := by
    rw [show d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) = I.cos (e + f * x) * d * I.sin
        (e + f * x) ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X2 at *; generalize I.sin
          (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring, hz1, hz2]
  have hp1 := L.shift (v := d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) (e := m + -1 *
      (k1 : 𝕜)) (r := P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m * ((I.cos
      (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1)) 1 (-k1) H2 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hm1 : PowerIs P (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ * d⁻¹) (m + -1 * (k1 : 𝕜))
      ((P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m * ((I.cos (e + f * x) ^ k1)⁻¹ *
      (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹) := (Mo.inv hp1).congr (by
      have hz0 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3); have hz1 : d ≠ 0 :=
        hn1; have hz2 : I.sin (e + f * x) ≠ 0 := (L.fn.cot_ne _ H1); first | ring1 |
        (field_simp <;> ring))
  have hp2 := L.shift (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ * d⁻¹) (e := m + -1 *
      (k1 : 𝕜)) (r := (P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m * ((I.cos
      (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : I.cos (e + f * x) ^ (-k1 - 1) = (I.cos (e + f * x) ^ k1)⁻¹ * (I.cos (e + f * x))⁻¹ :=
      zpow_shift (n := k1) (L.fn.sec_ne _ H3) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : d ^ (-k1 - 1) = (d ^ k1)⁻¹ * d⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : I.sin (e + f * x) ^ (k1 + 1) = I.sin (e + f * x) ^ k1 * I.sin (e + f * x) :=
      zpow_shift (n := k1) (L.fn.cot_ne _ H1) 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) ^ (-k1 - 1) = (I.cos
      (e + f * x) ^ k1)⁻¹ * (I.cos (e + f * x))⁻¹ * ((d ^ k1)⁻¹ * d⁻¹) * (I.sin
      (e + f * x) ^ k1 * I.sin (e + f * x)) := by
    rw [show d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) = I.cos (e + f * x) * d * I.sin
        (e + f * x) ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X2 at *; generalize I.sin
          (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1 - 1) = k1 + 1 by ring, hz3, hz4, hz5]
  have hp3 := L.shift (v := d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) (e := m + -1 *
      (k1 : 𝕜) + -1) (r := P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m * ((I.cos
      (e + f * x) ^ k1)⁻¹ * (I.cos (e + f * x))⁻¹ * ((d ^ k1)⁻¹ * d⁻¹) * (I.sin
      (e + f * x) ^ k1 * I.sin (e + f * x)))) 1 (-k1 - 1) H2 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ * d⁻¹) (e := m + -1 *
      (k1 : 𝕜) + -1) (r := (P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m * ((I.cos
      (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * (I.sin (e + f * x) * (I.cos
      (e + f * x))⁻¹ * d⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx2 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3)
  have hz6 : I.sin (e + f * x) ^ (-k1) = (I.sin (e + f * x) ^ k1)⁻¹ := zpow_shift (n := k1)
      (L.fn.cot_ne _ H1) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ * d⁻¹) ^ (-k1) = (I.sin
      (e + f * x) ^ k1)⁻¹ * I.cos (e + f * x) ^ k1 * d ^ k1 := by
    rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ * d⁻¹ = I.sin (e + f * x) * I.cos
        (e + f * x) ^ (-1 : ℤ) * d ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X2 at *; generalize I.sin
          (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul (I.cos
          (e + f * x)), ← zpow_mul d, show (-1 : ℤ) * (-k1) = k1 by ring, hz6]
  have hp5 := L.shift (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ * d⁻¹) (e := -1 * m) (r :=
      (P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m * ((I.cos (e + f * x) ^ k1)⁻¹ *
      (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹⁻¹ * ((I.sin (e + f * x) ^ k1)⁻¹ * I.cos
      (e + f * x) ^ k1 * d ^ k1)) (-1) (-k1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨(L.fn.tan_of _ (L.fn.sec_ne _ H3)), hn1⟩, hp5.1⟩, ⟨H3, H4⟩, H5⟩, ⟨⟨⟨H1, hp1.1⟩,
      ⟨(L.fn.tan_of _ (L.fn.sec_ne _ H3)), hn1⟩, hp2.1⟩, fun _ => FnDeriv.cot L.fn H1 rfl,
      fun _ => FnDeriv.tan L.fn (L.fn.tan_of _ (L.fn.sec_ne _ H3)) rfl⟩, fun ψ => ?_⟩
  have hx3 : P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.sec_ne _ H3))
  have hx5 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx6 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.cot_ne _ H1))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (d * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (c * X2⁻¹) n = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize d ^ k1 = X6 at *
  generalize X1 ^ k1 = X7 at *
  generalize P.pow (a + b * X4) p = X8 at *
  field_simp
  ring

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by
      simp [Supported, rule26.heads], fun E _ => rule26_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

theorem rule32_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule32)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule32, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
      env "c" = c, env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show d * (I.sin (e + f * x))⁻¹ = d * (1 / I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (d * (I.sin (e + f * x))⁻¹) ^ (-k1) = (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1 := by
    rw [show d * (I.sin (e + f * x))⁻¹ = d * I.sin (e + f * x) ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring, hz1]
  have hp1 := L.shift (v := d * (I.sin (e + f * x))⁻¹) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (d *
      (I.sin (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1)) 1 (-k1) H2 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hm1 : PowerIs P (I.sin (e + f * x) * d⁻¹) (m + -1 * (k1 : 𝕜)) ((P.pow (d * (I.sin
      (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹) := (Mo.inv hp1).congr
      (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.csc_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := I.sin (e + f * x) * d⁻¹) (e := m + -1 * (k1 : 𝕜)) (r := (P.pow (d *
      (I.sin (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : d ^ (-k1 - 1) = (d ^ k1)⁻¹ * d⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : I.sin (e + f * x) ^ (k1 + 1) = I.sin (e + f * x) ^ k1 * I.sin (e + f * x) :=
      zpow_shift (n := k1) (L.fn.csc_ne _ H1) 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (d * (I.sin (e + f * x))⁻¹) ^ (-k1 - 1) = (d ^ k1)⁻¹ * d⁻¹ * (I.sin
      (e + f * x) ^ k1 * I.sin (e + f * x)) := by
    rw [show d * (I.sin (e + f * x))⁻¹ = d * I.sin (e + f * x) ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1 - 1) = k1 + 1 by ring, hz2, hz3]
  have hp3 := L.shift (v := d * (I.sin (e + f * x))⁻¹) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (d * (I.sin (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * d⁻¹ * (I.sin (e + f * x) ^ k1 * I.sin
      (e + f * x)))) 1 (-k1 - 1) H2 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := I.sin (e + f * x) * d⁻¹) (e := m + -1 * (k1 : 𝕜) + -1) (r := (P.pow
      (d * (I.sin (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * (I.sin
      (e + f * x) * d⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz4 : I.sin (e + f * x) ^ (-k1) = (I.sin (e + f * x) ^ k1)⁻¹ := zpow_shift (n := k1)
      (L.fn.csc_ne _ H1) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (I.sin (e + f * x) * d⁻¹) ^ (-k1) = (I.sin (e + f * x) ^ k1)⁻¹ * d ^ k1 := by
    rw [show I.sin (e + f * x) * d⁻¹ = I.sin (e + f * x) * d ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul d, show
          (-1 : ℤ) * (-k1) = k1 by ring, hz4]
  have hp5 := L.shift (v := I.sin (e + f * x) * d⁻¹) (e := -1 * m) (r := (P.pow (d * (I.sin
      (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹⁻¹ * ((I.sin
      (e + f * x) ^ k1)⁻¹ * d ^ k1)) (-1) (-k1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨hn1, hp5.1⟩, ⟨H3, H4⟩, H5⟩, ⟨⟨⟨H1, hp1.1⟩, hn1, hp2.1⟩,
      fun _ => FnDeriv.csc L.fn H1 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (d * (I.sin (e + f * x))⁻¹) m ≠ 0 := (L.pow_ne H2)
  have hx3 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H1))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (d * X1⁻¹) m = X3 at *
  generalize P.pow (c * X2⁻¹) n = X4 at *
  generalize d ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  generalize P.pow (a + b * X4) p = X7 at *
  field_simp
  ring

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by
      simp [Supported, rule32.heads], fun E _ => rule32_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule4_nondegenerate : CRule := { rule4 with
  id := rule4.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "p")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "n"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "n"))
      (.gt (.var "b") (.int 0)))] }

noncomputable def rule4_nondegenerate.heads : List OSR.HeadSem := rule4.heads

theorem rule4_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule4_nondegenerate.conditions rule4_nondegenerate.body
        rule4_nondegenerate.result rule4_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule4_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule4_nondegenerate, rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [p] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [p] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := c * I.fn .sec (e + f * x)) (e := n + -1) (r := P.pow (c * I.fn .sec
      (e + f * x)) n * (c * I.fn .sec (e + f * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (c * I.fn .sec (e + f * x)) n * h)
  have hp2 := L.int_pow (v := b) (e := (k1 : 𝕜)) (r := b ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (c * I.fn .sec (e + f * x)) n ^ (-k1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (b * P.pow (c * I.fn .sec (e + f * x)) n) ^ (-k1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (b ^ k1)⁻¹ := by
    rw [show b * P.pow (c * I.fn .sec (e + f * x)) n = P.pow (c * I.fn .sec
        (e + f * x)) n * b by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := b * P.pow (c * I.fn .sec (e + f * x)) n) (e := p + -1 * (k1 : 𝕜)) (r :=
      P.pow (b * P.pow (c * I.fn .sec (e + f * x)) n) p * ((P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (b ^ k1)⁻¹)) 1 (-k1) H3 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (b * P.pow (c * I.fn .sec (e + f * x)) n) p := (show b * P.pow
      (c * I.fn .sec (e + f * x)) n = b * P.pow (c * I.fn .sec (e + f * x)) n by ring) ▸ H3
  have hl1 : P.powDefined (c * I.fn .sec (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) :=
      Mo.nested_one H2 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * n) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, n = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, n = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (c * I.fn .sec (e + f * x)) n ^ (-k1 - 1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.fn .sec (e + f * x)) n)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H2) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : b ^ (-k1 - 1) = (b ^ k1)⁻¹ * b⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (b * P.pow (c * I.fn .sec (e + f * x)) n) ^ (-k1 - 1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.fn .sec (e + f * x)) n)⁻¹ * ((b ^ k1)⁻¹ * b⁻¹) := by
    rw [show b * P.pow (c * I.fn .sec (e + f * x)) n = P.pow (c * I.fn .sec
        (e + f * x)) n * b by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := b * P.pow (c * I.fn .sec (e + f * x)) n) (e := p + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (b * P.pow (c * I.fn .sec (e + f * x)) n) p * ((P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.fn .sec (e + f * x)) n)⁻¹ * ((b ^ k1)⁻¹ * b⁻¹))) 1
      (-k1 - 1) H3 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := c * I.fn .sec (e + f * x)) (e := n * (p + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (c * I.fn .sec (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) * (c * I.fn .sec
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := c * I.fn .sec (e + f * x)) (e := n * p) (r := P.pow (c * I.fn .sec
      (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) * P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1) 1 k1 0 hl1 H2
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨H1, hp6.1⟩, ⟨⟨⟨hp2.1, ⟨H1, H2⟩, hp3.1⟩, ⟨H1, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.sec L.fn H1 rfl, fun _ => FnDeriv.sec L.fn H1 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (c * I.fn .sec (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (c * I.fn .sec (e + f * x)) n ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (c * I.fn .sec (e + f * x)) n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H2))
  have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .sec (e + f * x) * h)
  have hx5 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize P.pow (b * X2) p = X3 at *
  generalize b ^ k1 = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize P.pow (c * X1) (n * (p + -1 * (k1 : 𝕜))) = X6 at *
  generalize I.tan (e + f * x) = X7 at *
  field_simp
  ring

theorem rule4_nondegenerate_v2fractional_real : CRule.HoldsFX rule4_nondegenerate.heads
    rule4_nondegenerate .real :=
  ⟨by
      simp [Supported, rule4_nondegenerate.heads, rule4.heads],
        fun E _ => rule4_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.reduction (derivative% rule2) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have hs : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by tauto)
  have hb₀ : a + b * I.fn .sec (e + f * x) ^ 2 =
      b * I.tan (e + f * x) ^ 2 := by
    linear_combination hc.1 - b * L.fn.tan_sq_sec hs
  simp only [hb₀] at hF ⊢
  have ht := L.fn.tan_of _ hs
  refine ⟨by tauto, ?_⟩
  first
    | trivial
    | ring1
    | exact ⟨by tauto, by ring1⟩

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_reduction (Laws.realWith E)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_reduction (Laws.complexWith E)⟩

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have hs : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by tauto)
  have hb₀ : a + b * I.fn .sec (e + f * x) ^ 2 =
      b * I.tan (e + f * x) ^ 2 := by
    linear_combination hc.1 - b * L.fn.tan_sq_sec hs
  simp only [hb₀] at hF ⊢
  have ht := L.fn.tan_of _ hs
  obtain ⟨-, ⟨k, rfl⟩, -⟩ := hc
  have hp : P.powDefined (b * I.tan (e + f * x) ^ 2) k := by tauto
  have h₀ := L.pow.ne_zero _ _ hp
  have h₁ : b ≠ 0 := left_ne_zero_of_mul h₀
  have h₂ : I.tan (e + f * x) ≠ 0 := fun h => h₀ (by rw [h]; ring)
  have e₂ := L.pow.int_defined b k h₁
  have e₃ := L.pow.int_defined (I.tan (e + f * x)) (2 * k) h₂
  have e₄ := L.pow.pow_int (I.tan (e + f * x)) (2 * k)
  rw [show ((2 * k : ℤ) : 𝕜) = 2 * k by push_cast; rfl] at e₃ e₄
  refine ⟨by tauto, by tauto, ?_⟩
  rw [e₄, L.pow.pow_int, L.pow.pow_int, mul_zpow, zpow_mul, zpow_ofNat]
  ring

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_reduction (Laws.realWith E)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_reduction (Laws.complexWith E)⟩

end

end OSR.Rubi.S4_5_7
