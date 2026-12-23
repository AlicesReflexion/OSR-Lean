module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_7.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  ⟨by simp [Supported, rule47.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real :=
  ⟨by simp [Supported, rule54.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  ⟨by simp [Supported, rule54.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule55_v2fractional_real : CRule.HoldsFX rule55.heads rule55 .real :=
  ⟨by simp [Supported, rule55.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex :=
  ⟨by simp [Supported, rule55.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule62_v2fractional_real : CRule.HoldsFX rule62.heads rule62 .real :=
  ⟨by simp [Supported, rule62.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule62_v2fractional_complex : CRule.HoldsFX rule62.heads rule62 .complex :=
  ⟨by simp [Supported, rule62.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule69_v2fractional_real : CRule.HoldsFX rule69.heads rule69 .real :=
  ⟨by simp [Supported, rule69.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule69_v2fractional_complex : CRule.HoldsFX rule69.heads rule69 .complex :=
  ⟨by simp [Supported, rule69.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule40_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule40)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule40, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
  obtain ⟨H1, H2⟩ := hF
  have hp1 := L.shift (v := c * I.sin (e + f * x)) (e := n + -1) (r := P.pow (c * I.sin
      (e + f * x)) n * (c * I.sin (e + f * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination P.pow (c * I.sin (e + f * x)) n * h)
  have hp2 := L.int_pow (v := b) (e := (k1 : 𝕜)) (r := b ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (c * I.sin (e + f * x)) n ^ (-k1) = (P.pow (c * I.sin (e + f * x)) n ^ k1)⁻¹ :=
      zpow_shift (n := k1) (L.pow_ne H1) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (b * P.pow (c * I.sin (e + f * x)) n) ^ (-k1) = (P.pow (c * I.sin
      (e + f * x)) n ^ k1)⁻¹ * (b ^ k1)⁻¹ := by
    rw [show b * P.pow (c * I.sin (e + f * x)) n = P.pow (c * I.sin (e + f * x)) n * b by
        ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := b * P.pow (c * I.sin (e + f * x)) n) (e := p + -1 * (k1 : 𝕜)) (r :=
      P.pow (b * P.pow (c * I.sin (e + f * x)) n) p * ((P.pow (c * I.sin (e + f * x)) n ^ k1)⁻¹ *
      (b ^ k1)⁻¹)) 1 (-k1) H2 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (b * P.pow (c * I.sin (e + f * x)) n) p := (show b * P.pow (c * I.sin
      (e + f * x)) n = b * P.pow (c * I.sin (e + f * x)) n by ring) ▸ H2
  have hl1 : P.powDefined (c * I.sin (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) := Mo.nested_one H1 hd1
      (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0, by
      push_cast; linear_combination (1 * n) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
        (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, n = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
        ((-k1)) * j + 0, by
        push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
          (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
          hz⟩ => (em (∃ j : ℤ, n = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
          by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
          (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (c * I.sin (e + f * x)) n ^ (-k1 - 1) = (P.pow (c * I.sin
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.sin (e + f * x)) n)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H1) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : b ^ (-k1 - 1) = (b ^ k1)⁻¹ * b⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (b * P.pow (c * I.sin (e + f * x)) n) ^ (-k1 - 1) = (P.pow (c * I.sin
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.sin (e + f * x)) n)⁻¹ * ((b ^ k1)⁻¹ * b⁻¹) := by
    rw [show b * P.pow (c * I.sin (e + f * x)) n = P.pow (c * I.sin (e + f * x)) n * b by
        ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := b * P.pow (c * I.sin (e + f * x)) n) (e := p + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (b * P.pow (c * I.sin (e + f * x)) n) p * ((P.pow (c * I.sin
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.sin (e + f * x)) n)⁻¹ * ((b ^ k1)⁻¹ * b⁻¹))) 1
      (-k1 - 1) H2 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := c * I.sin (e + f * x)) (e := n * (p + -1 * (k1 : 𝕜)) + -1) (r := P.pow
      (c * I.sin (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) * (c * I.sin (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := c * I.sin (e + f * x)) (e := n * p) (r := P.pow (c * I.sin
      (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) * P.pow (c * I.sin (e + f * x)) n ^ k1) 1 k1 0 hl1 H1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨hp6.1, ⟨⟨hp2.1, H1, hp3.1⟩, hl1, (L.pow_ne hl1)⟩, fun ψ => ?_⟩
  have hx1 : P.pow (c * I.sin (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (c * I.sin (e + f * x)) n ≠ 0 := (L.pow_ne H1)
  have hx3 : P.pow (c * I.sin (e + f * x)) n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H1))
  have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.sin (e + f * x) * h)
  have hn4 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination c * h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize P.pow (b * X2) p = X3 at *
  generalize b ^ k1 = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize P.pow (c * X1) (n * (p + -1 * (k1 : 𝕜))) = X6 at *
  generalize I.cos (e + f * x) = X7 at *
  field_simp
  ring

theorem rule40_v2fractional_real : CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨by
      simp [Supported, rule40.heads], fun E _ => rule40_reduction (Laws.realWith E)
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
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.cot_ne _ H1)
  have hn1 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) = I.cos (e + f * x) * (d / I.sin
        (e + f * x)) by
        (generalize I.cos (e + f * x) = X2 at *; generalize I.sin
          (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : I.cos (e + f * x) ^ (-k1) = (I.cos (e + f * x) ^ k1)⁻¹ := zpow_shift (n := k1) hn1
      (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) = d * (I.cos (e + f * x) / I.sin
        (e + f * x)) by
        (generalize I.cos (e + f * x) = X2 at *; generalize I.sin
          (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz2 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) hn2 (-1) 0 (by ring) (by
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
      have hz0 : I.cos (e + f * x) ≠ 0 := hn1; have hz1 : d ≠ 0 := hn2; have hz2 : I.sin
        (e + f * x) ≠ 0 := (L.fn.cot_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ * d⁻¹) (e := m + -1 *
      (k1 : 𝕜)) (r := (P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m * ((I.cos
      (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : I.cos (e + f * x) ^ (-k1 - 1) = (I.cos (e + f * x) ^ k1)⁻¹ * (I.cos (e + f * x))⁻¹ :=
      zpow_shift (n := k1) hn1 (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : d ^ (-k1 - 1) = (d ^ k1)⁻¹ * d⁻¹ := zpow_shift (n := k1) hn2 (-1) (-1) (by ring)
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
  refine ⟨⟨⟨⟨(L.fn.tan_of _ hn1), hn2⟩, hp5.1⟩, H3, H4⟩, ⟨⟨⟨H1, hp1.1⟩, ⟨(L.fn.tan_of _ hn1), hn2⟩,
      hp2.1⟩, fun _ => FnDeriv.cot L.fn H1 rfl, fun _ => FnDeriv.tan L.fn (L.fn.tan_of _ hn1) rfl⟩,
      fun ψ => ?_⟩
  have hx2 : P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx5 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.cot_ne _ H1))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (d * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (c * X1) n = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize d ^ k1 = X6 at *
  generalize X1 ^ k1 = X7 at *
  generalize P.pow (a + b * X4) p = X8 at *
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
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H1)
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show d * (I.cos (e + f * x))⁻¹ = d * (1 / I.cos (e + f * x)) by
        (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (d * (I.cos (e + f * x))⁻¹) ^ (-k1) = (d ^ k1)⁻¹ * I.cos (e + f * x) ^ k1 := by
    rw [show d * (I.cos (e + f * x))⁻¹ = d * I.cos (e + f * x) ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos
          (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring, hz1]
  have hp1 := L.shift (v := d * (I.cos (e + f * x))⁻¹) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (d *
      (I.cos (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.cos (e + f * x) ^ k1)) 1 (-k1) H2 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hm1 : PowerIs P (I.cos (e + f * x) * d⁻¹) (m + -1 * (k1 : 𝕜)) ((P.pow (d * (I.cos
      (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.cos (e + f * x) ^ k1))⁻¹) := (Mo.inv hp1).congr
      (by
      have hz0 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H1); have hz1 : d ≠ 0 :=
        hn1; first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := I.cos (e + f * x) * d⁻¹) (e := m + -1 * (k1 : 𝕜)) (r := (P.pow (d *
      (I.cos (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.cos (e + f * x) ^ k1))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : d ^ (-k1 - 1) = (d ^ k1)⁻¹ * d⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : I.cos (e + f * x) ^ (k1 + 1) = I.cos (e + f * x) ^ k1 * I.cos (e + f * x) :=
      zpow_shift (n := k1) (L.fn.sec_ne _ H1) 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (d * (I.cos (e + f * x))⁻¹) ^ (-k1 - 1) = (d ^ k1)⁻¹ * d⁻¹ * (I.cos
      (e + f * x) ^ k1 * I.cos (e + f * x)) := by
    rw [show d * (I.cos (e + f * x))⁻¹ = d * I.cos (e + f * x) ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos
          (e + f * x)), show (-1 : ℤ) * (-k1 - 1) = k1 + 1 by ring, hz2, hz3]
  have hp3 := L.shift (v := d * (I.cos (e + f * x))⁻¹) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (d * (I.cos (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * d⁻¹ * (I.cos (e + f * x) ^ k1 * I.cos
      (e + f * x)))) 1 (-k1 - 1) H2 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := I.cos (e + f * x) * d⁻¹) (e := m + -1 * (k1 : 𝕜) + -1) (r := (P.pow
      (d * (I.cos (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.cos (e + f * x) ^ k1))⁻¹ * (I.cos
      (e + f * x) * d⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz4 : I.cos (e + f * x) ^ (-k1) = (I.cos (e + f * x) ^ k1)⁻¹ := zpow_shift (n := k1)
      (L.fn.sec_ne _ H1) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (I.cos (e + f * x) * d⁻¹) ^ (-k1) = (I.cos (e + f * x) ^ k1)⁻¹ * d ^ k1 := by
    rw [show I.cos (e + f * x) * d⁻¹ = I.cos (e + f * x) * d ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul d, show
          (-1 : ℤ) * (-k1) = k1 by ring, hz4]
  have hp5 := L.shift (v := I.cos (e + f * x) * d⁻¹) (e := -1 * m) (r := (P.pow (d * (I.cos
      (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.cos (e + f * x) ^ k1))⁻¹⁻¹ * ((I.cos
      (e + f * x) ^ k1)⁻¹ * d ^ k1)) (-1) (-k1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨hn1, hp5.1⟩, H3, H4⟩, ⟨⟨⟨H1, hp1.1⟩, hn1, hp2.1⟩, fun _ => FnDeriv.sec L.fn H1 rfl⟩,
      fun ψ => ?_⟩
  have hx2 : P.pow (d * (I.cos (e + f * x))⁻¹) m ≠ 0 := (L.pow_ne H2)
  have hx3 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.sec_ne _ H1))
  have hx4 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (d * X1⁻¹) m = X3 at *
  generalize P.pow (c * X2) n = X4 at *
  generalize d ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  generalize P.pow (a + b * X4) p = X7 at *
  field_simp
  ring

theorem rule72_v2fractional_real : CRule.HoldsFX rule72.heads rule72 .real :=
  ⟨by
      simp [Supported, rule72.heads], fun E _ => rule72_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

theorem rule74_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule74.conditions rule74.body rule74.result rule74.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule74)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule74, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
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
  refine ⟨⟨⟨hn1, hp5.1⟩, H3, H4⟩, ⟨⟨⟨H1, hp1.1⟩, hn1, hp2.1⟩, fun _ => FnDeriv.csc L.fn H1 rfl⟩,
      fun ψ => ?_⟩
  have hx2 : P.pow (d * (I.sin (e + f * x))⁻¹) m ≠ 0 := (L.pow_ne H2)
  have hx3 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H1))
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (d * X1⁻¹) m = X2 at *
  generalize P.pow (c * X1) n = X3 at *
  generalize d ^ k1 = X4 at *
  generalize X1 ^ k1 = X5 at *
  generalize P.pow (a + b * X3) p = X6 at *
  generalize I.cos (e + f * x) = X7 at *
  field_simp
  ring

theorem rule74_v2fractional_real : CRule.HoldsFX rule74.heads rule74 .real :=
  ⟨by
      simp [Supported, rule74.heads], fun E _ => rule74_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule8_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.reduction (derivative% rule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
  have hb₀ : a + b * I.sin (e + f * x) ^ 2 =
      a * I.cos (e + f * x) ^ 2 := by
    linear_combination I.sin (e + f * x) ^ 2 * hc.1 - a * L.fn.sq (e + f * x)
  simp only [hb₀] at hF ⊢
  refine ⟨by tauto, ?_⟩
  first
    | trivial
    | ring1
    | exact ⟨by tauto, by ring1⟩

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_reduction (Laws.realWith E)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_reduction (Laws.complexWith E)⟩

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.reduction (derivative% rule7) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
  have hb₀ : a + b * I.sin (e + f * x) ^ 2 =
      a * I.cos (e + f * x) ^ 2 := by
    linear_combination I.sin (e + f * x) ^ 2 * hc.1 - a * L.fn.sq (e + f * x)
  simp only [hb₀] at hF ⊢
  obtain ⟨-, ⟨k, rfl⟩, -⟩ := hc
  have hp : P.powDefined (a * I.cos (e + f * x) ^ 2) k := by tauto
  have h₀ := L.pow.ne_zero _ _ hp
  have h₁ : a ≠ 0 := left_ne_zero_of_mul h₀
  have h₂ : I.cos (e + f * x) ≠ 0 := fun h => h₀ (by rw [h]; ring)
  have e₂ := L.pow.int_defined a k h₁
  have e₃ := L.pow.int_defined (I.cos (e + f * x)) (2 * k) h₂
  have e₄ := L.pow.pow_int (I.cos (e + f * x)) (2 * k)
  rw [show ((2 * k : ℤ) : 𝕜) = 2 * k by push_cast; rfl] at e₃ e₄
  refine ⟨by tauto, by tauto, ?_⟩
  rw [e₄, L.pow.pow_int, L.pow.pow_int, mul_zpow, zpow_mul, zpow_ofNat]
  ring

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_reduction (Laws.realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_reduction (Laws.complexWith E)⟩

end

end OSR.Rubi.S4_1_7
