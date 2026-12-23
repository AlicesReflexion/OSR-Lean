module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_5_2_1.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_2_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.int_pow (v := a + b * I.fn .csc (e + f * x)) (e := (k1 : 𝕜)) (r :=
      (a + b * I.fn .csc (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hn1 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : b ^ (-k2) = (b ^ k2)⁻¹ := zpow_shift (n := k2) H2 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k2 : 𝕜)) (r :=
      (-1 : 𝕜) ^ k2 * d ^ k2 * (a - b * I.fn .csc (e + f * x)) ^ k2 * (b ^ k2)⁻¹) k2
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
          (e + f * x)) * b ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * k2 = -k2 by ring, hz1])
  have hp3 := L.int_pow (v := -(a * d) / b) (e := (k2 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * a ^ k2 * d ^ k2 *
      (b ^ k2)⁻¹) k2 (H4)
      (by push_cast; ring) (by
      rw [show -(a * d) / b = (-1 : 𝕜) * a * d * b ^ (-1 : ℤ) by
          (field_simp <;> ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b, show
            (-1 : ℤ) * k2 = -k2 by ring, hz1])
  have hn2 : 1 + d * (-(a * d) / b)⁻¹ * I.fn .csc (e + f * x) ≠ 0 := by
    rw [show 1 + d * (-(a * d) / b)⁻¹ * I.fn .csc (e + f * x) = ((a - b * I.fn .csc (e + f * x))) /
        (a) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (hn1) (H1)
  have hz2 : a ^ (-k2) = (a ^ k2)⁻¹ := zpow_shift (n := k2) H1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := 1 + d * (-(a * d) / b)⁻¹ * I.fn .csc (e + f * x)) (e := (k2 : 𝕜))
      (r := (a - b * I.fn .csc (e + f * x)) ^ k2 * (a ^ k2)⁻¹) k2 (hn2)
      (by push_cast; ring) (by
      rw [show 1 + d * (-(a * d) / b)⁻¹ * I.fn .csc (e + f * x) = (a - b * I.fn .csc
          (e + f * x)) * a ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow,
            ← zpow_mul a, show (-1 : ℤ) * k2 = -k2 by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H4, H8⟩, hp4.1⟩, H8, hp1.1⟩, hp3.1, ?_⟩
  have hx1 : a ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx2 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H2)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize (a + b * X1) ^ k1 = X2 at *
  generalize (-1 : 𝕜) ^ k2 = X3 at *
  generalize d ^ k2 = X4 at *
  generalize (a - b * X1) ^ k2 = X5 at *
  generalize b ^ k2 = X6 at *
  generalize a ^ k2 = X7 at *
  field_simp

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_reduction Laws.real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule47_nondegenerate : CRule := { rule47 with
  id := rule47.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rule47_nondegenerate.heads : List OSR.HeadSem := rule47.heads

theorem rule47_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule47_nondegenerate.conditions rule47_nondegenerate.body
        rule47_nondegenerate.result rule47_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule47_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule47_nondegenerate, rule47, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "p" = p, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := p + -1) (r := P.pow (d * I.fn .sec
      (e + f * x)) p * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.fn .sec (e + f * x)) p * h)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.fn .sec (e + f * x)) p ^ (-k1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.fn .sec (e + f * x)) p) ^ (-k1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.fn .sec (e + f * x)) p = P.pow (d * I.fn .sec
        (e + f * x)) p * c by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.fn .sec (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.fn .sec (e + f * x)) p) n * ((P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.fn .sec (e + f * x)) p) n := (show c * P.pow
      (d * I.fn .sec (e + f * x)) p = c * P.pow (d * I.fn .sec (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) :=
      Mo.nested_one H4 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.fn .sec (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.fn .sec (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.fn .sec (e + f * x)) p = P.pow (d * I.fn .sec
        (e + f * x)) p * c by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.fn .sec (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.fn .sec (e + f * x)) p) n * ((P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.fn .sec (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.fn .sec
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := d * I.fn .sec (e + f * x)) (e := n * p) (r := P.pow (d * I.fn .sec
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H3, H2⟩, H3, hp6.1⟩, ⟨⟨⟨hp2.1, ⟨H3, H4⟩, hp3.1⟩, ⟨H3, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.sec L.fn H3 rfl, fun _ => FnDeriv.sec L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.fn .sec (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.fn .sec (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
      linear_combination I.fn .sec (e + f * x) * h)
  have hx5 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  generalize I.tan (e + f * x) = X8 at *
  field_simp
  ring

theorem rule47_nondegenerate_v2fractional_real : CRule.HoldsFX rule47_nondegenerate.heads
    rule47_nondegenerate .real :=
  ⟨by
      simp [Supported, rule47_nondegenerate.heads, rule47.heads],
        fun E _ => rule47_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

end

end OSR.Rubi.S4_5_2_1
