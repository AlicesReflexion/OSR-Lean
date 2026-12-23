module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_5_11.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_11

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule13_nondegenerate : CRule := { rule13 with
  id := rule13.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "m")])), .or (.int (.var "m")) (.gt (.var "e")
      (.int 0))] }

noncomputable def rule13_nondegenerate.heads : List OSR.HeadSem := rule13.heads

theorem rule13_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions rule13_nondegenerate.body
        rule13_nondegenerate.result rule13_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule13_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule13_nondegenerate, rule13, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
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
  obtain ⟨H1, ⟨H2, H3⟩, H4⟩ := hF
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
  refine ⟨⟨hp6.1, ⟨H2, H3⟩, H4⟩, ⟨⟨hp1.1, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H1))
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
  generalize I.fn .sec (c + d * X2) = X6 at *
  generalize P.pow (a + b * X6) p = X7 at *
  field_simp
  ring

theorem rule13_nondegenerate_v2fractional_real : CRule.HoldsFX rule13_nondegenerate.heads
    rule13_nondegenerate .real :=
  ⟨by
      simp [Supported, rule13_nondegenerate.heads, rule13.heads],
        fun E _ => rule13_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

def rule14_nondegenerate : CRule := { rule14 with
  id := rule14.id ++ "_nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "m")])), .or (.int (.var "m")) (.gt (.var "e")
      (.int 0))] }

noncomputable def rule14_nondegenerate.heads : List OSR.HeadSem := rule14.heads

theorem rule14_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule14_nondegenerate.conditions rule14_nondegenerate.body
        rule14_nondegenerate.result rule14_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule14_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule14_nondegenerate, rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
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
  obtain ⟨H1, ⟨H2, H3⟩, H4⟩ := hF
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
  refine ⟨⟨hp6.1, ⟨H2, H3⟩, H4⟩, ⟨⟨hp1.1, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H1))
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
  generalize I.fn .csc (c + d * X2) = X6 at *
  generalize P.pow (a + b * X6) p = X7 at *
  field_simp
  ring

theorem rule14_nondegenerate_v2fractional_real : CRule.HoldsFX rule14_nondegenerate.heads
    rule14_nondegenerate .real :=
  ⟨by
      simp [Supported, rule14_nondegenerate.heads, rule14.heads],
        fun E _ => rule14_nondegenerate_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

end

end OSR.Rubi.S4_5_11
