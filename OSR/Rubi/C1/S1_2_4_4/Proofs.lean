module

public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LinearCombination
public import OSR.Rubi.C1.S1_2_4_4.Stated
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_4_4

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule18_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule18.x rule18.conditions rule18.body rule18.result
      rule18.integrals rule18.substs :=
  antiderivSubstHoldsF_affine K "u0" "u1" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 3) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow .linear_self (.var rfl) (by decide)) (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.pow .linear_self (.of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl))
    (by decide) rfl (by simp [DefinedF]) (by simp [evalF, show rule18.x = "x" from rfl])) (by
    decide))))) (.pow (.app2 _ (.app2 _ (.app2 _ (.var rfl) (.pow .linear_self (.var rfl) (by
    decide))) (.app2 _ (.var rfl) (.pow .linear_self (.var rfl) (by decide)))) (.app2 _ (.var rfl)
    (.pow .linear_self (.of_eq (hc _ (List.mem_of_getElem? (i := 1) rfl)) (by decide) rfl (by simp
    [DefinedF]) (by simp [evalF, show rule18.x = "x" from rfl])) (by decide)))) (.var rfl) (by
    decide))

theorem rule18_fractional_real : CRule.HoldsF rule18 .real :=
  rule18_substF PowerCalc.real PowerAlg.real

theorem rule18_fractional_complex : CRule.HoldsF rule18 .complex :=
  rule18_substF PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.reduction (derivative% rule2) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, ⟨k1, rfl⟩, Hg1, Hg2, -, -, Ho2, H2, H3, H4, H5, H6, H7, H8, H9, H10,
      H11, H12⟩ := hc
  obtain ⟨⟨H13, H14⟩, ⟨⟨H15, H16⟩, H17⟩, H18⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H15 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H16)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H13) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H15 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H13) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz2
  have hp6 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H15 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H13))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H13) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz3
  have hp9 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H15 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := x) (e := (k1 : 𝕜) + m) (r := P.pow x m * x ^ k1) 1 k1 H13 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H18 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H18 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp12 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H18 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp11.2, hp12.2]
  refine ⟨⟨⟨hp10.1, hp1.1⟩, ⟨⟨H15, hp2.1⟩, hp3.1⟩, hp12.1⟩, ⟨⟨⟨⟨hp4.1, hp1.1⟩, ⟨⟨H15, hp2.1⟩,
      hp3.1⟩, H18⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H15)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H18)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2) = D1 at *
  generalize eD2 : m + p * q + 1 = D2 at *
  generalize eD3 : m + p * q + ((k1 : 𝕜) + -1 * q) * (2 * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_reduction Laws.real

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_reduction Laws.complex

theorem rule3_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.reduction (derivative% rule3) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨Ho1, -, -, -, Hg1, rfl, ⟨k1, hi1⟩, Hg2, Ho2, H1, H2, H3, H4, H5, H6, H7, H8, H9,
      H10⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H12 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H12 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz1
  have hp7 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H12 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H12 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + m) (r := P.pow x m * x ^ k1) 1 k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H15 ⊢
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + -1 * 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp10.2, hp11.2]
  refine ⟨⟨⟨hp9.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp11.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, H15⟩,
      mul_ne_zero (H1) (H2)⟩, mul_ne_zero (H1) (H2)⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H12)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H15)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : a * (X2⁻¹ * X3) + c * (X2 * X3) = D1 at *
  generalize eD2 : m + p * (-r + (k1 : 𝕜)) + 1 = D2 at *
  generalize eD3 : m + p * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2
      * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule3_fractional_real : rule3.HoldsF .real := rule3_reduction Laws.real

theorem rule3_fractional_complex : rule3.HoldsF .complex := rule3_reduction Laws.complex

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction (derivative% rule4) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, ⟨k1, rfl⟩, Hg1, Ho2, -, -, Ho3, H2, H3, H4, H5, H6, H7, H8, H9,
      H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, ⟨⟨H13, H14⟩, H15⟩, H16⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H13 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H13 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb3 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz2
  have hp4 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow x m * ((x ^ k1)⁻¹
      * x)) 1 (1 - k1) H11 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb4 : x ^ (-k1) = (x ^ k1)⁻¹ := hz3
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H11 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hz4 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb5 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz4
  have hp6 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H13 rfl
      (by push_cast; ring) (by rw [hb5]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz4)
  have hz5 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb6 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz5
  have hp9 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H13 rfl
      (by push_cast; ring) (by rw [hb6]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H11 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H16 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))) 1 1 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp12 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p) 1 0 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp11.2, hp12.2]
  have hn1 : q - (k1 : 𝕜) ≠ 0 := fun h => H5 (by linear_combination -1 * h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn4 : ((k1 : 𝕜) + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show ((k1 : 𝕜) + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (q - (k1 : 𝕜)) * (4 * a
        * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) (hn3)
  refine ⟨⟨⟨hp10.1, hp1.1⟩, ⟨⟨H13, hp2.1⟩, hp3.1⟩, hp11.1⟩, ⟨⟨⟨⟨hp4.1, hp1.1⟩, ⟨⟨H13, hp2.1⟩,
      hp3.1⟩, hp11.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H13)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : (k1 : 𝕜) + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule4_fractional_real : rule4.HoldsF .real := rule4_reduction Laws.real .real

theorem rule4_fractional_complex : rule4.HoldsF .complex := rule4_reduction Laws.complex .complex

theorem rule5_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.reduction (derivative% rule5) rfl (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨Ho1, -, -, Ho2, rfl, ⟨k1, hi1⟩, Hg1, Ho3, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb2 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp3 := L.shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜) + r) + 1) (r := P.pow x m
      * ((x ^ k1)⁻¹ * x)) 1 (1 - k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp5 := L.shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜) + r) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz3
  have hp7 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜) + r)) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H13 ⊢
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1 + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp10.2, hp11.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * c * (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (p + 1) ≠ 0 := by
    rw [show 2 * a * c * (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (p + 1) = 2 * a * c * r
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H7)) (H4)) (hn1)
  refine ⟨⟨⟨hp9.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp10.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp10.1⟩,
      hn2⟩, hn2⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H10)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn3 : -r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜)) ≠ 0 := fun h => H4 (by linear_combination h)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : -r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜)) = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule5_fractional_real : rule5.HoldsF .real := rule5_reduction Laws.real .real

theorem rule5_fractional_complex : rule5.HoldsF .complex := rule5_reduction Laws.complex .complex

theorem rule6_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.reduction (derivative% rule6) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, ⟨k1, rfl⟩, Hg1, Hg2, -, -, Ho2, H2, H3, H4, H5, H6, H7, H8, H9, H10,
      H11, H12⟩ := hc
  obtain ⟨⟨H13, H14⟩, ⟨⟨H15, H16⟩, H17⟩, H18⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H15 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H16)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H13) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H15 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H13) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz2
  have hp6 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H15 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H13))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H13) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz3
  have hp9 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H15 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift₂ (v := x) (e := m + q) (r := P.pow x m * P.pow x q) 1 1 0 H13 H15
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H18 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H18 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp12 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H18 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp11.2, hp12.2]
  refine ⟨⟨⟨hp10.1, hp1.1⟩, ⟨⟨H15, hp2.1⟩, hp3.1⟩, hp12.1⟩, ⟨⟨⟨⟨hp4.1, hp1.1⟩, ⟨⟨H15, hp2.1⟩,
      hp3.1⟩, H18⟩, mul_ne_zero (mul_ne_zero (H11) (H2)) (H3)⟩,
      mul_ne_zero (mul_ne_zero (H11) (H2)) (H3)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H15)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H18)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2) = D1 at *
  generalize eD2 : m + p * (2 * (k1 : 𝕜) + -1 * q) + 1 = D2 at *
  generalize eD3 : m + p * q + ((k1 : 𝕜) + -1 * q) * (2 * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_reduction Laws.real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_reduction Laws.complex

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.reduction (derivative% rule7) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨Ho1, -, -, Hg1, rfl, ⟨k1, hi1⟩, Hg2, Ho2, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10,
      H11⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H12, H13⟩, ⟨H14, H15⟩, H16⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H13 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H13 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz1
  have hp7 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H13 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H13 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift₂ (v := x) (e := m + (-r + (k1 : 𝕜))) (r := P.pow x m * (P.pow x r)⁻¹
      * x ^ k1) 1 (-1) k1 H12 H13
      rfl (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H16 ⊢
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))⁻¹) 1 (-1) H16 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + -1 * 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))⁻¹) 1 (-1) H16 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp10.2, hp11.2]
  have hn1 : m + p * r + p * (k1 : 𝕜) + r + 1 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : m + p * r + p * (k1 : 𝕜) + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn3 : (m + p * (2 * (-r + (k1 : 𝕜) + r) + -1 * (-r + (k1 : 𝕜))) + 1) * (m + p
      * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2 * p + 1) + 1) ≠ 0 := by
    rw [show (m + p * (2 * (-r + (k1 : 𝕜) + r) + -1 * (-r + (k1 : 𝕜))) + 1) * (m + p
        * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2
        * p + 1) + 1) = (m + p * r + p * (k1 : 𝕜) + r + 1) * (m + p * r + p * (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨⟨hp9.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp11.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, H16⟩, hn3⟩,
      hn3⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H13)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H12))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H16)
  have hn4 : m + p * (2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : a * (X2⁻¹ * X3) + c * (X2 * X3) = D1 at *
  generalize eD2 : m + p * (2 * (-r + (k1 : 𝕜) + r) + -1 * (-r + (k1 : 𝕜))) + 1 = D2 at *
  generalize eD3 : m + p * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2
      * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule7_fractional_real : rule7.HoldsF .real := rule7_reduction Laws.real

theorem rule7_fractional_complex : rule7.HoldsF .complex := rule7_reduction Laws.complex

theorem rule8_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.reduction (derivative% rule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, ⟨k1, rfl⟩, Hg1, Ho2, -, -, Ho3, H2, H3, H4, H5, H6, H7, H8, H9,
      H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, ⟨⟨H13, H14⟩, H15⟩, H16⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H13 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H13 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift₂ (v := x) (e := m + -1 * q + 1) (r := P.pow x m * (P.pow x q)⁻¹
      * x) 1 (-1) 1 H11 H13
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift₂ (v := x) (e := m + -1 * q + 1 + -1) (r := P.pow x m
      * (P.pow x q)⁻¹) 1 (-1) 0 H11 H13
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz2
  have hp6 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H13 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz3
  have hp9 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H13 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift₂ (v := x) (e := m + -1 * q) (r := P.pow x m * (P.pow x q)⁻¹) 1 (-1) 0 H11 H13
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H16 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))) 1 1 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp12 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p) 1 0 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp11.2, hp12.2]
  have hn1 : q - (k1 : 𝕜) ≠ 0 := fun h => H5 (by linear_combination -1 * h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn4 : a * ((k1 : 𝕜) + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * ((k1 : 𝕜) + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (q - (k1 : 𝕜)) * (4
        * a * c - b ^ 2) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn2)) (H6)) (hn3)
  refine ⟨⟨⟨hp10.1, hp1.1⟩, ⟨⟨H13, hp2.1⟩, hp3.1⟩, hp11.1⟩, ⟨⟨⟨⟨hp4.1, hp1.1⟩, ⟨⟨H13, hp2.1⟩,
      hp3.1⟩, hp11.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H13)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : (k1 : 𝕜) + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_reduction Laws.real .real

theorem rule8_fractional_complex : rule8.HoldsF .complex := rule8_reduction Laws.complex .complex

theorem rule9_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.reduction (derivative% rule9) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨Ho1, -, -, Ho2, rfl, ⟨k1, hi1⟩, Hg1, Ho3, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb2 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp3 := L.shift₂ (v := x) (e := m + -1 * (-r + (k1 : 𝕜)) + 1) (r := P.pow x m * P.pow x r
      * ((x ^ k1)⁻¹ * x)) 1 1 (1 - k1) H9 H10
      rfl (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp5 := L.shift₂ (v := x) (e := m + -1 * (-r + (k1 : 𝕜)) + 1 + -1) (r := P.pow x m
      * P.pow x r * (x ^ k1)⁻¹) 1 1 (-k1) H9 H10
      rfl (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz3
  have hp7 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift₂ (v := x) (e := m + -1 * (-r + (k1 : 𝕜))) (r := P.pow x m * P.pow x r
      * (x ^ k1)⁻¹) 1 1 (-k1) H9 H10
      rfl (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H13 ⊢
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1 + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp10.2, hp11.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * c * (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (p + 1) ≠ 0 := by
    rw [show 2 * a * c * (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (p + 1) = 2 * a * c * r
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H7)) (H4)) (hn1)
  refine ⟨⟨⟨hp9.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp10.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp10.1⟩,
      hn2⟩, hn2⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H10)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn3 : -r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜)) ≠ 0 := fun h => H4 (by linear_combination h)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : -r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜)) = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_reduction Laws.real .real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_reduction Laws.complex .complex

theorem rule10_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.reduction (derivative% rule10) rfl (by decide) fun env hc x hF => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, ⟨k1, rfl⟩, Hg1, Ho2, Ho3, -, -, Ho4, H2, H3, H4, H5, H6, H7, H8, H9,
      H10, H11⟩ := hc
  obtain ⟨⟨H12, H13⟩, ⟨⟨H14, H15⟩, H16⟩, H17⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H14 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H12) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H14 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H12) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb3 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz2
  have hp4 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow x m * ((x ^ k1)⁻¹
      * x)) 1 (1 - k1) H12 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H12) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb4 : x ^ (-k1) = (x ^ k1)⁻¹ := hz3
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H12 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz4)
  have hz5 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H12) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb5 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz5
  have hp8 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H14 rfl
      (by push_cast; ring) (by rw [hb5]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift₂ (v := x) (e := m + -1 * (k1 : 𝕜) + q) (r := P.pow x m * P.pow x q
      * (x ^ k1)⁻¹) 1 1 (-k1) H12 H14
      rfl (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H17 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))) 1 1 H17 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p) 1 0 H17 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp10.2, hp11.2]
  refine ⟨⟨⟨hp9.1, hp1.1⟩, ⟨⟨H14, hp2.1⟩, hp3.1⟩, H17⟩, ⟨⟨⟨hp4.1, ⟨⟨H14, hp2.1⟩, hp3.1⟩, hp10.1⟩,
      mul_ne_zero (H10) (H2)⟩, mul_ne_zero (H10) (H2)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H14)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H12))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : m + p * q + ((k1 : 𝕜) + -1 * q) * (2 * p + 1) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule10_fractional_real : rule10.HoldsF .real := rule10_reduction Laws.real

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_reduction Laws.complex

theorem rule11_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.reduction (derivative% rule11) rfl (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨Ho1, -, -, -, Ho2, Ho3, rfl, ⟨k1, hi1⟩, Hg1, Ho4, H1, H2, H3, H4, H5, H6, H7, H8,
      H9⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb2 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp3 := L.shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜) + r) + 1) (r := P.pow x m
      * ((x ^ k1)⁻¹ * x)) 1 (1 - k1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp4 := L.shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜) + r) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H10 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz3
  have hp5 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H11 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H11 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift₂ (v := x) (e := m + -1
      * (-r + (k1 : 𝕜) + r) + (-r + (k1 : 𝕜))) (r := P.pow x m * (P.pow x r)⁻¹) 1 (-1) 0 H10 H11
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H14 ⊢
  have hp9 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1 + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp9.2, hp10.2]
  refine ⟨⟨⟨hp7.1, hp8.1⟩, ⟨hp1.1, hp2.1⟩, H14⟩, ⟨⟨⟨hp3.1, ⟨hp1.1, hp2.1⟩, hp9.1⟩,
      mul_ne_zero (H8) (H1)⟩, mul_ne_zero (H8) (H1)⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H11)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : m + p * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2
      * p + 1) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_reduction Laws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_reduction Laws.complex

theorem rule12_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.reduction (derivative% rule12) rfl (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, ⟨k1, rfl⟩, Hg1, -, -, -, -, -, Ho2, H2, H3, H4, H5, H6, H7, H8, H9,
      H10, H11⟩ := hc
  obtain ⟨⟨H12, H13⟩, ⟨⟨H14, H15⟩, H16⟩, H17⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H14 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H12) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H14 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift₂ (v := x) (e := m + -1 * q + 1) (r := P.pow x m * (P.pow x q)⁻¹
      * x) 1 (-1) 1 H12 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift₂ (v := x) (e := m + -1 * q + 1 + -1) (r := P.pow x m
      * (P.pow x q)⁻¹) 1 (-1) 0 H12 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H12) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz3
  have hp8 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H14 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift₂ (v := x) (e := m + (k1 : 𝕜) + -1 * q) (r := P.pow x m * (P.pow x q)⁻¹
      * x ^ k1) 1 (-1) k1 H12 H14
      rfl (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H17 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))) 1 1 H17 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p) 1 0 H17 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp10.2, hp11.2]
  refine ⟨⟨⟨hp9.1, hp1.1⟩, ⟨⟨H14, hp2.1⟩, hp3.1⟩, H17⟩, ⟨⟨⟨hp4.1, ⟨⟨H14, hp2.1⟩, hp3.1⟩, hp10.1⟩,
      mul_ne_zero (H7) (H2)⟩, mul_ne_zero (H7) (H2)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H14)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : m + p * q + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule12_fractional_real : rule12.HoldsF .real := rule12_reduction Laws.real

theorem rule12_fractional_complex : rule12.HoldsF .complex := rule12_reduction Laws.complex

theorem rule13_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.reduction (derivative% rule13) rfl (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨Ho1, -, -, -, rfl, ⟨k1, hi1⟩, Hg1, -, -, Ho2, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb2 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp3 := L.shift₂ (v := x) (e := m + -1 * (-r + (k1 : 𝕜)) + 1) (r := P.pow x m * P.pow x r
      * ((x ^ k1)⁻¹ * x)) 1 1 (1 - k1) H10 H11
      rfl (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp4 := L.shift₂ (v := x) (e := m + -1 * (-r + (k1 : 𝕜)) + 1 + -1) (r := P.pow x m
      * P.pow x r * (x ^ k1)⁻¹) 1 1 (-k1) H10 H11
      rfl (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz3
  have hp5 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H11 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H11 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift₂ (v := x) (e := m + (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x m * P.pow x r) 1 1 0 H10 H11
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H14 ⊢
  have hp9 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1 + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp9.2, hp10.2]
  refine ⟨⟨⟨hp7.1, hp8.1⟩, ⟨hp1.1, hp2.1⟩, H14⟩, ⟨⟨⟨hp3.1, ⟨hp1.1, hp2.1⟩, hp9.1⟩,
      mul_ne_zero (H6) (H1)⟩, mul_ne_zero (H6) (H1)⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H11)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : m + p * (-r + (k1 : 𝕜)) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule13_fractional_real : rule13.HoldsF .real := rule13_reduction Laws.real

theorem rule13_fractional_complex : rule13.HoldsF .complex := rule13_reduction Laws.complex

end

end OSR.Rubi.S1_2_4_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_4_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, H13⟩, ⟨⟨H14, H15⟩, H16⟩, H17⟩ := hF
  have hp1 := L.shift₂ (v := x) (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹
      * P.pow x n ^ 2) (-1) 2 0 H14 H15
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift₂ (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H15 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift₂ (v := x) (e := 2 * (n + -1 * q)) (r := P.pow x n ^ 2
      * (P.pow x q ^ 2)⁻¹) 2 (-2) 0 H15 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp4 := L.shift₂ (v := x) (e := m + (k1 : 𝕜) * q) (r := P.pow x m
      * P.pow x q ^ k1) 1 k1 0 H12 H14
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H17 ⊢
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H14)
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
      * a ≠ 0 := fun h => (L.pow.ne_zero _ _ H17) (by
    rw [show a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2) = (P.pow x n ^ 2
        * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2 * a)
        * (1 / P.pow x q) by (generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring), h, zero_mul])
  have hz1 : P.pow x q ^ (-k1) = (P.pow x q ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H14) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2)) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * P.pow x q
      * b + P.pow x q ^ 2 * a) ^ k1 * (P.pow x q ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H17)
      (by ring) (by
      rw [show a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
          * P.pow x n ^ 2) = (P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2 * a)
          * P.pow x q ^ (-1 : ℤ) by (generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2 * (P.pow x q ^ 2)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
        * (P.pow x q ^ 2)⁻¹) = ((P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
        * a)) / (P.pow x q ^ 2) by (generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H14))
  have hz2 : P.pow x q ^ (-(2
      * k1)) = ((P.pow x q ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow_ne H14) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp6 := L.int_pow (v := a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
      * (P.pow x q ^ 2)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * P.pow x q
      * b + P.pow x q ^ 2 * a) ^ k1 * ((P.pow x q ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
          * (P.pow x q ^ 2)⁻¹) = (P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
          * a) * P.pow x q ^ (-2 : ℤ) by (generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨⟨hp4.1, hp2.1⟩, ⟨hp2.1, hp3.1⟩, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H15)
  have hx3 : P.pow x q ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H14))
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow x (n + -1 * q) = X4 at *
  generalize P.pow x (2 * n + -1 * q) = X5 at *
  generalize X2 ^ k1 = X6 at *
  generalize (X3 ^ 2 * c + X3 * X2 * b + X2 ^ 2 * a) ^ k1 = X7 at *
  field_simp

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_linear Laws.real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_linear Laws.complex

end

end OSR.Rubi.S1_2_4_4
