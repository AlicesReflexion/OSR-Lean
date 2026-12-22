module

public import OSR.Rubi.C1.S1_1_4_3.Stated
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.PowerSuccSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_4_3

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule1_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule1.x rule1.conditions rule1.body rule1.result
      rule1.integrals rule1.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 13) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i :=
    4) rfl)) hn) (.pow (.app2 _ (.app2 _ (.var rfl) (.power_div K A hv (hc _ (List.mem_of_getElem?
    (i := 2) rfl)) hn)) (.app2 _ (.var rfl) (.power_div K A hv (hc _ (List.mem_of_getElem? (i := 3)
    rfl)) hn))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.var rfl) (by decide))

theorem rule1_fractional_real : CRule.HoldsF rule1 .real :=
  rule1_substF PowerCalc.real PowerAlg.real

theorem rule1_fractional_complex : CRule.HoldsF rule1 .complex :=
  rule1_substF PowerCalc.complex PowerAlg.complex

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule7_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule7.x rule7.conditions rule7.body rule7.result
      rule7.integrals rule7.substs :=
  antiderivSubstHoldsF_power_succ K A "m" (by decide) (fun _ hc => ne_neg_one (hc _
  (List.mem_of_getElem? (i := 4) rfl)))
    fun env hc v hv => .mul_right (.factor_mul (fun _ => eval_power_self) (.pow (.app2 _ (.app2 _
    (.var rfl) (.power_over K A hv (K.succ_ratio (K.int_over_succ (hc _ (List.mem_of_getElem? (i :=
    5) rfl))) (hc _ (List.mem_of_getElem? (i := 2) rfl))) trivial rfl)) (.app2 _ (.var rfl)
    (.power_over K A hv (K.succ_ratio (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 5) rfl)))
    (hc _ (List.mem_of_getElem? (i := 3) rfl))) trivial rfl))) (.var rfl) (by decide))) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_over K A hv (K.int_over_succ (hc _
    (List.mem_of_getElem? (i := 5) rfl))) trivial rfl))) (.var rfl) (by decide))

theorem rule7_fractional_real : CRule.HoldsF rule7 .real :=
  rule7_substF PowerCalc.real PowerAlg.real

theorem rule7_fractional_complex : CRule.HoldsF rule7 .complex :=
  rule7_substF PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (S : ScaleLaws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction (derivative% rule4) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "jn" = jn,
      env "p" = p, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, Ho1, H1, Ho2, Hg1, Ho3, Ho4, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, ⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.shift₂ (v := x) (e := j + n) (r := P.pow x j * P.pow x n) 1 1 0 H11 H14
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hsd1 := S.scale (e) (x) _ Ho4.symm H2 H11
  have hsc1 := L.alg.mul_base _ _ _ Ho4.symm hsd1 H11
  have hp2 := L.shift (v := e) (e := j + -1 * 1) (r := P.pow e j * e⁻¹) 1 (-1) hsc1.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift₂ (v := e * x) (e := m + -1 * j + 1) (r := P.pow (e * x) m * (P.pow e j
      * P.pow x j)⁻¹ * (e * x)) 1 (-1) 1 H10 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift₂ (v := e * x) (e := m + -1 * j + 1 + -1) (r := P.pow (e * x) m * (P.pow e j
      * P.pow x j)⁻¹) 1 (-1) 0 H10 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp5 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift₂ (v := x) (e := j + n + -1) (r := P.pow x j * P.pow x n
      * x⁻¹) 1 1 (-1) H11 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift₂ (v := e * x) (e := m + -1 * j) (r := P.pow (e * x) m * (P.pow e j
      * P.pow x j)⁻¹) 1 (-1) 0 H10 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H13 ⊢
  have hp8 := L.shift (v := a * P.pow x j + b * (P.pow x j
      * P.pow x n)) (e := p + 1) (r := P.pow (a * P.pow x j + b * (P.pow x j * P.pow x n)) p * (a
      * P.pow x j + b * (P.pow x j * P.pow x n))) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a * P.pow x j + b * (P.pow x j
      * P.pow x n)) (e := p + 1 + -1) (r := P.pow (a * P.pow x j + b * (P.pow x j
      * P.pow x n)) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : a * b * n * (p + 1) ≠ 0 := by
    rw [show a * b * n * (p + 1) = a * b * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) (H9)) (hn1)
  refine ⟨⟨hp7.1, ⟨H11, hp1.1⟩, hp8.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, ⟨H11, hp1.1⟩, hp8.1⟩, hn2⟩, hsc1.1,
      hn2⟩, ?_⟩
  have hx1 : P.pow e j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : P.pow x j ≠ 0 := (L.pow_ne H11)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x j = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow e j = X4 at *
  generalize P.pow (a * X2 + b * (X2 * X3)) p = X5 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule4_fractional_real : rule4.HoldsF .real := rule4_reduction Laws.real .real .real

theorem rule4_fractional_complex : rule4.HoldsF .complex := rule4_reduction Laws.complex .complex
    .complex

theorem rule5_reduction [CharZero 𝕜] (L : Laws I P) (S : ScaleLaws I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.reduction (derivative% rule5) rfl (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "jn" = jn,
      env "p" = p, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, Ho1, H1, Hg1, -, -, Ho2, Ho3, Ho4, Ho5, H2, H3, H4, H5, H6, H7, H8, H9, H10,
      H11⟩ := hc
  obtain ⟨⟨H12, ⟨H13, H14⟩, H15⟩, H16⟩ := hF
  have hp1 := L.shift₂ (v := x) (e := j + n) (r := P.pow x j * P.pow x n) 1 1 0 H13 H16
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hsd1 := S.scale (e) (x) _ Ho4.symm H4 H13
  have hsc1 := L.alg.mul_base _ _ _ Ho4.symm hsd1 H13
  have hp2 := L.shift (v := e) (e := j + -1 * 1) (r := P.pow e j * e⁻¹) 1 (-1) hsc1.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift₂ (v := e * x) (e := m + -1 * j + 1) (r := P.pow (e * x) m * (P.pow e j
      * P.pow x j)⁻¹ * (e * x)) 1 (-1) 1 H12 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hsd2 := S.scale (e) (x) _ Ho5.symm H4 H16
  have hsc2 := L.alg.mul_base _ _ _ Ho5.symm hsd2 H16
  have hp4 := L.shift₂ (v := e * x) (e := m + -1 * j + 1 + -1) (r := P.pow (e * x) m * (P.pow e j
      * P.pow x j)⁻¹) 1 (-1) 0 H12 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp5 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift₂ (v := x) (e := j + n + -1) (r := P.pow x j * P.pow x n
      * x⁻¹) 1 1 (-1) H13 H16
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift₂ (v := e * x) (e := m + n) (r := P.pow (e * x) m * (P.pow e n
      * P.pow x n)) 1 1 0 H12 hsd2
      rfl (by push_cast; ring) (by rw [hsc2.2]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H15 ⊢
  have hp8 := L.shift (v := a * P.pow x j + b * (P.pow x j
      * P.pow x n)) (e := p + 1) (r := P.pow (a * P.pow x j + b * (P.pow x j * P.pow x n)) p * (a
      * P.pow x j + b * (P.pow x j * P.pow x n))) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a * P.pow x j + b * (P.pow x j
      * P.pow x n)) (e := p + 1 + -1) (r := P.pow (a * P.pow x j + b * (P.pow x j
      * P.pow x n)) p) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2]
  refine ⟨⟨hp7.1, ⟨H13, hp1.1⟩, H15⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, ⟨H13, hp1.1⟩, hp8.1⟩,
      mul_ne_zero (H6) (H2)⟩, hsc2.1, mul_ne_zero (mul_ne_zero (H6) ((L.pow_ne hsc2.1))) (H2)⟩, ?_⟩
  have hx1 : P.pow e j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : P.pow e n ≠ 0 := (L.pow_ne hsc2.1)
  have hx3 : P.pow x j ≠ 0 := (L.pow_ne H13)
  have hx4 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x j = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow e j = X4 at *
  generalize P.pow e n = X5 at *
  generalize P.pow (a * X2 + b * (X2 * X3)) p = X6 at *
  generalize eD1 : m + j * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule5_fractional_real : rule5.HoldsF .real := rule5_reduction Laws.real .real

theorem rule5_fractional_complex : rule5.HoldsF .complex := rule5_reduction Laws.complex .complex

theorem rule6_reduction [CharZero 𝕜] (L : Laws I P) (S : ScaleLaws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.reduction (derivative% rule6) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "jn" = jn,
      env "p" = p, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, Ho1, H1, H2, Ho2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, ⟨H13, H14⟩, H15⟩, H16⟩ := hF
  have hp1 := L.shift₂ (v := x) (e := j + n) (r := P.pow x j * P.pow x n) 1 1 0 H13 H16
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hsd1 := S.scale (e) (x) _ Ho2.symm H3 H13
  have hsc1 := L.alg.mul_base _ _ _ Ho2.symm hsd1 H13
  have hp2 := L.shift (v := e) (e := j + -1 * 1) (r := P.pow e j * e⁻¹) 1 (-1) hsc1.1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift₂ (v := e * x) (e := m + -1 * j + 1) (r := P.pow (e * x) m * (P.pow e j
      * P.pow x j)⁻¹ * (e * x)) 1 (-1) 1 H12 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift₂ (v := e * x) (e := m + -1 * j + 1 + -1) (r := P.pow (e * x) m * (P.pow e j
      * P.pow x j)⁻¹) 1 (-1) 0 H12 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
          mul_one])
  have hp5 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift₂ (v := x) (e := j + n + -1) (r := P.pow x j * P.pow x n
      * x⁻¹) 1 1 (-1) H13 H16
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H15 ⊢
  have hp7 := L.shift (v := a * P.pow x j + b * (P.pow x j
      * P.pow x n)) (e := p + 1) (r := P.pow (a * P.pow x j + b * (P.pow x j * P.pow x n)) p * (a
      * P.pow x j + b * (P.pow x j * P.pow x n))) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a * P.pow x j + b * (P.pow x j
      * P.pow x n)) (e := p + 1 + -1) (r := P.pow (a * P.pow x j + b * (P.pow x j
      * P.pow x n)) p) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2]
  refine ⟨⟨H12, ⟨H13, hp1.1⟩, H15⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, ⟨H13, hp1.1⟩, hp7.1⟩,
      mul_ne_zero (H7) (H2)⟩, mul_ne_zero (H7) (H2)⟩, ?_⟩
  have hx1 : P.pow e j ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : P.pow x j ≠ 0 := (L.pow_ne H13)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x j = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow e j = X4 at *
  generalize P.pow (a * X2 + b * (X2 * X3)) p = X5 at *
  generalize eD1 : m + n + p * (j + n) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_reduction Laws.real .real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_reduction Laws.complex .complex

end

end OSR.Rubi.S1_1_4_3
