module

public import OSR.Toolkit.LinearCombination
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSRTest.Calculus
public import OSR.Toolkit.CarriedIntegrand

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_4

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule7_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule7.x rule7.conditions rule7.body rule7.result
      rule7.integrals rule7.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.factor_mul (fun _ => power_factor (hc _
    (List.mem_of_getElem? (i := 1) rfl))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.app2 _ (.var rfl) (.power_two K A hv (hc _ (List.mem_of_getElem? (i := 0)
    rfl))))) (.var rfl) (by decide))

theorem rule7_fractional_real : CRule.HoldsF rule7 .real :=
  rule7_substF PowerCalc.real PowerAlg.real

theorem rule7_fractional_complex : CRule.HoldsF rule7 .complex :=
  rule7_substF PowerCalc.complex PowerAlg.complex

theorem rule8_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule8.x rule8.conditions rule8.body rule8.result
      rule8.integrals rule8.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.factor_mul (fun _ => power_factor (hc _
    (List.mem_of_getElem? (i := 1) rfl))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.power_two K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem rule8_fractional_real : CRule.HoldsF rule8 .real :=
  rule8_substF PowerCalc.real PowerAlg.real

theorem rule8_fractional_complex : CRule.HoldsF rule8 .complex :=
  rule8_substF PowerCalc.complex PowerAlg.complex

theorem rule11_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule11.x rule11.conditions rule11.body rule11.result
      rule11.integrals rule11.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i :=
    1) rfl)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.var rfl) (by
    decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.app2 _ (.var
    rfl) (.power_two K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem rule11_fractional_real : CRule.HoldsF rule11 .real :=
  rule11_substF PowerCalc.real PowerAlg.real

theorem rule11_fractional_complex : CRule.HoldsF rule11 .complex :=
  rule11_substF PowerCalc.complex PowerAlg.complex

theorem rule12_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule12.x rule12.conditions rule12.body rule12.result
      rule12.integrals rule12.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i :=
    1) rfl)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.var rfl) (by
    decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_two K A hv (hc _
    (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem rule12_fractional_real : CRule.HoldsF rule12 .real :=
  rule12_substF PowerCalc.real PowerAlg.real

theorem rule12_fractional_complex : CRule.HoldsF rule12 .complex :=
  rule12_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S1_2_3_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule9_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2 * k1 + k2) = P.pow x n ^ k2
      * (P.pow x n ^ k1) ^ 2 := zpow_shift₂ (m := k2) (n := k1) (L.pow_ne H10) 1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift₂ (v := x) (e := m + n * (2 * (k1 : 𝕜) + (k2 : 𝕜))) (r := P.pow x m
      * (P.pow x n ^ k2 * (P.pow x n ^ k1) ^ 2)) 1 (2 * k1 + k2) 0 H9 H10
      rfl (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H14 ⊢
  have hn1 : P.pow x n * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp5 := L.int_pow (v := d + e * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show d + e * P.pow x n = (P.pow x n * e + d) by ring, ])
  have hn2 : P.pow x n ^ 2 * c + P.pow x n
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H14) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H10)
  have hn3 : e + d * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x n)⁻¹ = ((P.pow x n
        * e + d)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H10))
  have hz2 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow_ne H10) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.int_pow (v := e + d * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn3)
      (by ring) (by
      rw [show e + d * (P.pow x n)⁻¹ = (P.pow x n * e + d)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k2 = -k2 by ring, hz2])
  have hn4 : c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2 * c + P.pow x n
        * b + a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ (L.pow_ne H10))
  have hz3 : P.pow x n ^ (-(2
      * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow_ne H10) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.int_pow (v := c + b * (P.pow x n)⁻¹ + a
      * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1
      * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn4)
      (by ring) (by
      rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) * P.pow x n ^ (-2 : ℤ) by (generalize P.pow x n = X2 at *; field_simp),
          mul_zpow, ← zpow_mul (P.pow x n), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz3])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨⟨hp2.1, hp3.1, hp7.1⟩, ⟨hp3.1, hp4.1⟩, hp8.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H10))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H10))
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize X2 ^ k2 = X3 at *
  generalize X2 ^ k1 = X4 at *
  generalize (X2 * e + d) ^ k2 = X5 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k1 = X6 at *
  field_simp

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_linear Laws.real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_linear Laws.complex

theorem rule10_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2 * k1 + k2) = P.pow x n ^ k2
      * (P.pow x n ^ k1) ^ 2 := zpow_shift₂ (m := k2) (n := k1) (L.pow_ne H9) 1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift₂ (v := x) (e := m + n * (2 * (k1 : 𝕜) + (k2 : 𝕜))) (r := P.pow x m
      * (P.pow x n ^ k2 * (P.pow x n ^ k1) ^ 2)) 1 (2 * k1 + k2) 0 H8 H9
      rfl (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H12 ⊢
  have hn1 : P.pow x n * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp5 := L.int_pow (v := d + e * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show d + e * P.pow x n = (P.pow x n * e + d) by ring, ])
  have hn2 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp6 := L.int_pow (v := a + c * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2
      * c + a) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hn3 : e + d * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x n)⁻¹ = ((P.pow x n
        * e + d)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H9))
  have hz2 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow_ne H9) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.int_pow (v := e + d * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn3)
      (by ring) (by
      rw [show e + d * (P.pow x n)⁻¹ = (P.pow x n * e + d)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k2 = -k2 by ring, hz2])
  have hn4 : c + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2
        * c + a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ (L.pow_ne H9))
  have hz3 : P.pow x n ^ (-(2
      * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow_ne H9) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.int_pow (v := c + a * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2
      * c + a) ^ k1 * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn4)
      (by ring) (by
      rw [show c + a * (P.pow x n ^ 2)⁻¹ = (P.pow x n ^ 2 * c + a)
          * P.pow x n ^ (-2 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz3])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨⟨hp2.1, hp3.1, hp7.1⟩, hp4.1, hp8.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H9))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H9))
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize X2 ^ k2 = X3 at *
  generalize X2 ^ k1 = X4 at *
  generalize (X2 * e + d) ^ k2 = X5 at *
  generalize (X2 ^ 2 * c + a) ^ k1 = X6 at *
  field_simp

theorem rule10_fractional_real : rule10.HoldsF .real := rule10_linear Laws.real

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_linear Laws.complex

theorem rule21_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  exact ⟨⟨⟨H9, H10, H11⟩, ⟨H10, H13⟩, H14⟩, rfl⟩

theorem rule21_fractional_real : rule21.HoldsF .real := rule21_linear Laws.real

theorem rule21_fractional_complex : rule21.HoldsF .complex := rule21_linear Laws.complex

theorem rule22_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule22, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  exact ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, rfl⟩

theorem rule22_fractional_real : rule22.HoldsF .real := rule22_linear Laws.real

theorem rule22_fractional_complex : rule22.HoldsF .complex := rule22_linear Laws.complex

end

end OSR.Rubi.S1_2_3_4
