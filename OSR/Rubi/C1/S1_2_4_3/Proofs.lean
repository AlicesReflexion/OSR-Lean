module

public import OSR.Rubi.C1.S1_2_4_3.Stated
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_4_3

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule12_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule12.x rule12.conditions rule12.body rule12.result
      rule12.integrals rule12.substs :=
  antiderivSubstHoldsF_affine K "u0" "u1" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 3) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .linear_self (.of_eq
    (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp [DefinedF]) (by simp
    [evalF, show rule12.x = "x" from rfl])) (by decide)))) (.pow (.app2 _ (.app2 _ (.app2 _ (.var
    rfl) (.pow .linear_self (.var rfl) (by decide))) (.app2 _ (.var rfl) (.pow .linear_self (.var
    rfl) (by decide)))) (.app2 _ (.var rfl) (.pow .linear_self (.of_eq (hc _ (List.mem_of_getElem?
    (i := 1) rfl)) (by decide) rfl (by simp [DefinedF]) (by simp [evalF, show rule12.x = "x" from
    rfl])) (by decide)))) (.var rfl) (by decide))

theorem rule12_fractional_real : CRule.HoldsF rule12 .real :=
  rule12_substF PowerCalc.real PowerAlg.real

theorem rule12_fractional_complex : CRule.HoldsF rule12 .complex :=
  rule12_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S1_2_4_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_4_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "j" = j, env "a" = a, env "q" = q, env "b" = b,
      env "n" = n, env "c" = c, env "r" = r, env "p" = p at *
  obtain ⟨rfl, rfl, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨H11, ⟨⟨H12, H13⟩, H14⟩, H15⟩ := hF
  exact ⟨⟨H11, ⟨⟨H12, H13⟩, H14⟩, H15⟩, rfl⟩

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_linear Laws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_linear Laws.complex

theorem rule1_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q, env "b" = b,
      env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨H11, ⟨⟨H12, H13⟩, H14⟩, H15⟩ := hF
  have hp1 := L.shift₂ (v := x) (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹
      * P.pow x n ^ 2) (-1) 2 0 H12 H13
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift₂ (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H13 H12
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift₂ (v := x) (e := 2 * (n + -1 * q)) (r := P.pow x n ^ 2
      * (P.pow x q ^ 2)⁻¹) 2 (-2) 0 H13 H12
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp4 := L.shift (v := x) (e := (k1 : 𝕜) * q) (r := P.pow x q ^ k1) k1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H15 ⊢
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H12)
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
      * a ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by
    rw [show a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2) = (P.pow x n ^ 2
        * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2 * a)
        * (1 / P.pow x q) by (generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring), h, zero_mul])
  have hz1 : P.pow x q ^ (-k1) = (P.pow x q ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H12) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2)) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * P.pow x q
      * b + P.pow x q ^ 2 * a) ^ k1 * (P.pow x q ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (by
      rw [show a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
          * P.pow x n ^ 2) = (P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2 * a)
          * P.pow x q ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2 * (P.pow x q ^ 2)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
        * (P.pow x q ^ 2)⁻¹) = ((P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
        * a)) / (P.pow x q ^ 2) by (generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H12))
  have hz2 : P.pow x q ^ (-(2
      * k1)) = ((P.pow x q ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow_ne H12) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp6 := L.int_pow (v := a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
      * (P.pow x q ^ 2)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * P.pow x q
      * b + P.pow x q ^ 2 * a) ^ k1 * ((P.pow x q ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
          * (P.pow x q ^ 2)⁻¹) = (P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
          * a) * P.pow x q ^ (-2 : ℤ) by (generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨⟨hp4.1, hp2.1⟩, ⟨hp2.1, hp3.1⟩, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H13)
  have hx3 : P.pow x q ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H12))
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow x (n + -1 * q) = X3 at *
  generalize P.pow x (2 * n + -1 * q) = X4 at *
  generalize X1 ^ k1 = X5 at *
  generalize (X2 ^ 2 * c + X2 * X1 * b + X1 ^ 2 * a) ^ k1 = X6 at *
  field_simp

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_linear Laws.real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.reduction (derivative% rule7) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q, env "c" = c,
      env "j" = j, env "p" = p at *
  obtain ⟨Ho1, Hg1, rfl, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := q + r + -1 * q) (r := P.pow x r) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := q + r + -1 * q + -1) (r := P.pow x r * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := 2 * (q + r) + -1 * q + -1) (r := P.pow x (2 * (q + r) + -1
      * q) * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a * P.pow x q + c * P.pow x (2 * (q + r) + -1
      * q)) (e := p + -1) (r := P.pow (a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q)) p * (a
      * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q)) (e := p + -1
      * 1) (r := P.pow (a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q)) p * (a
      * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨⟨H11, hp1.1⟩, ⟨H11, H12⟩, hp6.1⟩, ⟨⟨⟨hp1.1, ⟨H11, H12⟩, H13⟩, mul_ne_zero (H1) (H2)⟩,
      mul_ne_zero (H1) (H2)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q) ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow x r = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x (2 * (q + r) + -1 * q) = X3 at *
  generalize P.pow (a * X2 + c * X3) p = X4 at *
  generalize eD1 : a * X2 + c * X3 = D1 at *
  generalize eD2 : p * (2 * (q + r) + -1 * q) + 1 = D2 at *
  generalize eD3 : p * q + (q + r + -1 * q) * (2 * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule7_fractional_real : rule7.HoldsF .real := rule7_reduction Laws.real

theorem rule7_fractional_complex : rule7.HoldsF .complex := rule7_reduction Laws.complex

theorem rule9_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.reduction (derivative% rule9) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q, env "c" = c,
      env "j" = j, env "p" = p at *
  obtain ⟨Ho1, Ho2, rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := -1 * q + 1) (r := (P.pow x q)⁻¹ * x) (-1) 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := q + r + -1 * q) (r := P.pow x r) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * q + 1 + -1) (r := (P.pow x q)⁻¹) (-1) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := q + r + -1 * q + -1) (r := P.pow x r * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := 2 * (q + r) + -1 * q + -1) (r := P.pow x (2 * (q + r) + -1
      * q) * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := -1 * q) (r := (P.pow x q)⁻¹) (-1) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hp8 := L.shift (v := a * P.pow x q + c * P.pow x (2 * (q + r) + -1
      * q)) (e := p + 1) (r := P.pow (a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q)) p * (a
      * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a * P.pow x q + c * P.pow x (2 * (q + r) + -1
      * q)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + c * P.pow x (2 * (q + r) + -1
      * q)) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : a * (q + r + -1 * q) * (p + 1) * 2 * a * c ≠ 0 := by
    rw [show a * (q + r + -1 * q) * (p + 1) * 2 * a * c = 2 * c * r * (p + 1) * a ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H3)) (hn1))
        (pow_ne_zero _ H4)
  refine ⟨⟨⟨hp7.1, hp2.1⟩, ⟨H9, H10⟩, hp8.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, ⟨H9, H10⟩, hp8.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : q + r + -1 * q ≠ 0 := fun h => H3 (by linear_combination h)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x r = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x (2 * (q + r) + -1 * q) = X3 at *
  generalize P.pow (a * X2 + c * X3) p = X4 at *
  generalize eD1 : q + r + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_reduction Laws.real .real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_reduction Laws.complex .complex

end

end OSR.Rubi.S1_2_4_3
