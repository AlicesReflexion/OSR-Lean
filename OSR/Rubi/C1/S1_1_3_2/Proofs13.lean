module

public import OSR.Rubi.C1.S1_1_3_2.Proofs4

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs for every exponent -/

namespace OSR.Rubi.S1_1_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule87_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule87.conditions rule87.body rule87.result rule87.integrals := by
  refine L.reduction (derivative% rule87) rfl (by decide) fun env hc x hF => ?_
  simp only [rule87, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
      Int.cast_one, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨H2, hq1⟩, Hg1⟩ := hc
  obtain rfl : m = -(n * p) - 1 := by linear_combination n * hq1 - (m + 1) * mul_inv_cancel₀ H2
  obtain ⟨H3, H4, H5⟩ := hF
  have hp1 := L.shift (v := x) (e := (-(n * p) - 1) + 1) (r := P.pow x
      (-(n * p) - 1) * x) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := (-(n * p) - 1) + 1 + -1) (r := P.pow x
      (-(n * p) - 1)) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift₂ (v := x) (e := (-(n * p) - 1) + n) (r := P.pow x n * P.pow x
      (-(n * p) - 1)) 1 1 0 H4 H3
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p *
      (a + b * P.pow x n)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + -1 * 1) (r := P.pow
      (a + b * P.pow x n) p * (a + b * P.pow x n)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2]
  have hn1 : (-(n * p) - 1) + 1 ≠ 0 := by
    rw [show (-(n * p) - 1) + 1 = (-1) * n * p by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) ((L.root_of_pos _ Hg1).2)
  refine ⟨⟨hp4.1, H4, hp6.1⟩, ⟨⟨⟨hp1.1, H4, H5⟩, hn1⟩, hn1⟩, ?_⟩
  have hx1 : p ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : a + b * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x n = X1 at *
  generalize P.pow x (-(n * p) - 1) = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (-(n * p) - 1) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule87_fractional_real : rule87.HoldsF .real := rule87_reduction Laws.real

theorem rule87_fractional_complex : rule87.HoldsF .complex := rule87_reduction Laws.complex

theorem rule88_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule88.conditions rule88.body rule88.result rule88.integrals := by
  refine L.reduction (derivative% rule88) rfl (by decide) fun env hc x hF => ?_
  simp only [rule88, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2,
      env "b2" = b2 at *
  obtain ⟨hq1, ⟨H1, hq2⟩, Hg1⟩ := hc
  have H3 : n ≠ 0 := (mul_ne_zero_iff.1 H1).2
  obtain rfl : m = (-1) * 2 * n * p - 1 := by
      linear_combination (2 * n) * hq2 - (m + 1) * mul_inv_cancel₀ H1
  obtain ⟨⟨H4, H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := ((-1) * 2 * n * p - 1) + 1) (r := P.pow x
      ((-1) * 2 * n * p - 1) * x) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := ((-1) * 2 * n * p - 1) + 1 + -1) (r := P.pow x
      ((-1) * 2 * n * p - 1)) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift₂ (v := x) (e := ((-1) * 2 * n * p - 1) + 2 * n) (r := P.pow x
      ((-1) * 2 * n * p - 1) * P.pow x n ^ 2) 1 2 0 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a1 + b1 * P.pow x n) (e := p + -1) (r := P.pow
      (a1 + b1 * P.pow x n) p * (a1 + b1 * P.pow x n)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x n) (e := p + -1) (r := P.pow
      (a2 + b2 * P.pow x n) p * (a2 + b2 * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a1 + b1 * P.pow x n) (e := p + -1 * 1) (r := P.pow
      (a1 + b1 * P.pow x n) p * (a1 + b1 * P.pow x n)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x n) (e := p + -1 * 1) (r := P.pow
      (a2 + b2 * P.pow x n) p * (a2 + b2 * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : ((-1) * 2 * n * p - 1) + 1 ≠ 0 := by
    rw [show ((-1) * 2 * n * p - 1) + 1 = (-2) * n * p by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) ((L.root_of_pos _ Hg1).2)
  refine ⟨⟨⟨hp4.1, H5, hp7.1⟩, H5, hp8.1⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, H5, H8⟩, hn1⟩, hn1⟩, ?_⟩
  refine eq_of_relation (n * p * P.pow x ((-1) * 2 * n * p - 1) * P.pow x n * P.pow
      (a1 + b1 * P.pow x n) p *
    P.pow (a2 + b2 * P.pow x n) p / ((a1 + b1 * P.pow x n) * (a2 + b2 * P.pow x n) *
        ((-1) * 2 * n * p - 1 + 1))) hq1 ?_
  have hx1 : p ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : a1 + b1 * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx4 : a2 + b2 * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow x ((-1) * 2 * n * p - 1) = X2 at *
  generalize P.pow (a1 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : a1 + b1 * X1 = D1 at *
  generalize eD2 : a2 + b2 * X1 = D2 at *
  generalize eD3 : ((-1) * 2 * n * p - 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule88_fractional_real : rule88.HoldsF .real := rule88_reduction Laws.real

theorem rule88_fractional_complex : rule88.HoldsF .complex := rule88_reduction Laws.complex

end OSR.Rubi.S1_1_3_2
