module

public import OSR.Rubi.C6.S6_7_8.Stated
public import OSR.Rubi.C6.S6_7_8.Proofs8
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffCutWeights
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: reduction formulas, for every exponent, over ℝ and over ℂ off the cut of the logarithm -/

namespace OSR.Rubi.S6_7_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.reduction (derivative% rule5) rfl (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
      Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨⟨H4, H5⟩, H6⟩, H7⟩ := hF
  have hS := L.pow.ne_zero _ _ H7
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (e := p + -1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (e := p + -1 * 2) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (e := p + -1 * 1 + -1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hr := L.fn.hsq (d * (a + b * I.ln (c * P.pow x n)))
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hD : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * 1 ≠ 0 := fun h => H1 (by linear_combination h)
  refine ⟨⟨⟨⟨H4, H5⟩, H6⟩, hp4.1⟩, ⟨⟨⟨⟨⟨⟨⟨H4, H5⟩, H6⟩, H7⟩, hD⟩, ⟨⟨⟨H4, H5⟩, L.cosh_defined _⟩, ⟨⟨H4, H5⟩, H6⟩, hp2.1⟩, hD⟩, hD⟩, fun _ => FnDeriv.ln lc H5 rfl, fun _ => FnDeriv.ln lc H5 rfl, fun _ => FnDeriv.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  have hx3 := L.pow_ne H7
  generalize P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p = W at *
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring_nf
  simp only [hr]
  ring

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule5.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule5]) (by simp [rule5]) (by decide) (by decide))
    fun E _ => rule5_reduction (Laws.offLog E) (LogCalc.offLog E)

theorem rule6_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.reduction (derivative% rule6) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
      Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨⟨H4, H5⟩, H6⟩, H7⟩ := hF
  have hS := L.pow.ne_zero _ _ H7
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (e := p + -1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (e := p + -1 * 2) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (e := p + -1 * 1 + -1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hr : I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2 = I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2 - 1 := by
    rw [L.fn.hsq]; ring
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hD : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * 1 ≠ 0 := fun h => H1 (by linear_combination h)
  refine ⟨⟨⟨⟨H4, H5⟩, H6⟩, hp4.1⟩, ⟨⟨⟨⟨⟨⟨⟨H4, H5⟩, H6⟩, H7⟩, hD⟩, ⟨⟨⟨⟨H4, H5⟩, H6⟩, hp2.1⟩, ⟨H4, H5⟩, L.sinh_defined _⟩, hD⟩, hD⟩, fun _ => FnDeriv.ln lc H5 rfl, fun _ => FnDeriv.ln lc H5 rfl, fun _ => FnDeriv.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  have hx3 := L.pow_ne H7
  generalize P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p = W at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring_nf
  simp only [hr]
  ring

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule6.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule6]) (by simp [rule6]) (by decide) (by decide))
    fun E _ => rule6_reduction (Laws.offLog E) (LogCalc.offLog E)

theorem rule17_listRule15_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule17_listRule15.conditions rule17_listRule15.body rule17_listRule15.result rule17_listRule15.integrals := by
  refine L.reduction (derivative% rule17_listRule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule17_listRule15, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
      Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨H1, H0, H2, H3⟩ := hc
  obtain ⟨H8, ⟨⟨H4, H5⟩, H6⟩, H7⟩ := hF
  have hS := L.pow.ne_zero _ _ H7
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (e := p + -1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (e := p + -1 * 2) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (e := p + -1 * 1 + -1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hr := L.fn.hsq (d * (a + b * I.ln (c * P.pow x n)))
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hD : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hD2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 =
      e * (b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2) by ring]
    exact mul_ne_zero H0 hD
  refine ⟨⟨H8, ⟨⟨H4, H5⟩, H6⟩, hp4.1⟩, ⟨⟨⟨⟨⟨hp6.1, ⟨⟨H4, H5⟩, H6⟩, H7⟩, hD2⟩, ⟨⟨hp6.1, ⟨H4, H5⟩, L.cosh_defined _⟩, ⟨⟨H4, H5⟩, H6⟩, hp2.1⟩, hD2⟩, H1⟩, fun _ => FnDeriv.ln lc H5 rfl, fun _ => FnDeriv.ln lc H5 rfl, fun _ => FnDeriv.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  have hx3 := L.pow_ne H7
  generalize P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p = W at *
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize P.pow (e * x) m = Y at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2 = D1 at *
  rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 = e * D1 by rw [← eD1]; ring]
  field_simp
  subst eD1
  ring_nf
  simp only [hr]
  ring

theorem rule17_listRule15_v2fractional_real : CRule.HoldsFX rule17_listRule15.heads rule17_listRule15 .real :=
  ⟨by simp [Supported, rule17_listRule15.heads], fun E _ => rule17_listRule15_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

theorem rule17_listRule15_v2fractional_complex : CRule.HoldsFX rule17_listRule15.heads rule17_listRule15 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule17_listRule15.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule17_listRule15]) (by simp [rule17_listRule15]) (by decide) (by decide))
    fun E _ => rule17_listRule15_reduction (Laws.offLog E) (LogCalc.offLog E)

theorem rule18_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.reduction (derivative% rule18) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
      Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨H1, H0, H2, H3⟩ := hc
  obtain ⟨H8, ⟨⟨H4, H5⟩, H6⟩, H7⟩ := hF
  have hS := L.pow.ne_zero _ _ H7
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (e := p + -1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (e := p + -1 * 2) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (e := p + -1 * 1 + -1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hr : I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2 = I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2 - 1 := by
    rw [L.fn.hsq]; ring
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hD : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hD2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 =
      e * (b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2) by ring]
    exact mul_ne_zero H0 hD
  refine ⟨⟨H8, ⟨⟨H4, H5⟩, H6⟩, hp4.1⟩, ⟨⟨⟨⟨⟨hp6.1, ⟨⟨H4, H5⟩, H6⟩, H7⟩, hD2⟩, ⟨⟨hp6.1, ⟨H4, H5⟩, L.sinh_defined _⟩, ⟨⟨H4, H5⟩, H6⟩, hp2.1⟩, hD2⟩, H1⟩, fun _ => FnDeriv.ln lc H5 rfl, fun _ => FnDeriv.ln lc H5 rfl, fun _ => FnDeriv.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  have hx3 := L.pow_ne H7
  generalize P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p = W at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize P.pow (e * x) m = Y at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2 = D1 at *
  rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 = e * D1 by rw [← eD1]; ring]
  field_simp
  subst eD1
  ring_nf
  simp only [hr]
  ring

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule18.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule18]) (by simp [rule18]) (by decide) (by decide))
    fun E _ => rule18_reduction (Laws.offLog E) (LogCalc.offLog E)

theorem rule53_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule53.conditions rule53.body rule53.result rule53.integrals := by
  refine L.reduction (derivative% rule53) rfl (by decide) fun env hc x hF => ?_
  simp only [rule53, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, ite_false, ite_true,
      Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  obtain ⟨rfl, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, ⟨H5, H6⟩, H7⟩, -⟩ := hF
  have hx := L.pow.ne_zero _ _ H5
  refine ⟨⟨H4, ⟨H5, H6⟩, H7⟩, ⟨⟨⟨⟨⟨H5, H6⟩, L.cosh_defined _⟩, mul_ne_zero H1 H2⟩, H2⟩,
    fun _ => FnDeriv.ln lc H6 rfl⟩, ?_⟩
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  field_simp
  ring

theorem rule53_v2fractional_real : CRule.HoldsFX rule53.heads rule53 .real :=
  ⟨by simp [Supported, rule53.heads], fun E _ => rule53_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule53.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule53_reduction (Laws.offLog E) (LogCalc.offLog E)

theorem rule54_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body rule54.result rule54.integrals := by
  refine L.reduction (derivative% rule54) rfl (by decide) fun env hc x hF => ?_
  simp only [rule54, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, ite_false, ite_true,
      Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  obtain ⟨rfl, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, ⟨H5, H6⟩, H7⟩, -⟩ := hF
  have hx := L.pow.ne_zero _ _ H5
  refine ⟨⟨H4, ⟨H5, H6⟩, H7⟩, ⟨⟨⟨⟨⟨H5, H6⟩, L.sinh_defined _⟩, mul_ne_zero H1 H2⟩, H2⟩,
    fun _ => FnDeriv.ln lc H6 rfl⟩, ?_⟩
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  field_simp
  ring

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real :=
  ⟨by simp [Supported, rule54.heads], fun E _ => rule54_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule54.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule54_reduction (Laws.offLog E) (LogCalc.offLog E)

end

end OSR.Rubi.S6_7_8
