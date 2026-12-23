module

public import OSR.Rubi.C3.S3_2_3.Proofs3
public import OSR.Rubi.C3.S3_2_3.Stated
public import OSR.Rubi.C3.S3_2_3.Stated3
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi.S3_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- integration.log_product_power. -/
theorem rule2_logProductPower_reduction (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule2_logProductPower.conditions rule2_logProductPower.body
        rule2_logProductPower.result rule2_logProductPower.integrals := by
  refine L.reduction (derivative% rule2_logProductPower) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2_logProductPower, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "r" = r, env "s" = s at *
  obtain ⟨H1, H2, ⟨k1, rfl⟩, Hg1, Ho1, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨⟨H10, H11⟩, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := p + -1) (r := P.pow (a + b * x) p * (a + b * x)⁻¹) 1
      (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * x) (e := q + -1) (r := P.pow (c + d * x) q * (c + d * x)⁻¹) 1
      (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hp3 := L.shift (v := f * P.pow (a + b * x) p * P.pow (c + d * x) q) (e := r + -1) (r := P.pow
      (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r * (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp3.2, and_true]
  have hp4 := L.int_pow (v := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))
      (e := (k1 : 𝕜)) (r := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r) ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by push_cast; ring) (rfl)
  have hz1 : I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) ^ (k1 - 1) = I.ln
      (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) ^ k1 * (I.ln (e * P.pow
      (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))⁻¹ := zpow_shift (n := k1)
      (L.pow.ne_zero _ _ H14) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero,
      zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))
      (e := (k1 : 𝕜) + -1) (r := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r) ^ k1 * (I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz1)
  have hp6 := L.int_pow (v := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))
      (e := (k1 : 𝕜) + -1 * 1) (r := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r) ^ k1 * (I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz1)
  simp only [hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨⟨⟨⟨H10, H11⟩, H12⟩, H13⟩, hp6.1⟩, ⟨⟨⟨⟨H10, H11⟩, H12⟩, H13⟩, hp6.1⟩,
      (L.pow.ne_zero _ _ H11)⟩, ⟨⟨⟨⟨⟨⟨⟨H10, H11⟩, H12⟩, H13⟩, hp4.1⟩, H5⟩, H5⟩,
      fun _ => FnDeriv.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r ≠ 0 := (L.pow_ne H12)
  have hx2 : P.pow (a + b * x) p ≠ 0 := (L.pow_ne H10)
  have hx3 : P.pow (c + d * x) q ≠ 0 := (L.pow_ne H11)
  have hx4 : I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) ≠ 0 :=
      (L.pow.ne_zero _ _ H14)
  have hx5 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx6 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (a + b * x) p = X1 at *
  generalize P.pow (c + d * x) q = X2 at *
  generalize P.pow (f * X1 * X2) r = X3 at *
  generalize I.ln (e * X3) = X4 at *
  generalize X4 ^ k1 = X5 at *
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule2_logProductPower_v2fractional_real : CRule.HoldsFX
    rule2_logProductPower.heads rule2_logProductPower .real :=
  ⟨by simp [Supported, rule2_logProductPower.heads], fun E _ => rule2_logProductPower_reduction
      (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule2_logProductPower_v2fractional_complex : CRule.HoldsFX
    rule2_logProductPower.heads rule2_logProductPower .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule2_logProductPower.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule2_logProductPower_reduction (Laws.offLog E) (LogCalc.offLog E)

/-- integration.power_log_product. -/
theorem rule4_powerLogProduct_reduction (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule4_powerLogProduct.conditions rule4_powerLogProduct.body
        rule4_powerLogProduct.result rule4_powerLogProduct.integrals := by
  refine L.reduction (derivative% rule4_powerLogProduct) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4_powerLogProduct, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "h" = h₀, env "m" = m, env "e" = e, env "f" = f, env "a" = a,
      env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "r" = r at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨H12, ⟨⟨H13, H14⟩, H15⟩, H16⟩ := hF
  have hp1 := L.shift (v := g + h₀ * x) (e := m + 1) (r := P.pow (g + h₀ * x) m *
      (g + h₀ * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g + h₀ * x) (e := m + 1 + -1) (r := P.pow (g + h₀ * x) m) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x) (e := p + -1) (r := P.pow (a + b * x) p * (a + b * x)⁻¹) 1
      (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := c + d * x) (e := q + -1) (r := P.pow (c + d * x) q * (c + d * x)⁻¹) 1
      (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hp5 := L.shift (v := f * P.pow (a + b * x) p * P.pow (c + d * x) q) (e := r + -1) (r := P.pow
      (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r * (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp5.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : h₀ * (m + 1) ≠ 0 := by
    rw [show h₀ * (m + 1) = h₀ * (m + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨⟨hp1.1, (L.pow.ne_zero _ _ H13)⟩, hp1.1, (L.pow.ne_zero _ _ H14)⟩, ⟨⟨⟨⟨⟨hp1.1, ⟨⟨H13,
      H14⟩, H15⟩, H16⟩, hn2⟩, hn2⟩, hn2⟩, fun _ => FnDeriv.ln lc H16 rfl⟩, ?_⟩
  have hx1 : P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r ≠ 0 := (L.pow_ne H15)
  have hx2 : P.pow (a + b * x) p ≠ 0 := (L.pow_ne H13)
  have hx3 : P.pow (c + d * x) q ≠ 0 := (L.pow_ne H14)
  have hx4 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx5 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g + h₀ * x) m = X1 at *
  generalize P.pow (a + b * x) p = X2 at *
  generalize P.pow (c + d * x) q = X3 at *
  generalize P.pow (f * X2 * X3) r = X4 at *
  generalize I.ln (e * X4) = X5 at *
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule4_powerLogProduct_v2fractional_real : CRule.HoldsFX
    rule4_powerLogProduct.heads rule4_powerLogProduct .real :=
  ⟨by simp [Supported, rule4_powerLogProduct.heads], fun E _ => rule4_powerLogProduct_reduction
      (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule4_powerLogProduct_v2fractional_complex : CRule.HoldsFX
    rule4_powerLogProduct.heads rule4_powerLogProduct .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule4_powerLogProduct.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule4_powerLogProduct_reduction (Laws.offLog E) (LogCalc.offLog E)

/-- integration.power_log_product_power. -/
theorem rule8_powerLogProductPower_reduction (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule8_powerLogProductPower.conditions rule8_powerLogProductPower.body
        rule8_powerLogProductPower.result rule8_powerLogProductPower.integrals := by
  refine L.reduction (derivative% rule8_powerLogProductPower) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8_powerLogProductPower, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "h" = h₀, env "m" = m, env "e" = e, env "f" = f, env "a" = a,
      env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "r" = r, env "s" = s at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨H12, ⟨⟨⟨H13, H14⟩, H15⟩, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := g + h₀ * x) (e := m + 1) (r := P.pow (g + h₀ * x) m *
      (g + h₀ * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g + h₀ * x) (e := m + 1 + -1) (r := P.pow (g + h₀ * x) m) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x) (e := p + -1) (r := P.pow (a + b * x) p * (a + b * x)⁻¹) 1
      (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := c + d * x) (e := q + -1) (r := P.pow (c + d * x) q * (c + d * x)⁻¹) 1
      (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hp5 := L.shift (v := f * P.pow (a + b * x) p * P.pow (c + d * x) q) (e := r + -1) (r := P.pow
      (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r * (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp5.2, and_true]
  have hp6 := L.int_pow (v := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))
      (e := (k1 : 𝕜)) (r := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r) ^ k1) k1 (L.pow.ne_zero _ _ H17)
      (by push_cast; ring) (rfl)
  have hz1 : I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) ^ (k1 - 1) = I.ln
      (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) ^ k1 * (I.ln (e * P.pow
      (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))⁻¹ := zpow_shift (n := k1)
      (L.pow.ne_zero _ _ H17) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero,
      zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.int_pow (v := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))
      (e := (k1 : 𝕜) + -1) (r := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r) ^ k1 * (I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  have hp8 := L.int_pow (v := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))
      (e := (k1 : 𝕜) + -1 * 1) (r := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r) ^ k1 * (I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q) r))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : h₀ * (m + 1) ≠ 0 := by
    rw [show h₀ * (m + 1) = h₀ * (m + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨⟨⟨hp1.1, ⟨⟨⟨H13, H14⟩, H15⟩, H16⟩, hp8.1⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨hp1.1, ⟨⟨⟨H13,
      H14⟩, H15⟩, H16⟩, hp8.1⟩, (L.pow.ne_zero _ _ H14)⟩, ⟨⟨⟨⟨⟨hp1.1, ⟨⟨⟨H13, H14⟩, H15⟩, H16⟩,
      hp6.1⟩, hn2⟩, hn2⟩, hn2⟩, fun _ => FnDeriv.ln lc H16 rfl⟩, ?_⟩
  have hx1 : P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r ≠ 0 := (L.pow_ne H15)
  have hx2 : P.pow (a + b * x) p ≠ 0 := (L.pow_ne H13)
  have hx3 : P.pow (c + d * x) q ≠ 0 := (L.pow_ne H14)
  have hx4 : I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) ≠ 0 :=
      (L.pow.ne_zero _ _ H17)
  have hx5 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx6 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g + h₀ * x) m = X1 at *
  generalize P.pow (a + b * x) p = X2 at *
  generalize P.pow (c + d * x) q = X3 at *
  generalize P.pow (f * X2 * X3) r = X4 at *
  generalize I.ln (e * X4) = X5 at *
  generalize X5 ^ k1 = X6 at *
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule8_powerLogProductPower_v2fractional_real : CRule.HoldsFX
    rule8_powerLogProductPower.heads rule8_powerLogProductPower .real :=
  ⟨by simp [Supported, rule8_powerLogProductPower.heads],
      fun E _ => rule8_powerLogProductPower_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule8_powerLogProductPower_v2fractional_complex : CRule.HoldsFX
    rule8_powerLogProductPower.heads rule8_powerLogProductPower .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule8_powerLogProductPower.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule8_powerLogProductPower_reduction (Laws.offLog E) (LogCalc.offLog E)

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_reduction (Laws.realWith E)
      (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule13.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule13_reduction (Laws.offLog E) (LogCalc.offLog E)

/-- RUBI 3.2.3 #8. -/
theorem rule9_listRule8_reduction (L : Laws I P) (O : OrderLaws I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule9_listRule8.conditions rule9_listRule8.body
        rule9_listRule8.result rule9_listRule8.integrals := by
  refine L.reduction (derivative% rule9_listRule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9_listRule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "s" = s, env "t" = t, env "i" = i, env "g" = g, env "h" = h₀, env "n" = n,
      env "m" = m, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "r" = r, env "j" = j, env "k" = k at *
  obtain ⟨H1, hq1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13⟩ := hc
  obtain rfl : j = g * k / h₀ := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨⟨H14, H15⟩, H16⟩, ⟨⟨H17, H18⟩, H19⟩, H20⟩, H21⟩ := hF
  have hp1 := L.shift (v := g + h₀ * x) (e := n + -1) (r := P.pow (g + h₀ * x) n * (g + h₀ * x)⁻¹) 1
      (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x) (e := p + -1) (r := P.pow (a + b * x) p * (a + b * x)⁻¹) 1
      (-1) H17 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := c + d * x) (e := q + -1) (r := P.pow (c + d * x) q * (c + d * x)⁻¹) 1
      (-1) H18 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : I.ln (i * P.pow (g + h₀ * x) n) * t + s ≠ 0 := fun h => (L.pow.ne_zero _ _ H16)
      (by linear_combination h)
  have hp4 := L.int_pow (v := s + t * I.ln (i * P.pow (g + h₀ * x) n)) (e := (k1 : 𝕜)) (r := (I.ln
      (i * P.pow (g + h₀ * x) n) * t + s) ^ k1) k1 (L.pow.ne_zero _ _ H16)
      (by push_cast; ring) (by
      rw [show s + t * I.ln (i * P.pow (g + h₀ * x) n) = (I.ln (i * P.pow (g + h₀ * x) n) * t + s)
          by ring, ])
  have hz1 : (I.ln (i * P.pow (g + h₀ * x) n) * t + s) ^ (k1 + 1) = (I.ln (i * P.pow
      (g + h₀ * x) n) * t + s) ^ k1 * (I.ln (i * P.pow (g + h₀ * x) n) * t + s) := zpow_shift (n :=
      k1) hn1 1 1 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
      pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := s + t * I.ln (i * P.pow (g + h₀ * x) n)) (e := (k1 : 𝕜) + 1) (r :=
      (I.ln (i * P.pow (g + h₀ * x) n) * t + s) ^ k1 * (I.ln (i * P.pow (g + h₀ * x) n) * t + s))
      (k1 + 1) ((L.pow.ne_zero _ _ H16))
      (by push_cast; ring) (by
      rw [show s + t * I.ln (i * P.pow (g + h₀ * x) n) = (I.ln (i * P.pow (g + h₀ * x) n) * t + s)
          by ring, hz1])
  have hp6 := L.int_pow (v := s + t * I.ln (i * P.pow (g + h₀ * x) n)) (e := (k1 : 𝕜) + 1 + -1)
      (r := (I.ln (i * P.pow (g + h₀ * x) n) * t + s) ^ k1) k1 ((L.pow.ne_zero _ _ H16))
      (by push_cast; ring) (by
      rw [show s + t * I.ln (i * P.pow (g + h₀ * x) n) = (I.ln (i * P.pow (g + h₀ * x) n) * t + s)
          by ring, ])
  have hp7 := L.shift (v := f * P.pow (a + b * x) p * P.pow (c + d * x) q) (e := r + -1) (r := P.pow
      (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r * (f * P.pow (a + b * x) p * P.pow
      (c + d * x) q)⁻¹) 1 (-1) H19 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, and_true]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : k * n * t * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show k * n * t * ((k1 : 𝕜) + 1) = k * n * t * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H13) (H5)) (H2)) (hn2)
  refine ⟨⟨⟨⟨⟨H14, H15⟩, hp5.1⟩, (L.pow.ne_zero _ _ H17)⟩, ⟨⟨H14, H15⟩, hp5.1⟩,
      (L.pow.ne_zero _ _ H18)⟩, ⟨⟨⟨⟨⟨⟨⟨H14, H15⟩, hp5.1⟩, ⟨⟨H17, H18⟩, H19⟩, H20⟩, hn3⟩, hn3⟩, hn3⟩,
      fun _ => FnDeriv.ln lc H15 rfl, fun _ => FnDeriv.ln lc H20 rfl⟩, ?_⟩
  have hx1 : P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r ≠ 0 := (L.pow_ne H19)
  have hx2 : P.pow (a + b * x) p ≠ 0 := (L.pow_ne H17)
  have hx3 : P.pow (c + d * x) q ≠ 0 := (L.pow_ne H18)
  have hx4 : P.pow (g + h₀ * x) n ≠ 0 := (L.pow_ne H14)
  have hx5 : g + h₀ * x ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hx6 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H17)
  have hx7 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H18)
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (g + h₀ * x) n = X1 at *
  generalize P.pow (a + b * x) p = X2 at *
  generalize P.pow (c + d * x) q = X3 at *
  generalize I.ln (i * X1) = X4 at *
  generalize P.pow (f * X2 * X3) r = X5 at *
  generalize (X4 * t + s) ^ k1 = X6 at *
  generalize I.ln (e * X5) = X7 at *
  generalize eD1 : g + h₀ * x = D1 at *
  generalize eD2 : a + b * x = D2 at *
  generalize eD3 : c + d * x = D3 at *
  generalize eD4 : (k1 : 𝕜) + 1 = D4 at *
  generalize eD5 : g * k / h₀ + k * x = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rule9_listRule8_v2fractional_real : CRule.HoldsFX
    rule9_listRule8.heads rule9_listRule8 .real :=
  ⟨by simp [Supported, rule9_listRule8.heads], fun E _ => rule9_listRule8_reduction
      (Laws.realWith E) (OrderLaws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule9_listRule8_v2fractional_complex : CRule.HoldsFX
    rule9_listRule8.heads rule9_listRule8 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule9_listRule8.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule9_listRule8_reduction (Laws.offLog E) (OrderLaws.offLog E) (LogCalc.offLog E)

end OSR.Rubi.S3_2_3
