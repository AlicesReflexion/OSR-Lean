module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_8.Stated
public import OSR.Rubi.C1.S1_1_2_8.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi.S1_1_2_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule32_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.reduction (derivative% rule32) rfl (by decide) fun env hc x hF => ?_
  simp only [rule32, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "p" =
      p at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + -1)
      (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + -1 * 1)
      (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination x * h)
  have hn2 : e * (m + 1) * (m + 2 * p + 2) ≠ 0 := by
    rw [show e * (m + 1) * (m + 2 * p + 2) = (m + 1) * e * (m + 2 * p + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (hn1)) (H2)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H4⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : m + 2 * p + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule32_fractional_real : rule32.HoldsF .real := rule32_reduction Laws.real

theorem rule32_fractional_complex : rule32.HoldsF .complex := rule32_reduction Laws.complex

theorem rule33_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.reduction (derivative% rule33) rfl (by decide) fun env hc x hF => ?_
  simp only [rule33, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "p" =
      p at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + -1)
      (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + -1 * 1)
      (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination x * h)
  have hn2 : e * (m + 2 * p + 1) * (m + 2 * p + 2) ≠ 0 := by
    rw [show e * (m + 2 * p + 1) * (m + 2 * p + 2) = e * (m + 2 * p + 1) * (m + 2 * p + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H1)) (H2)
  refine ⟨⟨H3, hp4.1⟩, ⟨⟨⟨hp1.1, H4⟩, hn2⟩, mul_ne_zero (H1) (H2)⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  generalize eD3 : m + 2 * p + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule33_fractional_real : rule33.HoldsF .real := rule33_reduction Laws.real

theorem rule33_fractional_complex : rule33.HoldsF .complex := rule33_reduction Laws.complex

theorem rule117_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule117.conditions rule117.body rule117.result rule117.integrals :=
      by
  refine L.reduction_near (derivative% rule117) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule117, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 0 ^ 2 - 4 * a * b ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * b = (-4) * a * b by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)
  have hn2 : a + b * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 b x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) hn1
        (by linear_combination 1 * h)
  have hn3 : a + b * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H1
  have hn5 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn4
        (by linear_combination 1 * h)
  have hn6 : c + d * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root
      (c + d * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H7 hn3)) ((L.root_ne H6 hn6))
  have hn8 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination x * h)
  have hn9 : e * (2 * m + 5) ≠ 0 := by
    rw [show e * (2 * m + 5) = e * (2 * m + 5) by ring]
    exact mul_ne_zero (hn8) (H4)
  refine ⟨⟨H5, ⟨H6, H7⟩, hn7⟩, ⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, hn9⟩, H4⟩, fun _ => hn6, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hn3)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H6 hn6)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  generalize P.pow (e * x) m = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (a + b * x ^ 2) 2 = X3 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(b * x ^ 2) + X3 ^ 2) + b * x ^ 2 = D2 at *
  generalize eD3 : 2 * m + 5 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule117_fractional_real : rule117.HoldsF .real := rule117_reduction Laws.real .real

theorem rule117_fractional_complex : rule117.HoldsF .complex := rule117_reduction Laws.complex
    .complex

end

end OSR.Rubi.S1_1_2_8
