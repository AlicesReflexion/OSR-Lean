module

public import OSR.Rubi.C7.S7_3_4.Proofs4
public import OSR.Rubi.C7.S7_3_4.Proofs6

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs for every exponent -/

namespace OSR.Rubi.S7_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule78_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule78.conditions rule78.body rule78.result rule78.integrals := by
  refine L.reduction (derivative% rule78) rfl (by decide) fun env hc x hF => ?_
  simp only [rule78, OSR.Toolkit.Statements.lp49HyperRules_mul,
      OSR.Toolkit.Statements.lp49HyperRules_pow, OSR.Toolkit.Statements.lp49HyperRules_add,
      OSR.Rubi.S7_3_4.lp49HyperRules_atanh, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Ho1, Ho2⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq2
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * (f * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2 *
      (q + 1)) * (f * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1 + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c * x)⁻¹) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1 + -1) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 2) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c * x)⁻¹) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 2) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn1 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn3 : q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : c * d * ((-1) * 2 * (q + 1)) ^ 2 ≠ 0 := by
    rw [show c * d * ((-1) * 2 * (q + 1)) ^ 2 = 4 * c * d * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ hn3)
  have hn5 : c ^ 2 * d * ((-1) * 2 * (q + 1)) ≠ 0 := by
    rw [show c ^ 2 * d * ((-1) * 2 * (q + 1)) = (-2) * d * (q + 1) * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (pow_ne_zero _ hn1)
  have hn6 : ((-1) * 2 * (q + 1)) ^ 2 ≠ 0 := by
    rw [show ((-1) * 2 * (q + 1)) ^ 2 = 4 * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn3)
  refine ⟨⟨⟨⟨H1, H2⟩, ⟨H3, H4⟩, hp9.1⟩, ⟨hp10.1, hp1.1⟩, ⟨H3, H4⟩, H5⟩, ⟨⟨⟨⟨⟨⟨⟨H1, hp1.1⟩, ⟨H3,
      H4⟩, hp2.1⟩, hn4⟩, ⟨⟨hp3.1, hp1.1⟩, ⟨H3, H4⟩, H5⟩, hn5⟩, hn6⟩, hn5⟩,
      fun _ => FnDeriv.arctanh ic H4 rfl, fun _ => FnDeriv.arctanh ic H4 rfl⟩, ?_⟩
  have hn7 : f ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hn8 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination f * h)
  have hx1 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn9 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn10 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn11 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn9) (hn10)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn8))
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule78_fractional_real : rule78.HoldsF .real := rule78_reduction Laws.real .real .real

theorem rule78_fractional_complex : rule78.HoldsF .complex :=
    rule78_reduction Laws.complex .complex .complex

theorem rule90_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule90.conditions rule90.body rule90.result rule90.integrals := by
  refine L.reduction (derivative% rule90) rfl (by decide) fun env hc x hF => ?_
  simp only [rule90, OSR.Toolkit.Statements.lp48HyperRules_mul,
      OSR.Toolkit.Statements.lp48HyperRules_pow, OSR.Toolkit.Statements.lp48HyperRules_add,
      OSR.Rubi.S7_3_4.lp48HyperRules_atanh, OSR.Toolkit.Statements.lp48HyperRules_root, Conds,
      CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1, Ho1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H1, ⟨H2, H3⟩, H4⟩, H5, H6⟩ := hF
  have hn1 := L.of_root_ne H5 H6
  have hp1 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f * x)⁻¹) 1
      (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1 * 1 + -1) (r := P.pow (f * x) m *
      ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f * x) ^ 2)⁻¹) 1
      (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : d ≠ 0 := fun h => hn1 (by linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn3 : m ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn4 : c ≠ 0 := fun h => H2 (by linear_combination x * h)
  have hn5 : c ^ 2 * d * m ≠ 0 := by
    rw [show c ^ 2 * d * m = d * m * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn2) (hn3)) (pow_ne_zero _ hn4)
  have hn6 : c * m ≠ 0 := by
    rw [show c * m = c * m by ring]
    exact mul_ne_zero (hn4) (hn3)
  have hn7 : c ^ 2 * m ≠ 0 := by
    rw [show c ^ 2 * m = m * c ^ 2 by ring]
    exact mul_ne_zero (hn3) (pow_ne_zero _ hn4)
  refine ⟨⟨⟨⟨hp1.1, ⟨H2, H3⟩, hp4.1⟩, H5, H6⟩, ⟨hp5.1, ⟨H2, H3⟩, H4⟩, H5, H6⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H5⟩,
      ⟨H2, H3⟩, H4⟩, hn5⟩, hn6⟩, hn7⟩, fun _ => hn1, fun _ => FnDeriv.arctanh ic H3 rfl⟩, ?_⟩
  have hn8 : f ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hn9 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination f * h)
  have hx1 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn10 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn11 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn12 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn10) (hn11)) (mul_ne_zero (pow_ne_zero _ hn4)
        (pow_ne_zero _ hn9))
  have hs1 := L.root_sq _ H5
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  have hn13 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn10)) (hn11)
  have hd_hs1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn13
  obtain rfl : d = X4 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) := (eq_div_iff hd_hs1).2
      (by linear_combination -hs1)
  generalize eD1 : X4 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) + (-(c ^ 2 * (X4 ^ 2 /
      (-(c ^ 2 * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule90_fractional_real : rule90.HoldsF .real := rule90_reduction Laws.real .real .real

theorem rule90_fractional_complex : rule90.HoldsF .complex :=
    rule90_reduction Laws.complex .complex .complex

theorem rule98_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule98.conditions rule98.body rule98.result rule98.integrals := by
  refine L.reduction (derivative% rule98) rfl (by decide) fun env hc x hF => ?_
  simp only [rule98, OSR.Toolkit.Statements.lp48HyperRules_mul,
      OSR.Toolkit.Statements.lp48HyperRules_pow, OSR.Toolkit.Statements.lp48HyperRules_add,
      OSR.Rubi.S7_3_4.lp48HyperRules_atanh, OSR.Toolkit.Statements.lp48HyperRules_root, Conds,
      CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : x ≠ 0 := fun h => H1 (by linear_combination c * h)
  have hn2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => H5
      (by linear_combination x ^ 2 * h)
  have hn3 := L.of_root_ne H4 hn2
  have hn4 : d ≠ 0 := fun h => hn3 (by linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn7 : c ≠ 0 := fun h => H1 (by linear_combination x * h)
  have hn6 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H2) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn8 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H2) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1) * d * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn6)) (hn8)
  have hn10 : x * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = x * I.root (d +
        (-(c ^ 2 * d)) * x ^ 2) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne H4 hn9))
  have hn11 : d * x ≠ 0 := by
    rw [show d * x = d * x by ring]
    exact mul_ne_zero (hn4) (hn1)
  refine ⟨⟨⟨⟨H1, H2⟩, hp2.1⟩, H4, hn10⟩, ⟨⟨⟨H4, ⟨H1, H2⟩, H3⟩, hn11⟩, fun _ => hn3,
      fun _ => FnDeriv.arctanh ic H2 rfl⟩, ?_⟩
  have hx1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne H4 hn9)
  have hx2 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hn12 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn6) (hn8)) (mul_ne_zero (pow_ne_zero _ hn7)
        (pow_ne_zero _ hn1))
  have hs1 := L.root_sq _ H4
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X3 at *
  have hn13 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn6)) (hn8)
  have hd_hs1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn13
  obtain rfl : d = X3 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) := (eq_div_iff hd_hs1).2
      (by linear_combination -hs1)
  generalize eD1 : X3 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) + (-(c ^ 2 * (X3 ^ 2 /
      (-(c ^ 2 * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule98_fractional_real : rule98.HoldsF .real := rule98_reduction Laws.real .real

theorem rule98_fractional_complex : rule98.HoldsF .complex := rule98_reduction Laws.complex .complex

theorem rule100_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule100.conditions rule100.body rule100.result rule100.integrals :=
        by
  refine L.reduction (derivative% rule100) rfl (by decide) fun env hc x hF => ?_
  simp only [rule100, OSR.Toolkit.Statements.lp49HyperRules_mul,
      OSR.Toolkit.Statements.lp49HyperRules_pow, OSR.Toolkit.Statements.lp49HyperRules_add,
      OSR.Rubi.S7_3_4.lp49HyperRules_atanh, OSR.Toolkit.Statements.lp49HyperRules_root, Conds,
      CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1, Ho1, H1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H2, ⟨H3, H4⟩, H5⟩, H6, H7⟩ := hF
  have hn1 := L.of_root_ne H6 H7
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f * x) (e := m + 2) (r := P.pow (f * x) m * (f * x) ^ 2) 1 2 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : d ≠ 0 := fun h => hn1 (by linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn3 : f ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination x * h)
  have hn4 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn5 : d * f * (m + 1) ≠ 0 := by
    rw [show d * f * (m + 1) = d * f * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (hn2) (hn3)) (hn4)
  have hn6 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (hn3) (hn4)
  have hn7 : f ^ 2 * (m + 1) ≠ 0 := by
    rw [show f ^ 2 * (m + 1) = (m + 1) * f ^ 2 by ring]
    exact mul_ne_zero (hn4) (pow_ne_zero _ hn3)
  refine ⟨⟨⟨⟨hp1.1, ⟨H3, H4⟩, hp4.1⟩, H6, H7⟩, ⟨hp5.1, ⟨H3, H4⟩, H5⟩, H6, H7⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H6⟩,
      ⟨H3, H4⟩, H5⟩, hn5⟩, hn6⟩, hn7⟩, fun _ => hn1, fun _ => FnDeriv.arctanh ic H4 rfl⟩, ?_⟩
  have hn8 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn9 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination f * h)
  have hx1 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn10 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn11 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn12 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn10) (hn11)) (mul_ne_zero (pow_ne_zero _ hn8)
        (pow_ne_zero _ hn9))
  have hn13 : m + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hs1 := L.root_sq _ H6
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  have hn14 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn10)) (hn11)
  have hd_hs1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn14
  obtain rfl : d = X4 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) := (eq_div_iff hd_hs1).2
      (by linear_combination -hs1)
  generalize eD1 : X4 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) + (-(c ^ 2 * (X4 ^ 2 /
      (-(c ^ 2 * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  generalize eD4 : m + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule100_fractional_real : rule100.HoldsF .real := rule100_reduction Laws.real .real .real

theorem rule100_fractional_complex : rule100.HoldsF .complex :=
    rule100_reduction Laws.complex .complex .complex

theorem rule144_listRule152Section7_3_1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule144_listRule152Section7_3_1.conditions
        rule144_listRule152Section7_3_1.body rule144_listRule152Section7_3_1.result
        rule144_listRule152Section7_3_1.integrals := by
  refine L.reduction (derivative% rule144_listRule152Section7_3_1) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rule144_listRule152Section7_3_1, Conds, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨⟨H1, H2⟩, H3, H4⟩, H5⟩ := hF
  refine ⟨⟨⟨⟨H1, H2⟩, (L.pow.ne_zero _ _ H1)⟩, ⟨⟨H1, H2⟩, H3, H4⟩, (L.pow.ne_zero _ _ H1)⟩, ?_⟩
  ring

theorem rule144_listRule152Section7_3_1_fractional_complex : rule144_listRule152Section7_3_1.HoldsF
    .complex := rule144_listRule152Section7_3_1_reduction Laws.complex

end OSR.Rubi.S7_3_4
