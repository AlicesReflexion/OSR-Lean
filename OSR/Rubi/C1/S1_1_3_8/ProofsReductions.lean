module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_8.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.8: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi.S1_1_3_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "e" = e, env "f" = f, env "q" = q, env "g" = g, env "r" = r, env "h" =
      h₀, env "n" = n, env "a" = a, env "c" = c at *
  obtain ⟨rfl, rfl, hq1, hq2, H1, H2, H3⟩ := hc
  obtain rfl : n = 4 * (m + 1) := by linear_combination -hq1
  obtain rfl : a = -(c * e) / h₀ := (eq_div_iff (H1)).2 (by linear_combination hq2)
  obtain ⟨⟨H4, ⟨H5, H6⟩, H7⟩, ⟨H8, H9⟩, H10⟩ := hF
  replace H9 := H9.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hp1 := L.shift (v := x) (e := (4 * (m + 1)) * 4⁻¹) (r := P.pow x m * x) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := 3 * (4 * (m + 1)) * 4⁻¹) (r := P.pow x m ^ 3 * x ^ 3) 3 3 H4
      rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := 4 * (m + 1)) (r := P.pow x m ^ 4 * x ^ 4) 4 4 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := x) (e := (4 * (m + 1)) * 2⁻¹) (r := P.pow x m ^ 2 * x ^ 2) 2 2 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := (4 * (m + 1)) * 4⁻¹ + -1) (r := P.pow x m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := x) (e := (4 * (m + 1)) * 2⁻¹ + -1) (r := P.pow x m ^ 2 * x) 2 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := x) (e := (4 * (m + 1)) + -1) (r := P.pow x m ^ 4 * x ^ 3) 4 3 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, and_true] at H9 H10 ⊢
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp8 := L.half_pow (v := -(c * e) / h₀ + c * (P.pow x m ^ 4 * x ^ 4)) (e := 3 * 2⁻¹)
      (r := I.root (-(c * e) / h₀ + c * (P.pow x m ^ 4 * x ^ 4)) 2 *
      (-(c * e) / h₀ + c * (P.pow x m ^ 4 * x ^ 4))) 1 H9
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
        pow_zero, pow_one, mul_one, one_mul])
  simp only [hp8.2, and_true]
  have hn1 : e ≠ 0 := fun h => H3 (by
    rw [show -(c * e) / h₀ = e * (-c / h₀) by (field_simp <;> ring), h, zero_mul])
  have hn2 : m + 1 ≠ 0 := fun h => H2 (by linear_combination 4 * h)
  have hn3 : c ≠ 0 := fun h => H3 (by
    rw [show -(c * e) / h₀ = c * (-e / h₀) by (field_simp <;> ring), h, zero_mul])
  have hn4 : -(c * e) / h₀ * c * (4 * (m + 1)) * I.root (-(c * e) / h₀ + c *
      (P.pow x m ^ 4 * x ^ 4)) 2 ≠ 0 := by
    rw [show -(c * e) / h₀ * c * (4 * (m + 1)) * I.root (-(c * e) / h₀ + c *
      (P.pow x m ^ 4 * x ^ 4)) 2 = ((-4) * e * I.root (-(c * e) / h₀ + c * (P.pow x m ^ 4 * x ^ 4))
      2 * (m + 1) * c ^ 2) / (h₀) by (generalize I.root (-(c * e) / h₀ + c *
      (P.pow x m ^ 4 * x ^ 4)) 2 = X2 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
      ((L.root_ne hr1 (L.pow.ne_zero _ _ H9)))) (hn2)) (pow_ne_zero _ hn3)) (H1)
  refine ⟨⟨⟨⟨hp1.1, hp4.1⟩, ⟨hp3.1, hr1⟩, hn4⟩, fun _ => (L.pow.ne_zero _ _ H9)⟩, ?_⟩
  have hx1 : I.root (-(c * e) / h₀ + c * (P.pow x m ^ 4 * x ^ 4)) 2 ≠ 0 :=
      (L.root_ne hr1 (L.pow.ne_zero _ _ H9))
  have hx2 : -(c * e) / h₀ + c * (P.pow x m ^ 4 * x ^ 4) ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow x m = X1 at *
  generalize I.root (-(c * e) / h₀ + c * (X1 ^ 4 * x ^ 4)) 2 = X2 at *
  generalize eD1 : -(c * e) / h₀ + c * (X1 ^ 4 * x ^ 4) = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule1_fractional_real : rule1.HoldsF .real := (rule1_reduction Laws.real).noIntegrals

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
    (rule1_reduction Laws.complex).noIntegrals

end

end OSR.Rubi.S1_1_3_8
