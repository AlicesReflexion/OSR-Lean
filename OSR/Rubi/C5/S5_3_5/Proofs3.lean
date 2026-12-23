module

public import OSR.Rubi.C5.S5_3_5.Stated
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi.S5_3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 5.3.5 #7. -/
theorem rule7_listRule7_reduction (L : Laws I P) (O : OrderLaws I) (ac : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule7_listRule7.conditions rule7_listRule7.body
        rule7_listRule7.result rule7_listRule7.integrals := by
  refine L.reduction (derivative% rule7_listRule7) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7_listRule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k2 : 𝕜)) (r := (e + f * x) ^ k2) k2
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hn1 : a + I.arctan (c + d * x) * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H7)
      (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.arctan (c + d * x)) (e := (k1 : 𝕜)) (r := (a + I.arctan
      (c + d * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c + d * x) = (a + I.arctan (c + d * x) * b) by ring, ])
  have hz1 : (e + f * x) ^ (k2 + 1) = (e + f * x) ^ k2 * (e + f * x) := zpow_shift (n := k2)
      (L.pow.ne_zero _ _ H5) 1 1 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero,
      zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := e + f * x) (e := (k2 : 𝕜) + 1) (r := (e + f * x) ^ k2 * (e + f * x))
      (k2 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  have hp4 := L.int_pow (v := e + f * x) (e := (k2 : 𝕜) + 1 + -1) (r := (e + f * x) ^ k2) k2
      ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (rfl)
  have hz2 : (a + I.arctan (c + d * x) * b) ^ (k1 - 1) = (a + I.arctan (c + d * x) * b) ^ k1 *
      (a + I.arctan (c + d * x) * b)⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only
      [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := a + b * I.arctan (c + d * x)) (e := (k1 : 𝕜) + -1) (r := (a + I.arctan
      (c + d * x) * b) ^ k1 * (a + I.arctan (c + d * x) * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c + d * x) = (a + I.arctan (c + d * x) * b) by ring, hz2])
  have hp6 := L.int_pow (v := a + b * I.arctan (c + d * x)) (e := (k1 : 𝕜) + -1 * 1) (r :=
      (a + I.arctan (c + d * x) * b) ^ k1 * (a + I.arctan (c + d * x) * b)⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c + d * x) = (a + I.arctan (c + d * x) * b) by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : f * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show f * ((k2 : 𝕜) + 1) = f * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H1) (hn2)
  refine ⟨⟨⟨hp3.1, H6, hp6.1⟩, (ac.ne _ H6)⟩, ⟨⟨⟨⟨hp3.1, H6, hp2.1⟩, hn3⟩, hn3⟩,
      fun _ => FnDeriv.arctan ac H6 rfl⟩, ?_⟩
  have hn4 : a + I.arctan (c + d * x) * b ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx1 : 1 + (c + d * x) ^ 2 ≠ 0 := (ac.ne _ H6)
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.arctan (c + d * x) = X1 at *
  generalize (e + f * x) ^ k2 = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize eD1 : a + X1 * b = D1 at *
  generalize eD2 : 1 + (c + d * x) ^ 2 = D2 at *
  generalize eD3 : (k2 : 𝕜) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule7_listRule7_v2fractional_real : CRule.HoldsFX
    rule7_listRule7.heads rule7_listRule7 .real :=
  ⟨by simp [Supported, rule7_listRule7.heads], fun E _ => rule7_listRule7_reduction
      (Laws.realWith E) (OrderLaws.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule7_listRule7_v2fractional_complex : CRule.HoldsFX
    rule7_listRule7.heads rule7_listRule7 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule7_listRule7.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule7_listRule7_reduction (Laws.offLog E) (OrderLaws.offLog E) (ArctanCalc.offLog E)

/-- RUBI 5.3.5 #8. -/
theorem rule8_reduction (L : Laws I P) (O : OrderLaws I) (ac : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.reduction (derivative% rule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k2 : 𝕜)) (r := (e + f * x) ^ k2) k2
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hn1 : a + I.arctan (c + d * x)⁻¹ * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8)
      (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.arctan (c + d * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.arctan
      (c + d * x)⁻¹ * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c + d * x)⁻¹ = (a + I.arctan (c + d * x)⁻¹ * b) by ring, ])
  have hz1 : (e + f * x) ^ (k2 + 1) = (e + f * x) ^ k2 * (e + f * x) := zpow_shift (n := k2)
      (L.pow.ne_zero _ _ H5) 1 1 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero,
      zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := e + f * x) (e := (k2 : 𝕜) + 1) (r := (e + f * x) ^ k2 * (e + f * x))
      (k2 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  have hp4 := L.int_pow (v := e + f * x) (e := (k2 : 𝕜) + 1 + -1) (r := (e + f * x) ^ k2) k2
      ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (rfl)
  have hz2 : (a + I.arctan (c + d * x)⁻¹ * b) ^ (k1 - 1) = (a + I.arctan (c + d * x)⁻¹ * b) ^ k1 *
      (a + I.arctan (c + d * x)⁻¹ * b)⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only
      [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := a + b * I.arctan (c + d * x)⁻¹) (e := (k1 : 𝕜) + -1) (r :=
      (a + I.arctan (c + d * x)⁻¹ * b) ^ k1 * (a + I.arctan (c + d * x)⁻¹ * b)⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c + d * x)⁻¹ = (a + I.arctan (c + d * x)⁻¹ * b) by ring, hz2])
  have hp6 := L.int_pow (v := a + b * I.arctan (c + d * x)⁻¹) (e := (k1 : 𝕜) + -1 * 1) (r :=
      (a + I.arctan (c + d * x)⁻¹ * b) ^ k1 * (a + I.arctan (c + d * x)⁻¹ * b)⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c + d * x)⁻¹ = (a + I.arctan (c + d * x)⁻¹ * b) by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : c ^ 2 + 2 * c * d * x + d ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H7) (by
    rw [show 1 + (c + d * x)⁻¹ ^ 2 = (c ^ 2 + 2 * c * d * x + d ^ 2 * x ^ 2 + 1) * (1 /
        (c + d * x) ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : 1 + (c + d * x) ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn5 : f * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show f * ((k2 : 𝕜) + 1) = f * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H1) (hn4)
  refine ⟨⟨⟨hp3.1, ⟨H6, H7⟩, hp6.1⟩, hn3⟩, ⟨⟨⟨⟨hp3.1, ⟨H6, H7⟩, hp2.1⟩, hn5⟩, hn5⟩,
      fun _ => FnDeriv.arctan ac H7 rfl⟩, ?_⟩
  have hn6 : a + I.arctan (c + d * x)⁻¹ * b ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx1 : 1 + (c + d * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H7)
  have hn7 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hr : (1 + (c + d * x)⁻¹ ^ 2)⁻¹ = (c + d * x) ^ 2 * (1 + (c + d * x) ^ 2)⁻¹ :=
    (eq_inv_of_mul_eq_one_left (by field_simp <;> ring)).symm
  simp only [hr]
  generalize I.arctan (c + d * x)⁻¹ = X1 at *
  generalize (e + f * x) ^ k2 = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize eD1 : a + X1 * b = D1 at *
  generalize eD4 : (k2 : 𝕜) + 1 = D4 at *
  generalize c + d * x = D2 at *
  generalize eD5 : 1 + D2 ^ 2 = D5 at *
  field_simp
  subst eD1 eD4 eD5
  ring

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_reduction (Laws.realWith E)
      (OrderLaws.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule8.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule8_reduction (Laws.offLog E) (OrderLaws.offLog E) (ArctanCalc.offLog E)

end OSR.Rubi.S5_3_5
