module

public import OSR.FractionalPower.ComplexArccosh
public import OSR.Rubi.C1.S1_1_2_5.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.2.5 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_1_2_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule22` with a change: the condition a d ≠ b c; the tests on the signs of quotients of the
parameters are not needed. Without it: the result divides by b c - a d, so it has no value where
that is 0, although the integrand has one. -/
def rule22_nondegenerate : CRule := {rule22 with
  id := rule22.id ++ "_nondegenerate"
  conditions := [.ne (.var "e") (.int 0), .ne (.var "f") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rule22_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22_nondegenerate.conditions rule22_nondegenerate.body rule22_nondegenerate.result rule22_nondegenerate.integrals := by
  refine L.reduction (derivative% rule22_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule22_nondegenerate, rule22, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  replace H9 := H9.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.half_pow (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2)) 1 H9
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H10 ⊢
  have hn1 : a + b * x ^ 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2)) * h)
  have hn2 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H9))) (hn1)
  have hn3 : I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) = I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H9))) ((L.pow.ne_zero _ _ H9))
  have hn4 : a * d - b * c ≠ 0 := fun h => H7 (by linear_combination h)
  have hn5 : b * c + -1 * a * d ≠ 0 := fun h => hn4 (by linear_combination -h)
  refine ⟨⟨⟨H8, hr1, hn2⟩, H8, Or.inr hp1.1, hn3⟩, ⟨hn5, hn5⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H9))
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx2 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  generalize eD3 : c + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule22_nondegenerate_fractional_real : rule22_nondegenerate.HoldsF .real := rule22_nondegenerate_reduction Laws.real

theorem rule22_nondegenerate_fractional_complex : rule22_nondegenerate.HoldsF .complex := rule22_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule23` with a change: the condition a d ≠ b c; the tests on the signs of quotients of the
parameters are not needed. Without it: the result divides by b c - a d, so it has no value where
that is 0, although the integrand has one. -/
def rule23_nondegenerate : CRule := {rule23 with
  id := rule23.id ++ "_nondegenerate"
  conditions := [.ne (.var "e") (.int 0), .ne (.var "f") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rule23_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions rule23_nondegenerate.body rule23_nondegenerate.result rule23_nondegenerate.integrals := by
  refine L.reduction (derivative% rule23_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule23_nondegenerate, rule23, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  replace H9 := H9.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.half_pow (v := e + f * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2)) 1 H8
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hr2 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp2 := L.half_pow (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2)) 1 H9
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true] at H10 ⊢
  have hn1 : a + b * x ^ 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2)) * h)
  have hn2 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr2 (L.pow.ne_zero _ _ H9))) (hn1)
  have hn3 : I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) = I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr2 (L.pow.ne_zero _ _ H9))) ((L.pow.ne_zero _ _ H9))
  have hn4 : a * d - b * c ≠ 0 := fun h => H7 (by linear_combination h)
  have hn5 : b * c + -1 * a * d ≠ 0 := fun h => hn4 (by linear_combination -h)
  refine ⟨⟨⟨hr1, hr2, hn2⟩, hr1, Or.inr hp2.1, hn3⟩, ⟨hn5, hn5⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne hr2 (L.pow.ne_zero _ _ H9))
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx2 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize I.root (e + f * x ^ 2) 2 = X1 at *
  generalize I.root (c + d * x ^ 2) 2 = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  generalize eD3 : c + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real := rule23_nondegenerate_reduction Laws.real

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex := rule23_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule5` with a change: the condition a d ≠ b c; the tests on the signs of quotients of the
parameters are not needed. Without it: the result divides by b c - a d, so it has no value where
that is 0, although the integrand has one. -/
def rule5_nondegenerate : CRule := {rule5 with
  id := rule5.id ++ "_nondegenerate"
  conditions := [.ne (.var "e") (.int 0), .ne (.var "f") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rule5_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule5_nondegenerate.conditions rule5_nondegenerate.body rule5_nondegenerate.result rule5_nondegenerate.integrals := by
  refine L.reduction_near (derivative% rule5_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule5_nondegenerate, rule5, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  replace H9 := H9.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.half_pow (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2)) 1 H9
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H10 ⊢
  have hn1 : 0 ^ 2 - 4 * a * b ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * b = (-4) * a * b by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn2 : a + b * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 b x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn1 (by linear_combination 1 * h)
  have hn3 : a + b * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne H8 hn3)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H9)))
  have hn5 : I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) = I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H9))) ((L.pow.ne_zero _ _ H9))
  have hn6 : a * d - b * c ≠ 0 := fun h => H7 (by linear_combination h)
  have hn7 : b * c + -1 * a * d ≠ 0 := fun h => hn6 (by linear_combination -h)
  refine ⟨⟨⟨⟨H8, hr1⟩, hn4⟩, H8, Or.inr hp1.1, hn5⟩, ⟨hn7, hn7⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne H8 hn3)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H9))
  have hx3 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H8
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : b * (-(d * x ^ 2) + X1 ^ 2) + -1 * (-(b * x ^ 2) + X2 ^ 2) * d = D1 at *
  generalize eD2 : (-(d * x ^ 2) + X1 ^ 2) + d * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real := rule5_nondegenerate_reduction Laws.real .real

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex := rule5_nondegenerate_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule9` with a change: the condition a d ≠ b c. Without it: the result divides by b c - a d, so
it has no value where that is 0, although the integrand has one. -/
def rule9_nondegenerate : CRule := {rule9 with
  id := rule9.id ++ "_nondegenerate"
  conditions := rule9.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rule9_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions rule9_nondegenerate.body rule9_nondegenerate.result rule9_nondegenerate.integrals := by
  refine L.reduction (derivative% rule9_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9_nondegenerate, rule9, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  replace H8 := H8.resolve_left (Laws.not_int 3 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 4) (e := 1 * 4⁻¹) (r := (P.pow (a + b * x ^ 4) (3 * 4⁻¹))⁻¹ * (a + b * x ^ 4)) (-1) 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c + d * x ^ 4 ≠ 0 := fun h => H9 (by linear_combination P.pow (a + b * x ^ 4) (3 * 4⁻¹) * h)
  have hn2 : c + d * x ^ 4 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : a * d - b * c ≠ 0 := fun h => H7 (by linear_combination h)
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn3 (by linear_combination -h)
  refine ⟨⟨⟨Or.inr H8, (L.pow_ne H8)⟩, Or.inr hp1.1, hn2⟩, ⟨hn4, hn4⟩, ?_⟩
  have hx1 : P.pow (a + b * x ^ 4) (3 * 4⁻¹) ≠ 0 := (L.pow_ne H8)
  generalize P.pow (a + b * x ^ 4) (3 * 4⁻¹) = X1 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : c + d * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real := rule9_nondegenerate_reduction Laws.real

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex := rule9_nondegenerate_reduction Laws.complex

end

end OSR.Rubi.S1_1_2_5
