module

public import OSR.FractionalPower.ComplexArccosh
public import OSR.Rubi.C1.S1_1_1_4.Stated
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.1.4 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_1_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule24` with a change: the condition a d ≠ b c; the tests that 2 m is an integer and m < -1 are
replaced by m ≠ -1. Without it: the result divides by (m + 1)(b c - a d), so it has no value where
that is 0, although the integrand has one. -/
def rule24_nondegenerate : CRule := {rule24 with
  id := rule24.id ++ "_nondegenerate"
  conditions := [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.var "h") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rule24_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule24_nondegenerate.conditions rule24_nondegenerate.body rule24_nondegenerate.result rule24_nondegenerate.integrals := by
  refine L.reduction_near (derivative% rule24_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule24_nondegenerate, rule24, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10, H11⟩ := hF
  have hn1 := L.of_root_ne H10 H11
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn3 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) hn2 (by linear_combination 1 * h)
  have hn4 : e + f * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn6 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn5 (by linear_combination 1 * h)
  have hn7 : g + h₀ * x ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H11) ((L.root_ne H8 hn4))) ((L.root_ne H9 hn7))
  have hn9 : a * d - b * c ≠ 0 := fun h => H6 (by linear_combination h)
  have hn10 : (m + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) = (-1) * (m + 1) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn9)
  have hn11 : 2 * (m + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * (m + 1) * (b * c + -1 * a * d) = (-2) * (m + 1) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn9)
  refine ⟨⟨hp1.1, ⟨⟨H10, H8⟩, H9⟩, hn8⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H10⟩, H8⟩, H9⟩, hn10⟩, hn11⟩, ⟨fun _ => hn1, fun _ => hn4⟩, fun _ => hn7⟩, ?_⟩
  have hx1 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H8 hn4)
  have hx2 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H9 hn7)
  have hn12 : b * c + -1 * a * d ≠ 0 := fun h => hn9 (by linear_combination -h)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
  have hs3 := L.root_sq _ H10
  generalize P.pow (a + b * x) m = X1 at *
  generalize I.root (e + f * x) 2 = X2 at *
  generalize I.root (g + h₀ * x) 2 = X3 at *
  generalize I.root (c + d * x) 2 = X4 at *
  obtain rfl : e = -(f * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : g = -(h₀ * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : c = -(d * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(d * x) + X4 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(f * x) + X2 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X3 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : m + 1 = D4 at *
  generalize eD5 : b * (-(d * x) + X4 ^ 2) + -1 * a * d = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem rule24_nondegenerate_fractional_real : rule24_nondegenerate.HoldsF .real := rule24_nondegenerate_reduction Laws.real .real

theorem rule24_nondegenerate_fractional_complex : rule24_nondegenerate.HoldsF .complex := rule24_nondegenerate_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule32` with a change: the condition a d ≠ b c. Without it: the result divides by b c - a d, so
it has no value where that is 0, although the integrand has one. -/
def rule32_nondegenerate : CRule := {rule32 with
  id := rule32.id ++ "_nondegenerate"
  conditions := rule32.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rule32_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions rule32_nondegenerate.body rule32_nondegenerate.result rule32_nondegenerate.integrals := by
  refine L.reduction_near (derivative% rule32_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule32_nondegenerate, rule32, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨⟨H6, H7⟩, H8⟩, H9⟩, H10⟩ := hF
  replace H6 := H6.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp1 := L.half_pow (v := a + b * x) (e := 3 * 2⁻¹) (r := I.root (a + b * x) 2 * (a + b * x)) 1 H6
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H10 ⊢
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.1.2) hn1 (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) hn4 (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn7 (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H6))) ((L.root_ne H7 hn3))) ((L.root_ne H8 hn6))) ((L.root_ne H9 hn9))
  have hn11 : I.root (a + b * x) 2 * (a + b * x) * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * (a + b * x) * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (a + b * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (a + b * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H6))) ((L.root_ne H8 hn6))) ((L.root_ne H9 hn9))) ((L.pow.ne_zero _ _ H6))
  have hn12 : a * d - b * c ≠ 0 := fun h => H5 (by linear_combination h)
  have hn13 : b * c + -1 * a * d ≠ 0 := fun h => hn12 (by linear_combination -h)
  refine ⟨⟨⟨⟨⟨⟨hr1, H7⟩, H8⟩, H9⟩, hn10⟩, H7, ⟨⟨Or.inr hp1.1, H8⟩, H9⟩, hn11⟩, ⟨hn13, hn13⟩, ?_⟩
  have hx1 : I.root (a + b * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H6))
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H7 hn3)
  have hx3 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H8 hn6)
  have hx4 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H9 hn9)
  have hx5 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H7
  generalize I.root (a + b * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : a = -(b * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : b * (-(d * x) + X2 ^ 2) + -1 * (-(b * x) + X1 ^ 2) * d = D1 at *
  generalize eD2 : (-(b * x) + X1 ^ 2) + b * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real := rule32_nondegenerate_reduction Laws.real .real

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF .complex := rule32_nondegenerate_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule39` with a change: the conditions a f ≠ b e and a h ≠ b g; the tests that 2 m is an integer
and m ≤ -2 are replaced by m ≠ -1. Without it: the result divides by (m + 1)(b e - a f)(b g - a h),
so it has no value where that is 0, although the integrand has one. -/
def rule39_nondegenerate : CRule := {rule39 with
  id := rule39.id ++ "_nondegenerate"
  conditions := [.ne (.var "b") (.int 0), .ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)]}

theorem rule39_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule39_nondegenerate.conditions rule39_nondegenerate.body rule39_nondegenerate.result rule39_nondegenerate.integrals := by
  refine L.reduction_near (derivative% rule39_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule39_nondegenerate, rule39, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1 (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1) hn4 (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.2) hn7 (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H9 hn3)) ((L.root_ne H10 hn6))) ((L.root_ne H11 hn9))
  have hn11 : a * f - b * e ≠ 0 := fun h => H6 (by linear_combination h)
  have hn12 : a * h₀ - b * g ≠ 0 := fun h => H7 (by linear_combination h)
  have hn13 : (m + 1) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) ≠ 0 := by
    rw [show (m + 1) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) = (m + 1) * (a * f - b * e) * (a * h₀ - b * g) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (hn11)) (hn12)
  have hn14 : 2 * (m + 1) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) ≠ 0 := by
    rw [show 2 * (m + 1) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) = 2 * (m + 1) * (a * f - b * e) * (a * h₀ - b * g) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn11)) (hn12)
  refine ⟨⟨hp1.1, ⟨⟨H9, H10⟩, H11⟩, hn10⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H9⟩, H10⟩, H11⟩, hn13⟩, hn14⟩, ⟨fun _ => hn3, fun _ => hn6⟩, fun _ => hn9⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H9 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H10 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H11 hn9)
  have hn15 : b * e + -1 * a * f ≠ 0 := fun h => hn11 (by linear_combination -h)
  have hn16 : b * g + -1 * a * h₀ ≠ 0 := fun h => hn12 (by linear_combination -h)
  have hs1 := L.root_sq _ H9
  have hs2 := L.root_sq _ H10
  have hs3 := L.root_sq _ H11
  generalize P.pow (a + b * x) m = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(f * x) + X3 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : m + 1 = D4 at *
  generalize eD5 : b * (-(f * x) + X3 ^ 2) + -1 * a * f = D5 at *
  generalize eD6 : b * (-(h₀ * x) + X4 ^ 2) + -1 * a * h₀ = D6 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5 eD6
  ring

theorem rule39_nondegenerate_fractional_real : rule39_nondegenerate.HoldsF .real := rule39_nondegenerate_reduction Laws.real .real

theorem rule39_nondegenerate_fractional_complex : rule39_nondegenerate.HoldsF .complex := rule39_nondegenerate_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `listRule24` with a change: the condition a d ≠ b c; the tests that 2 m is an integer and m < -1
are replaced by m ≠ -1. Without it: the result divides by (m + 1)(b c - a d), so it has no value
where that is 0, although the integrand has one. -/
def listRule24_nondegenerate : CRule := {listRule24 with
  id := listRule24.id ++ "_nondegenerate"
  conditions := [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.var "h") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem listRule24_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" listRule24_nondegenerate.conditions listRule24_nondegenerate.body listRule24_nondegenerate.result listRule24_nondegenerate.integrals := by
  refine L.reduction_near (derivative% listRule24_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule24_nondegenerate, listRule24, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10, H11⟩ := hF
  have hn1 := L.of_root_ne H10 H11
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn3 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) hn2 (by linear_combination 1 * h)
  have hn4 : e + f * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn6 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn5 (by linear_combination 1 * h)
  have hn7 : g + h₀ * x ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H11) ((L.root_ne H8 hn4))) ((L.root_ne H9 hn7))
  have hn9 : a * d - b * c ≠ 0 := fun h => H6 (by linear_combination h)
  have hn10 : (m + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) = (-1) * (m + 1) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn9)
  have hn11 : 2 * (m + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * (m + 1) * (b * c + -1 * a * d) = (-2) * (m + 1) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn9)
  refine ⟨⟨hp1.1, ⟨⟨H10, H8⟩, H9⟩, hn8⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H10⟩, H8⟩, H9⟩, hn10⟩, hn11⟩, ⟨fun _ => hn1, fun _ => hn4⟩, fun _ => hn7⟩, ?_⟩
  have hx1 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H8 hn4)
  have hx2 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H9 hn7)
  have hn12 : b * c + -1 * a * d ≠ 0 := fun h => hn9 (by linear_combination -h)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
  have hs3 := L.root_sq _ H10
  generalize P.pow (a + b * x) m = X1 at *
  generalize I.root (e + f * x) 2 = X2 at *
  generalize I.root (g + h₀ * x) 2 = X3 at *
  generalize I.root (c + d * x) 2 = X4 at *
  obtain rfl : e = -(f * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : g = -(h₀ * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : c = -(d * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(d * x) + X4 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(f * x) + X2 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X3 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : m + 1 = D4 at *
  generalize eD5 : b * (-(d * x) + X4 ^ 2) + -1 * a * d = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem listRule24_nondegenerate_fractional_real : listRule24_nondegenerate.HoldsF .real := listRule24_nondegenerate_reduction Laws.real .real

theorem listRule24_nondegenerate_fractional_complex : listRule24_nondegenerate.HoldsF .complex := listRule24_nondegenerate_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `listRule31` with a change: the condition a d ≠ b c. Without it: the result divides by b c - a
d, so it has no value where that is 0, although the integrand has one. -/
def listRule31_nondegenerate : CRule := {listRule31 with
  id := listRule31.id ++ "_nondegenerate"
  conditions := listRule31.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem listRule31_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" listRule31_nondegenerate.conditions listRule31_nondegenerate.body listRule31_nondegenerate.result listRule31_nondegenerate.integrals := by
  refine L.reduction_near (derivative% listRule31_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule31_nondegenerate, listRule31, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨⟨H6, H7⟩, H8⟩, H9⟩, H10⟩ := hF
  replace H6 := H6.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp1 := L.half_pow (v := a + b * x) (e := 3 * 2⁻¹) (r := I.root (a + b * x) 2 * (a + b * x)) 1 H6
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H10 ⊢
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.1.2) hn1 (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) hn4 (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn7 (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H6))) ((L.root_ne H7 hn3))) ((L.root_ne H8 hn6))) ((L.root_ne H9 hn9))
  have hn11 : I.root (a + b * x) 2 * (a + b * x) * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * (a + b * x) * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (a + b * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (a + b * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H6))) ((L.root_ne H8 hn6))) ((L.root_ne H9 hn9))) ((L.pow.ne_zero _ _ H6))
  have hn12 : a * d - b * c ≠ 0 := fun h => H5 (by linear_combination h)
  have hn13 : b * c + -1 * a * d ≠ 0 := fun h => hn12 (by linear_combination -h)
  refine ⟨⟨⟨⟨⟨⟨hr1, H7⟩, H8⟩, H9⟩, hn10⟩, H7, ⟨⟨Or.inr hp1.1, H8⟩, H9⟩, hn11⟩, ⟨hn13, hn13⟩, ?_⟩
  have hx1 : I.root (a + b * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H6))
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H7 hn3)
  have hx3 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H8 hn6)
  have hx4 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H9 hn9)
  have hx5 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H7
  generalize I.root (a + b * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : a = -(b * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : b * (-(d * x) + X2 ^ 2) + -1 * (-(b * x) + X1 ^ 2) * d = D1 at *
  generalize eD2 : (-(b * x) + X1 ^ 2) + b * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule31_nondegenerate_fractional_real : listRule31_nondegenerate.HoldsF .real := listRule31_nondegenerate_reduction Laws.real .real

theorem listRule31_nondegenerate_fractional_complex : listRule31_nondegenerate.HoldsF .complex := listRule31_nondegenerate_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `listRule37` with a change: the conditions a f ≠ b e and a h ≠ b g; the tests that 2 m is an
integer and m ≤ -2 are replaced by m ≠ -1. Without it: the result divides by (m + 1)(b e - a f)(b g
- a h), so it has no value where that is 0, although the integrand has one. -/
def listRule37_nondegenerate : CRule := {listRule37 with
  id := listRule37.id ++ "_nondegenerate"
  conditions := [.ne (.var "b") (.int 0), .ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)]}

theorem listRule37_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" listRule37_nondegenerate.conditions listRule37_nondegenerate.body listRule37_nondegenerate.result listRule37_nondegenerate.integrals := by
  refine L.reduction_near (derivative% listRule37_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule37_nondegenerate, listRule37, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1 (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1) hn4 (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.2) hn7 (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H9 hn3)) ((L.root_ne H10 hn6))) ((L.root_ne H11 hn9))
  have hn11 : a * f - b * e ≠ 0 := fun h => H6 (by linear_combination h)
  have hn12 : a * h₀ - b * g ≠ 0 := fun h => H7 (by linear_combination h)
  have hn13 : (m + 1) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) ≠ 0 := by
    rw [show (m + 1) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) = (m + 1) * (a * f - b * e) * (a * h₀ - b * g) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (hn11)) (hn12)
  have hn14 : 2 * (m + 1) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) ≠ 0 := by
    rw [show 2 * (m + 1) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) = 2 * (m + 1) * (a * f - b * e) * (a * h₀ - b * g) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn11)) (hn12)
  refine ⟨⟨hp1.1, ⟨⟨H9, H10⟩, H11⟩, hn10⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H9⟩, H10⟩, H11⟩, hn13⟩, hn14⟩, ⟨fun _ => hn3, fun _ => hn6⟩, fun _ => hn9⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H9 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H10 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H11 hn9)
  have hn15 : b * e + -1 * a * f ≠ 0 := fun h => hn11 (by linear_combination -h)
  have hn16 : b * g + -1 * a * h₀ ≠ 0 := fun h => hn12 (by linear_combination -h)
  have hs1 := L.root_sq _ H9
  have hs2 := L.root_sq _ H10
  have hs3 := L.root_sq _ H11
  generalize P.pow (a + b * x) m = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(f * x) + X3 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : m + 1 = D4 at *
  generalize eD5 : b * (-(f * x) + X3 ^ 2) + -1 * a * f = D5 at *
  generalize eD6 : b * (-(h₀ * x) + X4 ^ 2) + -1 * a * h₀ = D6 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5 eD6
  ring

theorem listRule37_nondegenerate_fractional_real : listRule37_nondegenerate.HoldsF .real := listRule37_nondegenerate_reduction Laws.real .real

theorem listRule37_nondegenerate_fractional_complex : listRule37_nondegenerate.HoldsF .complex := listRule37_nondegenerate_reduction Laws.complex .complex

end

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule25` with a change: the conditions (b g - a h)(d g - c h) > 0 and (b g - a h)(f g - e h) >
0. Without it: over ℝ the result contains square roots of (b g - a h)(c + d x)/((d g - c h)(a + b
x)) and of (b g - a h)(e + f x)/((f g - e h)(a + b x)). Where the integrand has a value, these have
one only if the constant factors are positive. -/
def rule25_nondegenerate : CRule := {rule25 with
  id := rule25.id ++ "_nondegenerate"
  conditions := [.gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h")))) (.int 0), .gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")))) (.int 0)]}

theorem rule25_nondegenerate_fractional_real : rule25_nondegenerate.HoldsF .real := by
  refine antiderivSubstHoldsF_near (by decide) fun env hc => ?_
  have c1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  have c2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp [CondF, DefinedF, evalF, real_lt] at c1 c2
  have a1 : 0 < (env "b" * env "g" + -1 * env "a" * env "h") *
      (env "d" * env "g" + -1 * env "c" * env "h") := by linarith
  have a2 : 0 < (env "b" * env "g" + -1 * env "a" * env "h") *
      (env "f" * env "g" + -1 * env "e" * env "h") := by linarith
  have hA := left_ne_zero_of_mul a1.ne'
  have hB := right_ne_zero_of_mul a1.ne'
  have hC := right_ne_zero_of_mul a2.ne'
  obtain ⟨α, eα⟩ : ∃ α, α = (env "b" * env "g" + -1 * env "a" * env "h") *
      (env "d" * env "g" + -1 * env "c" * env "h")⁻¹ := ⟨_, rfl⟩
  obtain ⟨β, eβ⟩ : ∃ β, β = (env "b" * env "g" + -1 * env "a" * env "h") *
      (env "f" * env "g" + -1 * env "e" * env "h")⁻¹ := ⟨_, rfl⟩
  have hα : 0 < α := by rw [eα]; exact mul_inv_pos_of_mul_pos a1
  have hβ : 0 < β := by rw [eβ]; exact mul_inv_pos_of_mul_pos a2
  refine ⟨2 * √α * √β, fun v => √(env "g" + env "h" * v) * (√(env "a" + env "b" * v))⁻¹,
    fun v hn => ?_⟩
  have hF := hn.self_of_nhds
  dsimp only [rule25_nondegenerate, rule25] at hF hn ⊢
  simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_root, CondF,
      RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] at hF hn ⊢
  have hp : 0 < env "a" + env "b" * v := by
    refine linear_pos_of_near ?_ (hn.mono fun w hw => hw.1)
    by_contra h
    push_neg at h
    exact hA (by rw [h.1, h.2]; ring)
  have hq : 0 < env "c" + env "d" * v :=
    arg_pos_of_sqrt_ne (left_ne_zero_of_mul (left_ne_zero_of_mul hF.2.2))
  have hr : 0 < env "e" + env "f" * v :=
    arg_pos_of_sqrt_ne (right_ne_zero_of_mul (left_ne_zero_of_mul hF.2.2))
  have hs : 0 < env "g" + env "h" * v :=
    arg_pos_of_sqrt_ne (right_ne_zero_of_mul hF.2.2)
  have ed := hasStrictDerivAt_sqrt_ratio hp hs
  obtain ⟨u1, u2⟩ := sqrt_scaled_ratio hα eα hp hq
  obtain ⟨w1, w2⟩ := sqrt_scaled_ratio hβ eβ hp hr
  have y2 := sqrt_ratio_sq hp hs
  have P0 := (Real.sqrt_pos.2 hp).ne'
  have Q0 := (Real.sqrt_pos.2 hq).ne'
  have R0 := (Real.sqrt_pos.2 hr).ne'
  have S0 := (Real.sqrt_pos.2 hs).ne'
  have a0 := (Real.sqrt_pos.2 hα).ne'
  have b0 := (Real.sqrt_pos.2 hβ).ne'
  have P2 := Real.sq_sqrt hp.le
  have QR := mul_ne_zero Q0 R0
  have kB := mul_ne_zero hB hp.ne'
  have kC := mul_ne_zero hC hp.ne'
  have l1 := hp.le
  have l2 := hq.le
  have l3 := hr.le
  have l4 := hs.le
  have l5 := u1.le
  have l6 := w1.le
  refine ⟨(by
    try simp only [not_false_eq_true, true_and, and_true]
    tauto), fun E hE hx => ?_, ?_, _, ed, ?_, ?_⟩
  · change E "x" = v at hx
    change (_ : Prop) ∧ _
    simp only [hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "c" (by decide) (by decide), hE "d" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by decide), hE "g" (by decide) (by decide), hE "h" (by decide) (by decide),  hx]
    refine ⟨(by
    try simp only [not_false_eq_true, true_and, and_true]
    tauto), ?_⟩
    rw [u2, w2]
    generalize √(env "a" + env "b" * v) = P at *
    generalize √(env "c" + env "d" * v) = Q at *
    generalize √(env "e" + env "f" * v) = R at *
    generalize √(env "g" + env "h" * v) = S at *
    rw [← P2]
    field_simp
  all_goals clear hn hF
  all_goals
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g, env "h" = h at *
  all_goals
    have z1 : 1 + (b * c + -1 * a * d) * (√(g + h * v) * (√(a + b * v))⁻¹) ^ 2 *
        (d * g + -1 * c * h)⁻¹ =
        (b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹ := by
      rw [y2]
      have h0 := hp.ne'
      have hn := hB
      obtain ⟨N, eN⟩ : ∃ N, N = d * g + -1 * c * h := ⟨_, rfl⟩
      rw [← eN] at hn ⊢
      field_simp
      rw [eN]
      ring
    have z2 : 1 + (b * e + -1 * a * f) * (√(g + h * v) * (√(a + b * v))⁻¹) ^ 2 *
        (f * g + -1 * e * h)⁻¹ =
        (b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ := by
      rw [y2]
      have h0 := hp.ne'
      have hn := hC
      obtain ⟨N, eN⟩ : ∃ N, N = f * g + -1 * e * h := ⟨_, rfl⟩
      rw [← eN] at hn ⊢
      field_simp
      rw [eN]
      ring
    have z3 : h + -1 * b * (√(g + h * v) * (√(a + b * v))⁻¹) ^ 2 =
        -(b * g + -1 * a * h) * (a + b * v)⁻¹ := by
      rw [y2]
      have := hp.ne'
      field_simp
      ring
    have z4 : h + -1 * b * (√(g + h * v) * (√(a + b * v))⁻¹) ^ 2 ≠ 0 := by
      rw [z3]
      exact mul_ne_zero (neg_ne_zero.2 hA) (inv_ne_zero hp.ne')
  · rw [z1, z2]
    have := mul_ne_zero (mul_ne_zero z4 (Real.sqrt_pos.2 u1).ne') (Real.sqrt_pos.2 w1).ne'
    exact (by
    try simp only [not_false_eq_true, true_and, and_true]
    tauto)
  · have : h * a - b * g ≠ 0 := fun k => hA (by linarith)
    positivity
  · rw [z1, z2, z3, u2, w2]
    have e1 : h * a - b * g = -(b * g + -1 * a * h) := by ring
    rw [e1]
    generalize b * g + -1 * a * h = A at *
    generalize √(a + b * v) = P at *
    rw [← P2]
    field_simp

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule31` with a change: the conditions (b e - a f)(d e - c f) > 0 and (b e - a f)(f g - e h) <
0. Without it: over ℝ the result contains square roots of (b e - a f)(c + d x)/((d e - c f)(a + b
x)) and of -(b e - a f)(g + h x)/((f g - e h)(a + b x)). Where the integrand has a value, these have
one only if the constant factors are positive. -/
def rule31_nondegenerate : CRule := {rule31 with
  id := rule31.id ++ "_nondegenerate"
  conditions := [.gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0), .gt (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))))]}

theorem rule31_nondegenerate_fractional_real : rule31_nondegenerate.HoldsF .real := by
  refine antiderivSubstHoldsF_near (by decide) fun env hc => ?_
  have c1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  have c2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp [CondF, DefinedF, evalF, real_lt] at c1 c2
  have a1 : 0 < (env "b" * env "e" + -1 * env "a" * env "f") *
      (env "d" * env "e" + -1 * env "c" * env "f") := by linarith
  have a2 : (env "b" * env "e" + -1 * env "a" * env "f") *
      (env "f" * env "g" + -1 * env "e" * env "h") < 0 := by linarith
  have hM := left_ne_zero_of_mul a1.ne'
  have hN := right_ne_zero_of_mul a1.ne'
  have hC := right_ne_zero_of_mul a2.ne
  obtain ⟨α, eα⟩ : ∃ α, α = (env "b" * env "e" + -1 * env "a" * env "f") *
      (env "d" * env "e" + -1 * env "c" * env "f")⁻¹ := ⟨_, rfl⟩
  obtain ⟨β, eβ⟩ : ∃ β, β = -(env "b" * env "e" + -1 * env "a" * env "f") *
      (env "f" * env "g" + -1 * env "e" * env "h")⁻¹ := ⟨_, rfl⟩
  have hα : 0 < α := by rw [eα]; exact mul_inv_pos_of_mul_pos a1
  have hβ : 0 < β := by rw [eβ]; exact mul_inv_pos_of_mul_pos (by linarith)
  refine ⟨2 * √α * ((env "f" * env "g" + -1 * env "e" * env "h") * √β)⁻¹,
    fun v => √(env "e" + env "f" * v) * (√(env "a" + env "b" * v))⁻¹, fun v hn => ?_⟩
  have hF := hn.self_of_nhds
  dsimp only [rule31_nondegenerate, rule31] at hF hn ⊢
  simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_root, CondF,
      RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] at hF hn ⊢
  have hp : 0 < env "a" + env "b" * v := by
    refine linear_pos_of_near ?_ (hn.mono fun w hw => by tauto)
    by_contra h
    push_neg at h
    exact hM (by rw [h.1, h.2]; ring)
  have hF0 : √(env "a" + env "b" * v) * √(env "c" + env "d" * v) * √(env "e" + env "f" * v) *
      √(env "g" + env "h" * v) ≠ 0 := by tauto
  have hs := arg_pos_of_sqrt_ne (right_ne_zero_of_mul hF0)
  have hr := arg_pos_of_sqrt_ne (right_ne_zero_of_mul (left_ne_zero_of_mul hF0))
  have hq := arg_pos_of_sqrt_ne (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hF0)))
  have ed := hasStrictDerivAt_sqrt_ratio hp hr
  obtain ⟨u1, u2⟩ := sqrt_scaled_ratio hα eα hp hq
  obtain ⟨w1, w2⟩ := sqrt_scaled_ratio hβ eβ hp hs
  have y2 := sqrt_ratio_sq hp hr
  have P0 := (Real.sqrt_pos.2 hp).ne'
  have Q0 := (Real.sqrt_pos.2 hq).ne'
  have R0 := (Real.sqrt_pos.2 hr).ne'
  have S0 := (Real.sqrt_pos.2 hs).ne'
  have a0 := (Real.sqrt_pos.2 hα).ne'
  have b0 := (Real.sqrt_pos.2 hβ).ne'
  have P2 := Real.sq_sqrt hp.le
  have kB := mul_ne_zero hN hp.ne'
  have kC := mul_ne_zero hC hp.ne'
  have l1 := hp.le
  have l2 := hq.le
  have l3 := hr.le
  have l4 := hs.le
  have l5 := u1.le
  have eM : -(env "b" * env "e" + -1 * env "a" * env "f") =
      -1 * (env "b" * env "e" + -1 * env "a" * env "f") := by ring
  rw [eM] at w1 w2 eβ
  have l6 := w1.le
  have l7 := mul_ne_zero (mul_ne_zero hC Q0) (Real.sqrt_pos.2 w1).ne'
  refine ⟨(by
    try simp only [not_false_eq_true, true_and, and_true]
    tauto), fun E hE hx => ?_, ?_, _, ed, ?_, ?_⟩
  · change E "x" = v at hx
    change (_ : Prop) ∧ _
    simp only [hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "c" (by decide) (by decide), hE "d" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by decide), hE "g" (by decide) (by decide), hE "h" (by decide) (by decide),  hx]
    refine ⟨(by
    try simp only [not_false_eq_true, true_and, and_true]
    tauto), ?_⟩
    rw [u2, w2]
    generalize √(env "a" + env "b" * v) = P at *
    generalize √(env "c" + env "d" * v) = Q at *
    generalize √(env "e" + env "f" * v) = R at *
    generalize √(env "g" + env "h" * v) = S at *
    field_simp
  all_goals clear hn hF
  all_goals
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g, env "h" = h at *
  all_goals
    have z1 : 1 + (b * c + -1 * a * d) * (√(e + f * v) * (√(a + b * v))⁻¹) ^ 2 *
        (d * e + -1 * c * f)⁻¹ =
        (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ := by
      rw [y2]
      have h0 := hp.ne'
      have hn := hN
      obtain ⟨N, eN⟩ : ∃ N, N = d * e + -1 * c * f := ⟨_, rfl⟩
      rw [← eN] at hn ⊢
      field_simp
      rw [eN]
      ring
    have z2 : 1 + -1 * (b * g + -1 * a * h) * (√(e + f * v) * (√(a + b * v))⁻¹) ^ 2 *
        (f * g + -1 * e * h)⁻¹ =
        -1 * (b * e + -1 * a * f) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ := by
      rw [y2]
      have h0 := hp.ne'
      have hn := hC
      obtain ⟨N, eN⟩ : ∃ N, N = f * g + -1 * e * h := ⟨_, rfl⟩
      rw [← eN] at hn ⊢
      field_simp
      rw [eN]
      ring
  · rw [z1, z2]
    have := mul_ne_zero (Real.sqrt_pos.2 u1).ne' (Real.sqrt_pos.2 w1).ne'
    exact (by
    try simp only [not_false_eq_true, true_and, and_true]
    tauto)
  · have : f * a - b * e ≠ 0 := fun k => hM (by linarith)
    positivity
  · rw [z1, z2, u2, w2]
    have e1 : f * a - b * e = -(b * e + -1 * a * f) := by ring
    have b2 := Real.sq_sqrt hβ.le
    rw [e1]
    generalize b * e + -1 * a * f = M at *
    generalize √(a + b * v) = P at *
    obtain ⟨N, eN⟩ : ∃ N, N = f * g + -1 * e * h := ⟨_, rfl⟩
    rw [← eN] at hC eβ ⊢
    have b3 : M = -(√β ^ 2 * N) := by
      rw [b2, eβ]
      field_simp
    rw [← P2, b3]
    field_simp

end OSR.Rubi.S1_1_1_4
