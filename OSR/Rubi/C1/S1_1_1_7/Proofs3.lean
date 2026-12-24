module

public import OSR.FractionalPower.ComplexArccosh
public import OSR.Rubi.C1.S1_1_1_7.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.1.7 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_1_1_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule8` with a change: the conditions a d ≠ b c, a f ≠ b e, and a h ≠ b g; the tests that 2 m is
an integer and m < -1 are replaced by m ≠ -1. Without it: the result divides by (m + 1)(b c - a d)(b
e - a f)(b g - a h), so it has no value where that is 0, although the integrand has one. -/
def rule8_nondegenerate : CRule := {rule8 with
  id := rule8.id ++ "_nondegenerate"
  conditions := [.ne (.var "b") (.int 0), .ne (.var "B") (.int 0), .ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)]}

theorem rule8_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions rule8_nondegenerate.body rule8_nondegenerate.result rule8_nondegenerate.integrals := by
  refine L.reduction (derivative% rule8_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8_nondegenerate, rule8, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "A" = A, env "B" = B, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : a * d - b * c ≠ 0 := fun h => H7 (by linear_combination h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : a * h₀ - b * g ≠ 0 := fun h => H9 (by linear_combination h)
  have hn4 : (m + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) = (-1) * (m + 1) * (a * d - b * c) * (a * f - b * e) * (a * h₀ - b * g) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn1)) (hn2)) (hn3)
  have hn5 : 2 * (m + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) ≠ 0 := by
    rw [show 2 * (m + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) = (-2) * (m + 1) * (a * d - b * c) * (a * f - b * e) * (a * h₀ - b * g) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn1)) (hn2)) (hn3)
  have hn6 : I.root (c + d * x) 2 ≠ 0 := fun h => H14 (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn7 := L.of_root_ne H11 hn6
  have hn8 : c + d * x ≠ 0 := fun h => hn7 (by linear_combination h)
  have hn9 : I.root (e + f * x) 2 ≠ 0 := fun h => H14 (by linear_combination (I.root (c + d * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn10 := L.of_root_ne H12 hn9
  have hn11 : e + f * x ≠ 0 := fun h => hn10 (by linear_combination h)
  have hn12 : I.root (g + h₀ * x) 2 ≠ 0 := fun h => H14 (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2) * h)
  have hn13 := L.of_root_ne H13 hn12
  have hn14 : g + h₀ * x ≠ 0 := fun h => hn13 (by linear_combination h)
  refine ⟨⟨hp1.1, ⟨⟨H11, H12⟩, H13⟩, H14⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H11⟩, H12⟩, H13⟩, hn4⟩, hn5⟩, ⟨fun _ => hn8, fun _ => hn11⟩, fun _ => hn14⟩, ?_⟩
  have hn15 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn16 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn17 : b * g + -1 * a * h₀ ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hs1 := L.root_sq _ H11
  have hs2 := L.root_sq _ H12
  have hs3 := L.root_sq _ H13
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
  generalize eD5 : b * (-(d * x) + X2 ^ 2) + -1 * a * d = D5 at *
  generalize eD6 : b * (-(f * x) + X3 ^ 2) + -1 * a * f = D6 at *
  generalize eD7 : b * (-(h₀ * x) + X4 ^ 2) + -1 * a * h₀ = D7 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5 eD6 eD7
  ring

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real := rule8_nondegenerate_reduction Laws.real

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF .complex := rule8_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule13` with a change: the conditions a d ≠ b c, a f ≠ b e, and a h ≠ b g; the tests that 2 m
is an integer and m < -1 are replaced by m ≠ -1. Without it: the result divides by (m + 1)(b c - a
d)(b e - a f)(b g - a h), so it has no value where that is 0, although the integrand has one. -/
def rule13_nondegenerate : CRule := {rule13 with
  id := rule13.id ++ "_nondegenerate"
  conditions := [.ne (.var "b") (.int 0), .ne (.var "B") (.int 0), .ne (.var "C") (.int 0), .ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)]}

theorem rule13_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions rule13_nondegenerate.body rule13_nondegenerate.result rule13_nondegenerate.integrals := by
  refine L.reduction (derivative% rule13_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule13_nondegenerate, rule13, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "A" = A, env "B" = B, env "C" = C, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨H11, ⟨⟨H12, H13⟩, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : a * d - b * c ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H9 (by linear_combination h)
  have hn3 : a * h₀ - b * g ≠ 0 := fun h => H10 (by linear_combination h)
  have hn4 : (m + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) = (-1) * (m + 1) * (a * d - b * c) * (a * f - b * e) * (a * h₀ - b * g) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)) (hn2)) (hn3)
  have hn5 : 2 * (m + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) ≠ 0 := by
    rw [show 2 * (m + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) = (-2) * (m + 1) * (a * d - b * c) * (a * f - b * e) * (a * h₀ - b * g) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)) (hn2)) (hn3)
  have hn6 : I.root (c + d * x) 2 ≠ 0 := fun h => H15 (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn7 := L.of_root_ne H12 hn6
  have hn8 : c + d * x ≠ 0 := fun h => hn7 (by linear_combination h)
  have hn9 : I.root (e + f * x) 2 ≠ 0 := fun h => H15 (by linear_combination (I.root (c + d * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn10 := L.of_root_ne H13 hn9
  have hn11 : e + f * x ≠ 0 := fun h => hn10 (by linear_combination h)
  have hn12 : I.root (g + h₀ * x) 2 ≠ 0 := fun h => H15 (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2) * h)
  have hn13 := L.of_root_ne H14 hn12
  have hn14 : g + h₀ * x ≠ 0 := fun h => hn13 (by linear_combination h)
  refine ⟨⟨hp1.1, ⟨⟨H12, H13⟩, H14⟩, H15⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H12⟩, H13⟩, H14⟩, hn4⟩, hn5⟩, ⟨fun _ => hn8, fun _ => hn11⟩, fun _ => hn14⟩, ?_⟩
  have hn15 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn16 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn17 : b * g + -1 * a * h₀ ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hs1 := L.root_sq _ H12
  have hs2 := L.root_sq _ H13
  have hs3 := L.root_sq _ H14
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
  generalize eD5 : b * (-(d * x) + X2 ^ 2) + -1 * a * d = D5 at *
  generalize eD6 : b * (-(f * x) + X3 ^ 2) + -1 * a * f = D6 at *
  generalize eD7 : b * (-(h₀ * x) + X4 ^ 2) + -1 * a * h₀ = D7 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5 eD6 eD7
  ring

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF .real := rule13_nondegenerate_reduction Laws.real

theorem rule13_nondegenerate_fractional_complex : rule13_nondegenerate.HoldsF .complex := rule13_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule14` with a change: the conditions a d ≠ b c, a f ≠ b e, and a h ≠ b g; the tests that 2 m
is an integer and m < -1 are replaced by m ≠ -1. Without it: the result divides by (m + 1)(b c - a
d)(b e - a f)(b g - a h), so it has no value where that is 0, although the integrand has one. -/
def rule14_nondegenerate : CRule := {rule14 with
  id := rule14.id ++ "_nondegenerate"
  conditions := [.ne (.var "b") (.int 0), .ne (.var "C") (.int 0), .ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)]}

theorem rule14_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14_nondegenerate.conditions rule14_nondegenerate.body rule14_nondegenerate.result rule14_nondegenerate.integrals := by
  refine L.reduction (derivative% rule14_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14_nondegenerate, rule14, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "A" = A, env "C" = C, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : a * d - b * c ≠ 0 := fun h => H7 (by linear_combination h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : a * h₀ - b * g ≠ 0 := fun h => H9 (by linear_combination h)
  have hn4 : (m + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) = (-1) * (m + 1) * (a * d - b * c) * (a * f - b * e) * (a * h₀ - b * g) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn1)) (hn2)) (hn3)
  have hn5 : 2 * (m + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) ≠ 0 := by
    rw [show 2 * (m + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) * (b * g + -1 * a * h₀) = (-2) * (m + 1) * (a * d - b * c) * (a * f - b * e) * (a * h₀ - b * g) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn1)) (hn2)) (hn3)
  have hn6 : I.root (c + d * x) 2 ≠ 0 := fun h => H14 (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn7 := L.of_root_ne H11 hn6
  have hn8 : c + d * x ≠ 0 := fun h => hn7 (by linear_combination h)
  have hn9 : I.root (e + f * x) 2 ≠ 0 := fun h => H14 (by linear_combination (I.root (c + d * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn10 := L.of_root_ne H12 hn9
  have hn11 : e + f * x ≠ 0 := fun h => hn10 (by linear_combination h)
  have hn12 : I.root (g + h₀ * x) 2 ≠ 0 := fun h => H14 (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2) * h)
  have hn13 := L.of_root_ne H13 hn12
  have hn14 : g + h₀ * x ≠ 0 := fun h => hn13 (by linear_combination h)
  refine ⟨⟨hp1.1, ⟨⟨H11, H12⟩, H13⟩, H14⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H11⟩, H12⟩, H13⟩, hn4⟩, hn5⟩, ⟨fun _ => hn8, fun _ => hn11⟩, fun _ => hn14⟩, ?_⟩
  have hn15 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn16 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn17 : b * g + -1 * a * h₀ ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hs1 := L.root_sq _ H11
  have hs2 := L.root_sq _ H12
  have hs3 := L.root_sq _ H13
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
  generalize eD5 : b * (-(d * x) + X2 ^ 2) + -1 * a * d = D5 at *
  generalize eD6 : b * (-(f * x) + X3 ^ 2) + -1 * a * f = D6 at *
  generalize eD7 : b * (-(h₀ * x) + X4 ^ 2) + -1 * a * h₀ = D7 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5 eD6 eD7
  ring

theorem rule14_nondegenerate_fractional_real : rule14_nondegenerate.HoldsF .real := rule14_nondegenerate_reduction Laws.real

theorem rule14_nondegenerate_fractional_complex : rule14_nondegenerate.HoldsF .complex := rule14_nondegenerate_reduction Laws.complex

end

end OSR.Rubi.S1_1_1_7
