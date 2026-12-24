module

public import OSR.FractionalPower.ComplexArccosh
public import OSR.Rubi.C1.S1_1_2_8.Stated
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.2.8 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_1_2_8

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule48` with a change: the condition a ≠ 0. Without it: the result divides by aⁿ, and with b c²
+ a d² = 0 a value a = 0 is possible, so it has no value where that is 0, although the integrand has
one. -/
def rule48_nondegenerate : CRule := {rule48 with
  id := rule48.id ++ "_nondegenerate"
  conditions := rule48.conditions ++ [.ne (.var "a") (.int 0)]}

theorem rule48_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule48_nondegenerate.conditions rule48_nondegenerate.body rule48_nondegenerate.result rule48_nondegenerate.integrals := by
  refine L.reduction (derivative% rule48_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule48_nondegenerate, rule48, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, ⟨k3, hi1⟩, Hg2, H1⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have H2 : c ≠ 0 := by
    intro h
    have hd : d = 0 := by
      rw [h] at hq1
      simpa [H1] using hq1
    exact L.pow.ne_zero _ _ H4 (by rw [h, hd]; ring)
  obtain rfl : p = -(k2 : 𝕜) + (k3 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hn1 : c ^ 2 ≠ 0 := by
    rw [show c ^ 2 = c ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : b = -(a * d ^ 2) / c ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H3)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := c + d * x) (e := (k2 : 𝕜)) (r := (c + d * x) ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k2 + k3) H5 (by push_cast; ring)
  have hz1 : (-1 : 𝕜) ^ (-k2 + k3 - 1) = (-1 : 𝕜) ^ k3 * ((-1 : 𝕜) ^ k2)⁻¹ * (-1 : 𝕜)⁻¹ := zpow_shift₂ (m := k3) (n := k2) (by norm_num) 1 (-1) (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : a ^ (-k2 + k3 - 1) = a ^ k3 * (a ^ k2)⁻¹ * a⁻¹ := zpow_shift₂ (m := k3) (n := k2) H1 1 (-1) (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hn2 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show a + -(a * d ^ 2) / c ^ 2 * x ^ 2 = (-c + d * x) * (-(a * (c + d * x)) / c ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hz3 : (-c + d * x) ^ (-k2 + k3 - 1) = (-c + d * x) ^ k3 * ((-c + d * x) ^ k2)⁻¹ * (-c + d * x)⁻¹ := zpow_shift₂ (m := k3) (n := k2) hn2 1 (-1) (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : (c + d * x) ^ (-k2 + k3 - 1) = (c + d * x) ^ k3 * ((c + d * x) ^ k2)⁻¹ * (c + d * x)⁻¹ := zpow_shift₂ (m := k3) (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1) (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : c ^ (2 * k2 - 2 * k3 + 2) = ((c ^ k3) ^ 2)⁻¹ * (c ^ k2) ^ 2 * c ^ 2 := zpow_shift₂ (m := k3) (n := k2) H2 (-2) 2 2 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (a + -(a * d ^ 2) / c ^ 2 * x ^ 2) ^ (-k2 + k3 - 1) = (-1 : 𝕜) ^ k3 * ((-1 : 𝕜) ^ k2)⁻¹ * (-1 : 𝕜)⁻¹ * (a ^ k3 * (a ^ k2)⁻¹ * a⁻¹) * ((-c + d * x) ^ k3 * ((-c + d * x) ^ k2)⁻¹ * (-c + d * x)⁻¹) * ((c + d * x) ^ k3 * ((c + d * x) ^ k2)⁻¹ * (c + d * x)⁻¹) * (((c ^ k3) ^ 2)⁻¹ * (c ^ k2) ^ 2 * c ^ 2) := by
    rw [show a + -(a * d ^ 2) / c ^ 2 * x ^ 2 = (-1 : 𝕜) * a * (-c + d * x) * (c + d * x) * c ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, mul_zpow, mul_zpow, mul_zpow, ← zpow_mul c, show (-2 : ℤ) * (-k2 + k3 - 1) = 2 * k2 - 2 * k3 + 2 by ring, hz1, hz2, hz3, hz4, hz5]
  have hp3 := L.half_pow (v := a + -(a * d ^ 2) / c ^ 2 * x ^ 2) (e := -(k2 : 𝕜) + (k3 : 𝕜) - 1 / 2) (r := I.root (a + -(a * d ^ 2) / c ^ 2 * x ^ 2) 2 * ((-1 : 𝕜) ^ k3 * ((-1 : 𝕜) ^ k2)⁻¹ * (-1 : 𝕜)⁻¹ * (a ^ k3 * (a ^ k2)⁻¹ * a⁻¹) * ((-c + d * x) ^ k3 * ((-c + d * x) ^ k2)⁻¹ * (-c + d * x)⁻¹) * ((c + d * x) ^ k3 * ((c + d * x) ^ k2)⁻¹ * (c + d * x)⁻¹) * (((c ^ k3) ^ 2)⁻¹ * (c ^ k2) ^ 2 * c ^ 2))) (-k2 + k3 - 1) H5
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz6 : c ^ (2 * k2) = (c ^ k2) ^ 2 := zpow_shift (n := k2) H2 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := c) (e := 2 * (k2 : 𝕜)) (r := (c ^ k2) ^ 2) (2 * k2) (H2)
      (by push_cast; ring) (hz6)
  have hp5 := L.int_pow (v := a) (e := (k2 : 𝕜)) (r := a ^ k2) k2 (H1)
      (by push_cast; ring) (rfl)
  have hz7 : (-1 : 𝕜) ^ (k3 - 1) = (-1 : 𝕜) ^ k3 * (-1 : 𝕜)⁻¹ := zpow_shift (n := k3) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz8 : a ^ (k3 - 1) = a ^ k3 * a⁻¹ := zpow_shift (n := k3) H1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz9 : (-c + d * x) ^ (k3 - 1) = (-c + d * x) ^ k3 * (-c + d * x)⁻¹ := zpow_shift (n := k3) hn2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz10 : (c + d * x) ^ (k3 - 1) = (c + d * x) ^ k3 * (c + d * x)⁻¹ := zpow_shift (n := k3) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz11 : c ^ (2 - 2 * k3) = ((c ^ k3) ^ 2)⁻¹ * c ^ 2 := zpow_shift (n := k3) H2 (-2) 2 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (a + -(a * d ^ 2) / c ^ 2 * x ^ 2) ^ (k3 - 1) = (-1 : 𝕜) ^ k3 * (-1 : 𝕜)⁻¹ * (a ^ k3 * a⁻¹) * ((-c + d * x) ^ k3 * (-c + d * x)⁻¹) * ((c + d * x) ^ k3 * (c + d * x)⁻¹) * (((c ^ k3) ^ 2)⁻¹ * c ^ 2) := by
    rw [show a + -(a * d ^ 2) / c ^ 2 * x ^ 2 = (-1 : 𝕜) * a * (-c + d * x) * (c + d * x) * c ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, mul_zpow, mul_zpow, mul_zpow, ← zpow_mul c, show (-2 : ℤ) * (k3 - 1) = 2 - 2 * k3 by ring, hz7, hz8, hz9, hz10, hz11]
  have hp6 := L.half_pow (v := a + -(a * d ^ 2) / c ^ 2 * x ^ 2) (e := (k2 : 𝕜) + (-(k2 : 𝕜) + (k3 : 𝕜) - 1 / 2)) (r := I.root (a + -(a * d ^ 2) / c ^ 2 * x ^ 2) 2 * ((-1 : 𝕜) ^ k3 * (-1 : 𝕜)⁻¹ * (a ^ k3 * a⁻¹) * ((-c + d * x) ^ k3 * (-c + d * x)⁻¹) * ((c + d * x) ^ k3 * (c + d * x)⁻¹) * (((c ^ k3) ^ 2)⁻¹ * c ^ 2))) (k3 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hn3 : c + -1 * d * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hp7 := L.int_pow (v := c + -1 * d * x) (e := (k2 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * (-c + d * x) ^ k2) k2 (hn3)
      (by push_cast; ring) (by
      rw [show c + -1 * d * x = (-1 : 𝕜) * (-c + d * x) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, and_true]
  refine ⟨⟨⟨hp1.1, hp6.1⟩, hp7.1, mul_ne_zero ((zpow_ne_zero k2 (by norm_num))) ((zpow_ne_zero k2 hn2))⟩, ⟨hp4.1, hp5.1, (zpow_ne_zero k2 H1)⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx2 : (-c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 hn2)
  have hx3 : a ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx4 : (c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx5 : c ^ k3 ≠ 0 := (zpow_ne_zero k3 H2)
  have hn4 : -c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx6 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize x ^ k1 = X1 at *
  generalize (c + d * x) ^ k2 = X2 at *
  generalize I.root (a + -(a * d ^ 2) / c ^ 2 * x ^ 2) 2 = X3 at *
  generalize (-1 : 𝕜) ^ k3 = X4 at *
  generalize (-1 : 𝕜) ^ k2 = X5 at *
  generalize a ^ k3 = X6 at *
  generalize a ^ k2 = X7 at *
  generalize (-c + d * x) ^ k3 = X8 at *
  generalize (-c + d * x) ^ k2 = X9 at *
  generalize (c + d * x) ^ k3 = X10 at *
  generalize c ^ k3 = X11 at *
  generalize c ^ k2 = X12 at *
  generalize eD1 : -c + d * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp

theorem rule48_nondegenerate_fractional_real : rule48_nondegenerate.HoldsF .real := rule48_nondegenerate_reduction Laws.real

theorem rule48_nondegenerate_fractional_complex : rule48_nondegenerate.HoldsF .complex := rule48_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule109` with a change: the point x = c/d is left out (`excluded`: c - d x). Without it: the
integrand has a finite value at the zero of c - d x, but the result or a new integrand divides by 0
there. -/
def rule109_nondegenerate : CRule := {rule109 with
  id := rule109.id ++ "_nondegenerate"
  conditions := [.ne (.var "m") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "p") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))]}

/-- The heads `rule109_nondegenerate` uses, with their registered meanings. -/
def rule109_nondegenerate.heads : List OSR.HeadSem := []

theorem rule109_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule109_nondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int (-1)))) rule109_nondegenerate.body)
      rule109_nondegenerate.result rule109_nondegenerate.integrals := by
  refine L.reduction (derivative% rule109_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule109_nondegenerate, rule109, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : -c + d * x ≠ 0 := fun h => H7 (by linear_combination -1 * h)
  have hn2 : c ^ 2 + -1 * d ^ 2 * x ^ 2 ≠ 0 := by
    rw [show c ^ 2 + -1 * d ^ 2 * x ^ 2 = (-1) * (-c + d * x) * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H10)
  refine ⟨⟨⟨⟨H8, H9⟩, hn2⟩, ⟨hp1.1, H9⟩, hn2⟩, ?_⟩
  generalize P.pow x m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : c ^ 2 + -1 * d ^ 2 * x ^ 2 = D1 at *
  generalize eD2 : c + -1 * d * x = D2 at *
  generalize eD3 : c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule109_nondegenerate_isolated [CharZero 𝕜] (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule109_nondegenerate.conditions rule109_nondegenerate.body [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  have h0 : env "d" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hc (.ne (.var "d") (.int 0)) (by simp [rule109_nondegenerate, rule109])
  refine (eventually_ne_zero_linear (env "c") (b := -1 * env "d")
    (mul_ne_zero (by norm_num) h0) t).mono fun v hv => ?_
  exact ⟨(L.read _ _).2.2 (by simp [Dom]), by
    rw [(L.read _ _).1]
    simpa [val] using hv⟩

theorem rule109_nondegenerate_v2fractional_real : CRule.HoldsFX rule109_nondegenerate.heads rule109_nondegenerate .real :=
  ⟨by simp [Supported, rule109_nondegenerate.heads], fun E _ => ⟨rule109_nondegenerate_isolated (Laws.realWith E),
    ((rule109_nondegenerate_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule109_nondegenerate_v2fractional_complex : CRule.HoldsFX rule109_nondegenerate.heads rule109_nondegenerate .complex :=
  ⟨by simp [Supported, rule109_nondegenerate.heads], fun E _ => ⟨rule109_nondegenerate_isolated (Laws.complexWith E),
    ((rule109_nondegenerate_reduction (Laws.complexWith E)).away_one _)⟩⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule110` with a change: the point x = c/d is left out (`excluded`: c - d x). Without it: the
integrand has a finite value at the zero of c - d x, but the result or a new integrand divides by 0
there. -/
def rule110_nondegenerate : CRule := {rule110 with
  id := rule110.id ++ "_nondegenerate"
  conditions := [.int (.var "n"), .ne (.var "m") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "p") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))]}

/-- The heads `rule110_nondegenerate` uses, with their registered meanings. -/
def rule110_nondegenerate.heads : List OSR.HeadSem := []

theorem rule110_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule110_nondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int (-1)))) rule110_nondegenerate.body)
      rule110_nondegenerate.result rule110_nondegenerate.integrals := by
  refine L.reduction (derivative% rule110_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule110_nondegenerate, rule110, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn2 : -c + d * x ≠ 0 := fun h => H7 (by linear_combination -1 * h)
  have hn3 : c ^ 2 + -1 * d ^ 2 * x ^ 2 ≠ 0 := by
    rw [show c ^ 2 + -1 * d ^ 2 * x ^ 2 = (-1) * (-c + d * x) * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.pow.ne_zero _ _ H9))
  have hk : c * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ + -1 * d * x * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ = 1 / (c + d * x) := by
    rw [eq_div_iff hx1]
    linear_combination mul_inv_cancel₀ hn3
  have hn1 : c * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ + -1 * d * x * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ ≠ 0 := by
    rw [hk]
    exact div_ne_zero (one_ne_zero) ((L.pow.ne_zero _ _ H9))
  have hp2 := L.int_pow (v := c * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ + -1 * d * x * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹) (e := -1 * (k1 : 𝕜)) (r := (c + d * x) ^ k1) (-k1) (hn1)
      (by push_cast; ring) (by
      rw [hk, one_div, ← zpow_neg_one, ← zpow_mul (c + d * x), show (-1 : ℤ) * (-k1) = k1 by ring])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H8, H10⟩, ⟨hn3, hn3⟩, hp2.1⟩, ?_⟩
  ring

theorem rule110_nondegenerate_isolated [CharZero 𝕜] (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule110_nondegenerate.conditions rule110_nondegenerate.body [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  have h0 : env "d" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hc (.ne (.var "d") (.int 0)) (by simp [rule110_nondegenerate, rule110])
  refine (eventually_ne_zero_linear (env "c") (b := -1 * env "d")
    (mul_ne_zero (by norm_num) h0) t).mono fun v hv => ?_
  exact ⟨(L.read _ _).2.2 (by simp [Dom]), by
    rw [(L.read _ _).1]
    simpa [val] using hv⟩

theorem rule110_nondegenerate_v2fractional_real : CRule.HoldsFX rule110_nondegenerate.heads rule110_nondegenerate .real :=
  ⟨by simp [Supported, rule110_nondegenerate.heads], fun E _ => ⟨rule110_nondegenerate_isolated (Laws.realWith E),
    ((rule110_nondegenerate_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule110_nondegenerate_v2fractional_complex : CRule.HoldsFX rule110_nondegenerate.heads rule110_nondegenerate .complex :=
  ⟨by simp [Supported, rule110_nondegenerate.heads], fun E _ => ⟨rule110_nondegenerate_isolated (Laws.complexWith E),
    ((rule110_nondegenerate_reduction (Laws.complexWith E)).away_one _)⟩⟩

end

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule121` with a change: the absolute value |1 + b x²/a| under the root, in the coefficient and
in the integral that remains. The variant holds for every a ≠ 0. Without it: over ℝ the printed
result contains √(1 + b x²/a), which has no value for a < 0 where the integrand has one. The printed
form is right over ℝ exactly for a > 0, and RUBI uses the rule when a is not known to be positive.
-/
def rule121_corrected : CRule := {rule121 with
  id := rule121.id ++ "_corrected"
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2))) (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0)]}

theorem rule121_corrected_fractional_real : rule121_corrected.HoldsF .real := by
  refine Laws.real.reduction_const (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rule121_corrected, rule121,
      Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
      List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    simp only [real_root_two, real_rootDefined_two, real_abs, real_abs_defined, real_lt,
      true_and, and_true] at hc hF ⊢
    have hv : 0 < a + b * x ^ 2 := arg_pos_of_sqrt_ne (by exact right_ne_zero_of_mul hF.2)
    have hr := sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hv (by field_simp)
    have h4 := hr.2
    have h5 := (Real.sqrt_pos.2 hv).ne'
    have h6 := abs_nonneg (1 + b * x ^ 2 * a⁻¹)
    refine ⟨by (try simp only [ne_eq, mul_eq_zero, not_or] at hF ⊢); tauto, by tauto, ?_⟩
    field_simp

  · simp only [rule121_corrected, rule121,
      Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
      List.map_nil] at hc hF hG ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    simp only [real_root_two, real_rootDefined_two, real_abs, real_abs_defined, real_lt,
      true_and, and_true] at hc hF hG ⊢
    have hx : 0 < a + b * x ^ 2 := arg_pos_of_sqrt_ne (by exact right_ne_zero_of_mul hF.2)
    have hy : 0 < a + b * y ^ 2 := arg_pos_of_sqrt_ne (by exact right_ne_zero_of_mul hG.2)
    rw [(sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hx (by field_simp)).1,
      (sqrt_abs_ratio (a := a) (r := 1 + b * y ^ 2 * a⁻¹) hy (by field_simp)).1]

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule107` with a change: the conditions a > 0 and b < 0. Without it: over ℝ the result contains
√a and √(-b/a), which have values only for a > 0 and b ≤ 0. -/
def rule107_nondegenerate : CRule := {rule107 with
  id := rule107.id ++ "_nondegenerate"
  conditions := [.gt (.var "a") (.int 0), .gt (.int 0) (.var "b")]}

theorem rule107_nondegenerate_fractional_real : rule107_nondegenerate.HoldsF .real := by
  refine Laws.real.reduction_const (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rule107_nondegenerate, rule107,
      List.cons_append, List.nil_append,     Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    simp only [real_root_two, real_rootDefined_two, real_lt, true_and, and_true] at hc hF ⊢
    obtain ⟨ha, hb⟩ := hc
    have hr : 0 ≤ -1 * b * a⁻¹ := by
      have : -1 * b * a⁻¹ = -b * a⁻¹ := by ring
      rw [this]
      exact mul_nonneg (by linarith) (inv_pos.2 ha).le
    have hF0 := hF.2
    have hw := right_ne_zero_of_mul hF0
    have hl := left_ne_zero_of_mul hF0
    obtain ⟨q1, q2, q3⟩ := sqrt_factor ha (Real.mul_self_sqrt hr) (arg_pos_of_sqrt_ne hw)
    have p1 := (Real.sqrt_pos.2 q1).ne'
    have p2 := (Real.sqrt_pos.2 q2).ne'
    have p3 := (Real.sqrt_pos.2 ha).ne'
    have hl1 := left_ne_zero_of_mul hl
    have hl2 := right_ne_zero_of_mul hl
    refine ⟨⟨⟨⟨hF.1.1, ⟨ha.ne', hr⟩, q1.le⟩, ⟨ha.ne', hr⟩, q2.le⟩, mul_ne_zero (mul_ne_zero hl p1) p2⟩,
      ⟨ha.le, p3⟩, ?_⟩
    rw [← q3]
    field_simp
  · simp only [rule107_nondegenerate, rule107,
      List.cons_append, List.nil_append,     Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF hG ⊢

end OSR.Rubi.S1_1_2_8
