module

public import OSR.FractionalPower.ComplexArccosh
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.2.2.3 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_2_2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `listRule95` with a change: the condition c d + e √(-a c) ≠ 0; the test c ≥ 0 is not needed.
Without it: the result divides by c d + e √(-a c), so it has no value where that is 0, although the
integrand has one. -/
def listRule95_nondegenerate : CRule := {listRule95 with
  id := listRule95.id ++ "_nondegenerate"
  conditions := [.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0), 
    .ne (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)))) (.int 0)]}

theorem listRule95_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule95_nondegenerate.conditions listRule95_nondegenerate.body listRule95_nondegenerate.result
      listRule95_nondegenerate.integrals := by
  refine L.reduction (derivative% listRule95_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule95_nondegenerate, listRule95,
    Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have h1 := mul_ne_zero_iff.1 H4
  have hr := (L.root_of_pos _ H1).1
  refine ⟨by tauto, by tauto, ?_⟩
  obtain ⟨h2, h3⟩ := h1
  have h5 := H2.2
  generalize I.root (a + c * x ^ 4) 2 = R at *
  generalize I.root (-1 * a * c) 2 = Q at *
  field_simp
  ring

theorem listRule95_nondegenerate_fractional_real : listRule95_nondegenerate.HoldsF .real :=
  listRule95_nondegenerate_reduction Laws.real

theorem listRule95_nondegenerate_fractional_complex : listRule95_nondegenerate.HoldsF .complex :=
  listRule95_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule26` with a change: the condition b² - 4 a c > 0; the tests on q and on c d² - b d e + a e²
are not needed. Without it: over ℝ the result contains √(b² - 4 a c), which has no value for b² < 4
a c. -/
def rule26_nondegenerate : CRule := {rule26 with
  id := rule26.id ++ "_nondegenerate"
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), 
    .ne (.var "c") (.int 0)]}

theorem rule26_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26_nondegenerate.conditions rule26_nondegenerate.body rule26_nondegenerate.result
      rule26_nondegenerate.integrals := by
  refine L.reduction (derivative% rule26_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule26_nondegenerate, rule26,
    Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  obtain ⟨H1, H2⟩ := hc
  have hr := (L.root_of_pos _ H1).1
  have hr0 := L.root_ne hr (L.root_of_pos _ H1).2
  have hs := L.root_sq _ hr
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = Q at *
  obtain ⟨H3, H5⟩ := hF
  have hprod : (b + -1 * Q + 2 * c * x ^ 2) * (b + Q + 2 * c * x ^ 2) =
      4 * c * (a + b * x ^ 2 + c * x ^ 4) := by linear_combination -hs
  have h4 : (4 : 𝕜) ≠ 0 := by norm_num
  have h12 := mul_ne_zero (mul_ne_zero h4 H2) H5
  rw [← hprod] at h12
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (d + e * x ^ 2) q = W
  have k1 : (a + b * x ^ 2 + c * x ^ 4)⁻¹ =
      4 * c * ((b + -1 * Q + 2 * c * x ^ 2)⁻¹ * (b + Q + 2 * c * x ^ 2)⁻¹) := by
    have h4 : 4 * c ≠ 0 := mul_ne_zero h4 H2
    rw [← mul_inv, hprod, mul_inv, mul_inv_cancel_left₀ h4]
  have k2 : ∀ u w : 𝕜, u ≠ 0 → w ≠ 0 → u⁻¹ - w⁻¹ = (w - u) * (u⁻¹ * w⁻¹) := fun u w hu hw => by
    field_simp
  have k3 := k2 _ _ h1 h2
  have k4 := mul_inv_cancel₀ hr0
  rw [k1]
  generalize (b + -1 * Q + 2 * c * x ^ 2)⁻¹ = X at *
  generalize (b + Q + 2 * c * x ^ 2)⁻¹ = Y at *
  linear_combination 2 * c * W * Q⁻¹ * k3 + 4 * c * W * (X * Y) * k4

theorem rule26_nondegenerate_fractional_real : rule26_nondegenerate.HoldsF .real :=
  rule26_nondegenerate_reduction Laws.real

theorem rule26_nondegenerate_fractional_complex : rule26_nondegenerate.HoldsF .complex :=
  rule26_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule112` with a change: the points with d = e x² are left out (`excluded`: d - e x²). Without
it: the integrand has a finite value at the zeros of d - e x², but the result or a new integrand
divides by 0 there. -/
def rule112_nondegenerate : CRule := {rule112 with
  id := rule112.id ++ "_nondegenerate"
  conditions := [.int (.var "q"), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "a") (.int 0), .ne (.var "c") (.int 0)]
  excluded := [(.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))))]}

/-- The heads `rule112_nondegenerate` uses, with their registered meanings. -/
def rule112_nondegenerate.heads : List OSR.HeadSem := []

theorem rule112_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule112_nondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2)))) (.int (-1)))) rule112_nondegenerate.body)
      rule112_nondegenerate.result rule112_nondegenerate.integrals := by
  refine L.reduction (derivative% rule112_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule112_nondegenerate, rule112, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hx1 : d + e * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn2 : -d + e * x ^ 2 ≠ 0 := fun h => H5 (by linear_combination -1 * h)
  have hn3 : d ^ 2 + -1 * e ^ 2 * x ^ 4 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 4 = (-1) * (-d + e * x ^ 2) * (d + e * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.pow.ne_zero _ _ H6))
  have hk : d * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹ + -1 * e * x ^ 2 * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹ = 1 / (d + e * x ^ 2) := by
    rw [eq_div_iff hx1]
    linear_combination mul_inv_cancel₀ hn3
  have hn1 : d * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹ + -1 * e * x ^ 2 * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹ ≠ 0 := by
    rw [hk]
    exact div_ne_zero (one_ne_zero) ((L.pow.ne_zero _ _ H6))
  have hp2 := L.int_pow (v := d * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹ + -1 * e * x ^ 2 * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹) (e := -1 * (k1 : 𝕜)) (r := (d + e * x ^ 2) ^ k1) (-k1) (hn1)
      (by push_cast; ring) (by
      rw [hk, one_div, ← zpow_neg_one, ← zpow_mul (d + e * x ^ 2), show (-1 : ℤ) * (-k1) = k1 by ring])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H7, ⟨hn3, hn3⟩, hp2.1⟩, ?_⟩
  ring

theorem rule112_nondegenerate_isolated [CharZero 𝕜] (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule112_nondegenerate.conditions rule112_nondegenerate.body [(.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))))] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  have hd : env "d" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hc (.ne (.var "d") (.int 0)) (by simp [rule112_nondegenerate, rule112])
  have he : env "e" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hc (.ne (.var "e") (.int 0)) (by simp [rule112_nondegenerate, rule112])
  have h1 : HasDerivAt (fun v => env "d" + -1 * env "e" * v ^ 2) (-1 * env "e" * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-1 * env "e")).const_add (env "d")).congr_deriv ?_
    push_cast
    ring
  refine (eventually_ne_zero_of_hasDerivAt h1 fun h => ?_).mono fun v hv => ?_
  · have ht : t ≠ 0 := by
      rintro rfl
      exact hd (by linear_combination h)
    exact mul_ne_zero (mul_ne_zero (by norm_num) he) (mul_ne_zero two_ne_zero ht)
  exact ⟨(L.read _ _).2.2 (by simp [Dom]), by
    rw [(L.read _ _).1]
    simpa [val] using hv⟩

theorem rule112_nondegenerate_v2fractional_real : CRule.HoldsFX rule112_nondegenerate.heads rule112_nondegenerate .real :=
  ⟨by simp [Supported, rule112_nondegenerate.heads], fun E _ => ⟨rule112_nondegenerate_isolated (Laws.realWith E),
    ((rule112_nondegenerate_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule112_nondegenerate_v2fractional_complex : CRule.HoldsFX rule112_nondegenerate.heads rule112_nondegenerate .complex :=
  ⟨by simp [Supported, rule112_nondegenerate.heads], fun E _ => ⟨rule112_nondegenerate_isolated (Laws.complexWith E),
    ((rule112_nondegenerate_reduction (Laws.complexWith E)).away_one _)⟩⟩

end

end OSR.Rubi.S1_2_2_3
