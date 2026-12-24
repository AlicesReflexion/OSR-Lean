module

public import OSR.Rubi.C1.S1_2_2_3.Stated7
public import OSR.Toolkit.DefinedCondition
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_2_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27_complexCoefficients.conditions rule27_complexCoefficients.body rule27_complexCoefficients.result rule27_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨H1, -, H2, H3, H4, H5, Hr, -⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hn1 : c * (a + c * x ^ 4) ≠ 0 := by
    rw [show c * (a + c * x ^ 4) = c * (a + c * x ^ 4) by ring]
    exact mul_ne_zero (H5) (H7)
  have hn2 : c * x ^ 2 - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : I.root (-1 * a * c) 2 + -1 * c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : c * x ^ 2 + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn5 : I.root (-1 * a * c) 2 + c * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5))))
  refine ⟨⟨⟨H6, Hr, hn3⟩, H6, Hr, hn5⟩,
      ⟨⟨Hr, hn6⟩, Hr, hn6⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)))
  have hs1 := L.root_sq _ Hr
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (-1 * a * c) 2 = X2 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X2 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 + -1 * c * x ^ 2 = D1 at *
  generalize eD2 : X2 + c * x ^ 2 = D2 at *
  generalize eD3 : X2 ^ 2 / -c + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule27_complexCoefficients_fractional_real : rule27_complexCoefficients.HoldsF .real := rule27_complexCoefficients_linear Laws.real

theorem rule27_complexCoefficients_fractional_complex : rule27_complexCoefficients.HoldsF .complex := rule27_complexCoefficients_linear Laws.complex

theorem rule15_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15_complexCoefficients.conditions rule15_complexCoefficients.body rule15_complexCoefficients.result rule15_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule15_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, H2, H3, H4, H5, H6, Hr, Hz⟩ := hc
  have hq_1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ^ 2 = (-1) * 4 * a * c + b ^ 2 := by
    rw [L.root_sq _ (Hr)]; ring
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hF)
  have hn2 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2)
        * (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2) * (b + 2 * c
        * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  have hn6 : 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 = 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) (Hz)
  refine ⟨⟨⟨Hr, hn3⟩, Hr, hn5⟩,
      ⟨⟨Hr, hn6⟩, Hr, hn6⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := Hz
  have hs1 := L.root_sq _ (Hr)
  have hn7 : ((-1) * 4 * c) ≠ 0 := by
    rw [show ((-1) * 4 * c) = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H6)
  have hd1 : ((-1) * 4 * c) ≠ 0 := hn7
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  obtain rfl : a = (-b ^ 2 + X1 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H4).1
  generalize eD1 : b * 2⁻¹ + -1 * X1 * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X1 * 2⁻¹ + c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X1 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule15_complexCoefficients_fractional_real : rule15_complexCoefficients.HoldsF .real := rule15_complexCoefficients_linear Laws.real

theorem rule15_complexCoefficients_fractional_complex : rule15_complexCoefficients.HoldsF .complex := rule15_complexCoefficients_linear Laws.complex

theorem rule81_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule81_complexCoefficients.conditions rule81_complexCoefficients.body rule81_complexCoefficients.result rule81_complexCoefficients.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule81_complexCoefficients, Conds, CondVal, Values, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, -⟩ := hc
  have Hr : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by tauto
  obtain ⟨H7, H8⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H8 (by linear_combination (d + e * x ^ 2) * h)
  have hn3 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn4 : 4 * c * (a * e ^ 2 - b * d * e + c * d ^ 2) ≠ 0 := by
    rw [show 4 * c * (a * e ^ 2 - b * d * e + c * d ^ 2) = 4 * c * (a * e ^ 2 - b * d * e + c
        * d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn3)
  have hn5 : b * e - 2 * c * d - e * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn4 (by
    linear_combination (b * e - 2 * c * d + e * I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + e ^ 2
        * L.root_sq _ (Hr))
  have hn6 : 2 * c * d + -1 * e * (b + -1 * I.root (b ^ 2 + -1 * 4 * a
      * c) 2) ≠ 0 := fun h => hn5 (by linear_combination -h)
  refine ⟨⟨⟨H7, hn1⟩, Hr, H7, H8⟩, ⟨⟨Hr, hn6⟩,
      Hr, hn6⟩, ?_⟩
  have hn7 : d + e * x ^ 2 ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  generalize eD1 : 2 * c * d + -1 * e * (b + -1 * X2) = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule81_complexCoefficients_v2fractional_real : CRule.HoldsFX rule81_complexCoefficients.heads rule81_complexCoefficients .real :=
  ⟨by simp [Supported, rule81_complexCoefficients.heads],
    fun E _ => rule81_complexCoefficients_linear (Laws.realWith E)⟩

theorem rule81_complexCoefficients_v2fractional_complex : CRule.HoldsFX rule81_complexCoefficients.heads rule81_complexCoefficients .complex :=
  ⟨by simp [Supported, rule81_complexCoefficients.heads],
    fun E _ => rule81_complexCoefficients_linear (Laws.complexWith E)⟩

theorem listRule94_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule94_complexCoefficients.conditions listRule94_complexCoefficients.body listRule94_complexCoefficients.result listRule94_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule94_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H8, hn1⟩, H6, H8, H9⟩, ⟨⟨H6, H7⟩,
      H6, H7⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  generalize eD1 : 2 * c * d + -1 * e * (b + -1 * X1) = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule94_complexCoefficients_fractional_real : listRule94_complexCoefficients.HoldsF .real := listRule94_complexCoefficients_linear Laws.real

theorem listRule94_complexCoefficients_fractional_complex : listRule94_complexCoefficients.HoldsF .complex := listRule94_complexCoefficients_linear Laws.complex

theorem rule26_complexCoefficients_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26_complexCoefficients.conditions rule26_complexCoefficients.body rule26_complexCoefficients.result
      rule26_complexCoefficients.integrals := by
  refine L.reduction (derivative% rule26_complexCoefficients) rfl (by decide) fun env hc x hF => ?_
  simp only [rule26_complexCoefficients, rule26,
    Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  obtain ⟨H2, hr, hr0⟩ := hc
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

theorem rule26_complexCoefficients_fractional_real : rule26_complexCoefficients.HoldsF .real :=
  rule26_complexCoefficients_reduction Laws.real

theorem rule26_complexCoefficients_fractional_complex : rule26_complexCoefficients.HoldsF .complex :=
  rule26_complexCoefficients_reduction Laws.complex

theorem rule64_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule64_complexCoefficients.conditions rule64_complexCoefficients.body rule64_complexCoefficients.result rule64_complexCoefficients.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule64_complexCoefficients, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, Hr, Hz⟩ := hc
  have Hd : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  have hF := hN.self_of_nhds
  obtain ⟨H8, H9⟩ := hF
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => Hd (by linear_combination -1 * h)
  have hn2 : (b) ^ 2 - 4 * (a) * (c) ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hr1 : a + b * x ^ 2 + c
      * x ^ 4 ≠ 0 := L.radicand_quartic (a := a) (b := b) (c := c) (f := fun y => a + b
      * y ^ 2 + c * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H3 hn2
  have hn4 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne H8 hr1)) (H9)
  refine ⟨⟨⟨Hr, H8, (L.root_ne H8 hr1)⟩, ⟨Hr,
      Hr⟩, H8, hn4⟩, ⟨mul_ne_zero (by norm_num) (H7),
      mul_ne_zero (by norm_num) (H7)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := (L.root_ne Hr (Hd))
  have hx2 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne H8 hr1)
  have hs1 := L.root_sq _ H8
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule64_complexCoefficients_fractional_real : rule64_complexCoefficients.HoldsF .real := rule64_complexCoefficients_linear NearLaws.real

theorem rule64_complexCoefficients_fractional_complex : rule64_complexCoefficients.HoldsF .complex := rule64_complexCoefficients_linear NearLaws.complex

end OSR.Rubi.S1_2_2_3
