module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi.S1_2_2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule29_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.reduction (derivative% rule29) rfl (by decide) fun env hc x hF => ?_
  simp only [rule29, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hc
  have hp1 := L.shift (v := a + c * x ^ 4) (e := p + -1) (r := P.pow (a + c * x ^ 4) p * (a + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 4) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 4) p * (a + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨hp2.1, ⟨⟨hF, mul_ne_zero (H1) (H2)⟩, mul_ne_zero (H1) (H2)⟩, ?_⟩
  have hx1 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ hF)
  generalize P.pow (a + c * x ^ 4) p = X1 at *
  generalize eD1 : a + c * x ^ 4 = D1 at *
  generalize eD2 : 4 * p + 1 = D2 at *
  generalize eD3 : 4 * p + 3 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule29_fractional_real : rule29.HoldsF .real := rule29_reduction Laws.real

theorem rule29_fractional_complex : rule29.HoldsF .complex := rule29_reduction Laws.complex

theorem rule39_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals := by
  refine L.reduction (derivative% rule39) rfl (by decide) fun env hc x hF => ?_
  simp only [rule39, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  simp only [show (b ^ 2 + -1 * 4 * a * c : 𝕜) = b ^ 2 + -4 * a * c from by ring]
  have hn1 := L.of_root_ne H4 H5
  refine ⟨⟨⟨H4, H5⟩, H1, H4, H5⟩, ⟨⟨⟨H1, mul_ne_zero (by norm_num) (H3)⟩, mul_ne_zero (by norm_num) (H3)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.root (b ^ 2 + -4 * a * c) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rule39_fractional_real : rule39.HoldsF .real := rule39_reduction Laws.real

theorem rule39_fractional_complex : rule39.HoldsF .complex := rule39_reduction Laws.complex

theorem rule40_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals := by
  refine L.reduction (derivative% rule40) rfl (by decide) fun env hc x hF => ?_
  simp only [rule40, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hn1 := L.of_root_ne H3 H4
  have hn2 := L.of_root_ne H1 H2
  have hn3 : c ≠ 0 := fun h => hn2 (by linear_combination -a * h)
  refine ⟨⟨⟨H3, H4⟩, H1, H3, H4⟩, ⟨⟨⟨H1, hn3⟩, hn3⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.root (-1 * a * c) 2 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rule40_fractional_real : rule40.HoldsF .real := rule40_reduction Laws.real

theorem rule40_fractional_complex : rule40.HoldsF .complex := rule40_reduction Laws.complex

theorem rule41_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body rule41.result rule41.integrals := by
  refine L.reduction (derivative% rule41) rfl (by decide) fun env hc x hF => ?_
  simp only [rule41, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2⟩ := hF
  have hn1 := L.of_root_ne H1 H2
  refine ⟨⟨⟨H1, H2⟩, H1, H2⟩, ?_⟩
  ring

theorem rule41_fractional_real : rule41.HoldsF .real := rule41_reduction Laws.real

theorem rule41_fractional_complex : rule41.HoldsF .complex := rule41_reduction Laws.complex

theorem rule42_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule42.conditions rule42.body rule42.result rule42.integrals := by
  refine L.reduction (derivative% rule42) rfl (by decide) fun env hc x hF => ?_
  simp only [rule42, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hF
  have hn1 := L.of_root_ne H1 H2
  refine ⟨⟨⟨H1, H2⟩, H1, H2⟩, ?_⟩
  ring

theorem rule42_fractional_real : rule42.HoldsF .real := rule42_reduction Laws.real

theorem rule42_fractional_complex : rule42.HoldsF .complex := rule42_reduction Laws.complex

theorem rule62_reduction [CharZero 𝕜] [CompleteSpace 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule62.conditions rule62.body rule62.result rule62.integrals := by
  refine L.reduction_near (derivative% rule62) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule62, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, hq1, H2, H3⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : c = a * e ^ 2 / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hn2 : 2 * a * e - b * d ≠ 0 := fun h => H1 (by
    rw [show b ^ 2 + -4 * a * (a * e ^ 2 / d ^ 2) = (2 * a * e - b * d) * (((-1) * 2 * a * e - b * d) / d ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : 2 * a * e + b * d ≠ 0 := fun h => H1 (by
    rw [show b ^ 2 + -4 * a * (a * e ^ 2 / d ^ 2) = (2 * a * e + b * d) * (((-1) * 2 * a * e + b * d) / d ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn4 : b ^ 2 - 4 * a * (a * e ^ 2 / d ^ 2) ≠ 0 := by
    rw [show b ^ 2 - 4 * a * (a * e ^ 2 / d ^ 2) = ((-1) * (2 * a * e - b * d) * (2 * a * e + b * d)) / (d ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (pow_ne_zero _ H3)
  have hn5 : a ≠ 0 := fun h => H2 (by
    rw [show a * e ^ 2 / d ^ 2 = a * (e ^ 2 / d ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn7 : a * d ^ 2 + a * e ^ 2 * x ^ 4 + b * d ^ 2 * x ^ 2 ≠ 0 := fun h => rootEdge_quartic E (a := a) (b := b) (c := a * e ^ 2 / d ^ 2) (t := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn5 hn4 (by linear_combination (norm := (field_simp; ring)) (1 / d ^ 2) * h)
  have hn8 : a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4 = ((a * d ^ 2 + a * e ^ 2 * x ^ 4 + b * d ^ 2 * x ^ 2)) / (d ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (hn7) (pow_ne_zero _ H3)
  have hn10 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4) 2 = I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4) 2 * (d + e * x ^ 2) by (field_simp <;> ring)]
    exact mul_ne_zero ((L.root_ne H4 hn8)) (H5)
  have hn11 : e ≠ 0 := fun h => H2 (by
    rw [show a * e ^ 2 / d ^ 2 = e * (a * e / d ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn12 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ hn11
  refine ⟨⟨⟨H4, (L.root_ne H4 hn8)⟩, H4, hn10⟩, hn12, ?_⟩
  have hs1 := L.root_sq _ H4
  refine eq_of_relation ((-1) / (I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4) 2 * (d + e * x ^ 2))) hs1 ?_
  have hx1 : I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4) 2 ≠ 0 := (L.root_ne H4 hn8)
  generalize I.root (a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule62_fractional_real : rule62.HoldsF .real := rule62_reduction Laws.real .real

theorem rule62_fractional_complex : rule62.HoldsF .complex := rule62_reduction Laws.complex .complex

theorem rule63_reduction [CharZero 𝕜] [CompleteSpace 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule63.conditions rule63.body rule63.result rule63.integrals := by
  refine L.reduction_near (derivative% rule63) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule63, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, hq1, H2⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : c = a * e ^ 2 / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H3, H4⟩ := hF
  have hn2 : a ≠ 0 := fun h => H1 (by simp [h])
  have hn3 : e ≠ 0 := fun h => H1 (by simp [h])
  have hn4 : 0 ^ 2 - 4 * a * (a * e ^ 2 / d ^ 2) ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * (a * e ^ 2 / d ^ 2) = ((-4) * a ^ 2 * e ^ 2) / (d ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn2)) (pow_ne_zero _ hn3)) (pow_ne_zero _ H2)
  have hn6 : d ^ 2 + e ^ 2 * x ^ 4 ≠ 0 := fun h => rootEdge_quartic E (a := a) (b := 0) (c := a * e ^ 2 / d ^ 2) (t := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn2 hn4 (by linear_combination (norm := (field_simp; ring)) (a / d ^ 2) * h)
  have hn7 : a + a * e ^ 2 / d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show a + a * e ^ 2 / d ^ 2 * x ^ 4 = (a * (d ^ 2 + e ^ 2 * x ^ 4)) / (d ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn2) (hn6)) (pow_ne_zero _ H2)
  have hn9 : (d + e * x ^ 2) * I.root (a + a * e ^ 2 / d ^ 2 * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + a * e ^ 2 / d ^ 2 * x ^ 4) 2 = I.root (a + a * e ^ 2 / d ^ 2 * x ^ 4) 2 * (d + e * x ^ 2) by (field_simp <;> ring)]
    exact mul_ne_zero ((L.root_ne H3 hn7)) (H4)
  have hn10 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ hn3
  refine ⟨⟨⟨H3, (L.root_ne H3 hn7)⟩, H3, hn9⟩, hn10, ?_⟩
  have hs1 := L.root_sq _ H3
  refine eq_of_relation ((-1) / (I.root (a + a * e ^ 2 / d ^ 2 * x ^ 4) 2 * (d + e * x ^ 2))) hs1 ?_
  have hx1 : I.root (a + a * e ^ 2 / d ^ 2 * x ^ 4) 2 ≠ 0 := (L.root_ne H3 hn7)
  generalize I.root (a + a * e ^ 2 / d ^ 2 * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule63_fractional_real : rule63.HoldsF .real := rule63_reduction Laws.real .real

theorem rule63_fractional_complex : rule63.HoldsF .complex := rule63_reduction Laws.complex .complex

theorem rule77_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule77_source.conditions rule77_source.body rule77_source.result rule77_source.integrals := by
  refine L.reduction (derivative% rule77_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule77_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := fun h => H3 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H2, hn1⟩, H2, H3⟩, ⟨mul_ne_zero (by norm_num) (H1), mul_ne_zero (by norm_num) (H1)⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H3 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule77_source_fractional_real : rule77_source.HoldsF .real := rule77_source_reduction Laws.real

theorem rule77_source_fractional_complex : rule77_source.HoldsF .complex := rule77_source_reduction Laws.complex

theorem rule78_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule78_source.conditions rule78_source.body rule78_source.result rule78_source.integrals := by
  refine L.reduction (derivative% rule78_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule78_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  have hn1 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H3 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H2, hn1⟩, H2, H3⟩, ⟨mul_ne_zero (by norm_num) (H1), mul_ne_zero (by norm_num) (H1)⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H3 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule78_source_fractional_real : rule78_source.HoldsF .real := rule78_source_reduction Laws.real

theorem rule78_source_fractional_complex : rule78_source.HoldsF .complex := rule78_source_reduction Laws.complex

theorem rule94_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule94.conditions rule94.body rule94.result rule94.integrals := by
  refine L.reduction (derivative% rule94) rfl (by decide) fun env hc x hF => ?_
  simp only [rule94, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hn1 := L.of_root_ne H5 H6
  have hp1 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨hp1.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (H1)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (H1)⟩, fun _ => hn1⟩, ?_⟩
  have hs1 := L.root_sq _ H5
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  generalize eD3 : c * d ^ 2 + -1 * b * d * e + (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule94_fractional_real : rule94.HoldsF .real := rule94_reduction Laws.real

theorem rule94_fractional_complex : rule94.HoldsF .complex := rule94_reduction Laws.complex

theorem listRule39_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule39.conditions listRule39.body listRule39.result listRule39.integrals := by
  refine L.reduction (derivative% listRule39) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule39, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hn1 := L.of_root_ne H5 H6
  have hp1 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn3 : 2 * d * (q + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show 2 * d * (q + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = 2 * (a * e ^ 2 - b * d * e + c * d ^ 2) * d * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H1)) (H3)
  refine ⟨⟨hp1.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5⟩, hn3⟩, hn3⟩, fun _ => hn1⟩, ?_⟩
  have hn4 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  generalize eD3 : c * d ^ 2 + -1 * b * d * e + (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule39_fractional_real : listRule39.HoldsF .real := listRule39_reduction Laws.real

theorem listRule39_fractional_complex : listRule39.HoldsF .complex := listRule39_reduction Laws.complex

theorem listRule40_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule40.conditions listRule40.body listRule40.result listRule40.integrals := by
  refine L.reduction (derivative% listRule40) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule40, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hn1 := L.of_root_ne H5 H6
  have hp1 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : 2 * d * (q + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show 2 * d * (q + 1) * (c * d ^ 2 + a * e ^ 2) = 2 * (a * e ^ 2 + c * d ^ 2) * d * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H1)) (H3)
  refine ⟨⟨hp1.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5⟩, hn2⟩, hn2⟩, fun _ => hn1⟩, ?_⟩
  have hn3 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  generalize eD3 : c * d ^ 2 + (-(c * x ^ 4) + X2 ^ 2) * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule40_fractional_real : listRule40.HoldsF .real := listRule40_reduction Laws.real

theorem listRule40_fractional_complex : listRule40.HoldsF .complex := listRule40_reduction Laws.complex

theorem rule2_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.reduction (derivative% rule2) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hp1 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1)
      (r := P.pow (b * x ^ 2 + c * x ^ 4) p * (b * x ^ 2 + c * x ^ 4)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp2 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1)
      (r := P.pow (b * x ^ 2 + c * x ^ 4) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hx : x ≠ 0 := fun h => L.pow.ne_zero _ _ hF (by rw [h]; ring)
  refine ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero H1 H2) hx⟩, ?_⟩
  have hD : 4 * p + 3 ≠ 0 := H2
  generalize P.pow (b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize eD1 : 4 * p + 3 = D1 at *
  field_simp
  subst eD1
  linear_combination X1 * hq1

theorem rule2_fractional_real : rule2.HoldsF .real := (rule2_reduction Laws.real).noIntegrals

theorem rule2_fractional_complex : rule2.HoldsF .complex := (rule2_reduction Laws.complex).noIntegrals

theorem rule35_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.reduction (derivative% rule35) rfl (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hn1 := L.of_root_ne H4 H5
  refine ⟨⟨⟨H4, H5⟩, ⟨H1, H2⟩, H4, H5⟩, ⟨⟨⟨⟨H1, H2⟩, ⟨H1, H2⟩, H3⟩, ⟨H1, H2⟩, H3⟩, ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.root (c * a⁻¹) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rule35_fractional_real : rule35.HoldsF .real := rule35_reduction Laws.real

theorem rule35_fractional_complex : rule35.HoldsF .complex := rule35_reduction Laws.complex

theorem rule95_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule95.conditions rule95.body rule95.result rule95.integrals := by
  refine L.reduction (derivative% rule95) rfl (by decide) fun env hc x hF => ?_
  simp only [rule95, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hn1 := L.of_root_ne H5 H6
  have hp1 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : 2 * d * (q + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show 2 * d * (q + 1) * (c * d ^ 2 + a * e ^ 2) = 2 * (a * e ^ 2 + c * d ^ 2) * d * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H1)) (H3)
  refine ⟨⟨hp1.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5⟩, hn2⟩, hn2⟩, fun _ => hn1⟩, ?_⟩
  have hn3 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  generalize eD3 : c * d ^ 2 + (-(c * x ^ 4) + X2 ^ 2) * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule95_fractional_real : rule95.HoldsF .real := rule95_reduction Laws.real

theorem rule95_fractional_complex : rule95.HoldsF .complex := rule95_reduction Laws.complex

end

end OSR.Rubi.S1_2_2_3
