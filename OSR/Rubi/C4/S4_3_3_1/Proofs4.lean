module

public import OSR.Rubi.C4.S4_3_3_1.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigonometricRadicands

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.3.3.1: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_3_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule26_linear [CharZero 𝕜] (L : TrigNear I P) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result
      rule26.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, Away] at hN hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "A" = A, env "B" = B, env "a" = a, env "b" = b at *
  have h0 := L.tan_ne' (by tauto) (hN.mono fun y hy => (by tauto : I.rootDefined (c + d * I.tan (e + f * y)) 2)) (fun hb => absurd hb (by tauto))
    (by tauto)
  have hr := L.root_ne (by tauto) h0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hN
  generalize I.tan (e + f * x) = τ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (c + d * τ) (by assumption)
  generalize I.root (c + d * τ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rule26_fractional_real : rule26.HoldsF .real :=
  rule26_linear TrigNear.real

theorem rule26_fractional_complex : rule26.HoldsF .complex :=
  rule26_linear TrigNear.complex

theorem rule26_listRule25_linear [CharZero 𝕜] (L : TrigNear I P) :
    AntiderivRecHoldsF I P "x" rule26_listRule25.conditions rule26_listRule25.body rule26_listRule25.result
      rule26_listRule25.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rule26_listRule25, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, Away] at hN hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "A" = A, env "B" = B, env "a" = a, env "b" = b at *
  have h0 := L.tan_ne' (by tauto) (hN.mono fun y hy => (by tauto : I.rootDefined (c + d * I.tan (e + f * y)) 2)) (fun hb => absurd hb (by tauto))
    (by tauto)
  have hr := L.root_ne (by tauto) h0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hN
  generalize I.tan (e + f * x) = τ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (c + d * τ) (by assumption)
  generalize I.root (c + d * τ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rule26_listRule25_fractional_real : rule26_listRule25.HoldsF .real :=
  rule26_listRule25_linear TrigNear.real

theorem rule26_listRule25_fractional_complex : rule26_listRule25.HoldsF .complex :=
  rule26_listRule25_linear TrigNear.complex

theorem rule28_linear [CharZero 𝕜] (L : TrigNear I P) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result
      rule28.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rule28, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, Away] at hN hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "A" = A, env "B" = B, env "c" = c, env "d" = d at *
  have h0 := L.tan_ne' (by tauto) (hN.mono fun y hy => (by tauto : I.rootDefined (a + b * I.tan (e + f * y)) 2)) (fun hb => absurd hb (by tauto))
    (by tauto)
  have hr := L.root_ne (by tauto) h0
  refine ⟨by tauto, ?_⟩
  clear hN
  generalize I.tan (e + f * x) = τ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * τ) (by assumption)
  generalize I.root (a + b * τ) 2 = r1 at *
  have q2 := L.root_sq (c + d * τ) (by assumption)
  generalize I.root (c + d * τ) 2 = r2 at *
  field_simp
  simp only [q1, q2]
  ring1

theorem rule28_fractional_real : rule28.HoldsF .real :=
  rule28_linear TrigNear.real

theorem rule28_fractional_complex : rule28.HoldsF .complex :=
  rule28_linear TrigNear.complex

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.reduction (derivative% rule7) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, Ho1, Ho2, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.tan (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + n ≠ 0 := fun h0 => Ho2.elim (fun Ho2' => O.combination _ _ _ _ 1 1 0 (by decide) Ho2' Ho1 (by push_cast; linear_combination (1) * h0)) (fun Ho2' => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1 (by push_cast; linear_combination (1) * (h0 - (1) * Ho2')))
  have hn2 : d * f * (m + n) ≠ 0 := by
    rw [show d * f * (m + n) = d * f * (m + n) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H4)) (hn1)
  have hn3 : d * (m + n) ≠ 0 := by
    rw [show d * (m + n) = d * (m + n) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨H12, hp1.1⟩, H12, H11⟩, H12⟩, ⟨⟨⟨⟨⟨H12, hp1.1⟩, H12, hp2.1⟩, hn2⟩, hn3⟩, fun _ => FnDeriv.tan L.fn H12 rfl, fun _ => FnDeriv.tan L.fn H12 rfl⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan (e + f * x)) n * B * (c + d * I.tan (e + f * x)) * (m - 1)) / (d * (m + n) * (a + b * I.tan (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : m + n ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule7_fractional_real : rule7.HoldsF .real := rule7_reduction Laws.real .real

theorem rule7_fractional_complex : rule7.HoldsF .complex := rule7_reduction Laws.complex .complex

end OSR.Rubi.S4_3_3_1
