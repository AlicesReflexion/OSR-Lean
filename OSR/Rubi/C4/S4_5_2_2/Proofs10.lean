module

public import OSR.Rubi.C4.S4_5_2_2.Proofs1
public import OSR.Rubi.C4.S4_5_2_2.Proofs2
public import OSR.Rubi.C4.S4_5_2_2.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.TrigonometricRadicands

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.5.2.2: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_5_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule17_linear [CharZero 𝕜] (L : TrigNear I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result
      rule17.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, Away] at hN hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have h0 := L.csc_ne' (by tauto) (hN.mono fun y hy => (by tauto : I.rootDefined (a + b * I.fn .csc (e + f * y)) 2)) (by tauto)
    (by tauto)
  have hr := L.root_ne (by tauto) h0
  have S0 : I.fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero (L.fn.csc_ne _ (by tauto))
  have d0 : g ≠ 0 := by tauto
  have h32 := L.half_pow (v := g * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) 1 (L.root_pow _ _ (by tauto) (mul_ne_zero d0 S0))
    (by push_cast; linear_combination L.fn.half) rfl
  rw [zpow_one] at h32
  have h33 := L.root_ne (u := g * I.fn .csc (e + f * x)) (by tauto) (mul_ne_zero d0 S0)
  rw [h32.2]
  refine ⟨by tauto, by tauto, ?_⟩
  clear hN
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (g * σ) (by assumption)
  generalize I.root (g * σ) 2 = r1 at *
  have q2 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r2 at *
  field_simp
  simp only [q1, q2]
  ring1

theorem rule17_fractional_real : rule17.HoldsF .real :=
  rule17_linear TrigNear.real

theorem rule17_fractional_complex : rule17.HoldsF .complex :=
  rule17_linear TrigNear.complex

theorem rule23_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule23_source.conditions rule23_source.body rule23_source.result
      rule23_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule23_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rule23_source_fractional_real : rule23_source.HoldsF .real :=
  rule23_source_linear Laws.real

theorem rule23_source_fractional_complex : rule23_source.HoldsF .complex :=
  rule23_source_linear Laws.complex

theorem rule27_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27_source.conditions rule27_source.body rule27_source.result
      rule27_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rule27_source_fractional_real : rule27_source.HoldsF .real :=
  rule27_source_linear Laws.real

theorem rule27_source_fractional_complex : rule27_source.HoldsF .complex :=
  rule27_source_linear Laws.complex

theorem rule6_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.reduction (derivative% rule6) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, hi1⟩, Hg1, Ho1, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H12 (by push_cast; ring)
  have hn1 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) * (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_shift (n := k1) H3 (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (-(a * d) / b + d * I.fn .csc (e + f * x)) ^ k1 = (-1 : 𝕜) ^ k1 * d ^ k1 * (a - b * I.fn .csc (e + f * x)) ^ k1 * (b ^ k1)⁻¹ := by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc (e + f * x)) * b ^ (-1 : ℤ) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b, show (-1 : ℤ) * k1 = -k1 by ring, hz1]
  have hp1 := L.half_pow (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (-(a * d) / b + d * I.fn .csc (e + f * x)) 2 * ((-1 : 𝕜) ^ k1 * d ^ k1 * (a - b * I.fn .csc (e + f * x)) ^ k1 * (b ^ k1)⁻¹)) k1 H12
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz2 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_shift (n := k1) H6 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : (a - b * I.fn .csc (e + f * x)) ^ (k1 - 1) = (a - b * I.fn .csc (e + f * x)) ^ k1 * (a - b * I.fn .csc (e + f * x))⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : b ^ (1 - k1) = (b ^ k1)⁻¹ * b := zpow_shift (n := k1) H3 (-1) 1 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (-(a * d) / b + d * I.fn .csc (e + f * x)) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((a - b * I.fn .csc (e + f * x)) ^ k1 * (a - b * I.fn .csc (e + f * x))⁻¹) * ((b ^ k1)⁻¹ * b) := by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc (e + f * x)) * b ^ (-1 : ℤ) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 - 1) = 1 - k1 by ring, hz2, hz3, hz4, hz5]
  have hp2 := L.half_pow (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) + 1 / 2 + -1 * 1) (r := I.root (-(a * d) / b + d * I.fn .csc (e + f * x)) 2 * ((-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((a - b * I.fn .csc (e + f * x)) ^ k1 * (a - b * I.fn .csc (e + f * x))⁻¹) * ((b ^ k1)⁻¹ * b))) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz6 : (-1 : 𝕜) ^ (k1 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_shift (n := k1) (by norm_num) 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz7 : d ^ (k1 - 2) = d ^ k1 * (d ^ 2)⁻¹ := zpow_shift (n := k1) H6 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz8 : (a - b * I.fn .csc (e + f * x)) ^ (k1 - 2) = (a - b * I.fn .csc (e + f * x)) ^ k1 * ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹ := zpow_shift (n := k1) hn1 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz9 : b ^ (2 - k1) = (b ^ k1)⁻¹ * b ^ 2 := zpow_shift (n := k1) H3 (-1) 2 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : (-(a * d) / b + d * I.fn .csc (e + f * x)) ^ (k1 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ * (d ^ k1 * (d ^ 2)⁻¹) * ((a - b * I.fn .csc (e + f * x)) ^ k1 * ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹) * ((b ^ k1)⁻¹ * b ^ 2) := by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc (e + f * x)) * b ^ (-1 : ℤ) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 - 2) = 2 - k1 by ring, hz6, hz7, hz8, hz9]
  have hp4 := L.half_pow (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) + 1 / 2 + -1 * 1 + -1) (r := I.root (-(a * d) / b + d * I.fn .csc (e + f * x)) 2 * ((-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ * (d ^ k1 * (d ^ 2)⁻¹) * ((a - b * I.fn .csc (e + f * x)) ^ k1 * ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹) * ((b ^ k1)⁻¹ * b ^ 2))) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by rw [hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : 2 * m + 2 * (k1 : 𝕜) + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 2 0 (by decide) Ho1' Hg1 (by push_cast; linear_combination (1) * h0)) (fun Ho1' => O.combination _ _ _ _ 2 0 0 (by decide) Hg1 Hg1 (by push_cast; linear_combination (1) * (h0 - (2) * Ho1')))
  have hn3 : f * (m + ((k1 : 𝕜) + 1 / 2)) ≠ 0 := by
    rw [show f * (m + ((k1 : 𝕜) + 1 / 2)) = (1 / 2) * f * (2 * m + 2 * (k1 : 𝕜) + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn2)
  have hn4 : m + ((k1 : 𝕜) + 1 / 2) ≠ 0 := by
    rw [show m + ((k1 : 𝕜) + 1 / 2) = (1 / 2) * (2 * m + 2 * (k1 : 𝕜) + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  refine ⟨⟨⟨H11, H11, H10⟩, H11, hp2.1⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H8)), H11, H10⟩, H11, hp2.1⟩, hn3⟩, hn4⟩, ⟨fun _ => FnDeriv.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H8)) rfl, fun _ => FnDeriv.csc L.fn H11 rfl⟩, fun _ => FnDeriv.csc L.fn H11 rfl⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.fn .csc (e + f * x)) m * (-1 : 𝕜) ^ k1 * (a - b * I.fn .csc (e + f * x)) ^ k1 * d ^ k1 * b * I.root (-(a * d) / b + d * I.fn .csc (e + f * x)) 2 * (2 * a ^ 2 + 2 * a * b * I.fn .csc (e + f * x) * m - 2 * a * b * I.fn .csc (e + f * x) * (k1 : 𝕜) + a * b * I.fn .csc (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * m - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * (k1 : 𝕜) - b ^ 2 * I.fn .csc (e + f * x) ^ 2))) / (b ^ k1 * (2 * m + 2 * (k1 : 𝕜) + 1) * (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2)) (L.fn.cot_sq_csc (L.fn.csc_ne _ H8)) ?_
  refine eq_of_relation ((-(P.pow (a + b * I.fn .csc (e + f * x)) m * (-1 : 𝕜) ^ k1 * (a - b * I.fn .csc (e + f * x)) ^ k1 * d ^ k1 * I.fn .csc (e + f * x) * I.root (-(a * d) / b + d * I.fn .csc (e + f * x)) 2 * (2 * a * m - 2 * a * (k1 : 𝕜) + a - 2 * b * I.fn .csc (e + f * x) * m - 2 * b * I.fn .csc (e + f * x) * (k1 : 𝕜) + b * I.fn .csc (e + f * x)))) / (b ^ k1 * (2 * m + 2 * (k1 : 𝕜) + 1) * (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show 2 * m + 2 * (k1 : 𝕜) + 1 = 2 * (m + ((k1 : 𝕜) + 1 / 2)) by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.root (-(a * d) / b + d * X1) 2 = X3 at *
  generalize (-1 : 𝕜) ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize (a - b * X1) ^ k1 = X6 at *
  generalize b ^ k1 = X7 at *
  generalize I.fn .cot (e + f * x) = X8 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : a - b * X1 = D2 at *
  generalize eD3 : m + ((k1 : 𝕜) + 1 / 2) = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_reduction Laws.real .real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_reduction Laws.complex .complex

end OSR.Rubi.S4_5_2_2
