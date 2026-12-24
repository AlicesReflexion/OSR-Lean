module

public import OSR.Rubi.C4.S4_5_3_1.Proofs1
public import OSR.Rubi.C4.S4_5_3_1.Proofs2
public import OSR.Rubi.C4.S4_5_3_1.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.5.3.1: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_5_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions rule3_nondegenerate.body rule3_nondegenerate.result
      rule3_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "A" = A, env "B" = B, env "a" = a, env "b" = b at *
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  field_simp
  ring1

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  rule3_nondegenerate_linear Laws.real

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex :=
  rule3_nondegenerate_linear Laws.complex

theorem rule41_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body rule41.result
      rule41.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule41, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "A" = A, env "B" = B, env "a" = a, env "b" = b at *
  have S0 : I.fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero (L.fn.csc_ne _ (by tauto))
  have d0 : d ≠ 0 := by tauto
  have h32 := L.half_pow (v := d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) 1 (L.root_pow _ _ (by tauto) (mul_ne_zero d0 S0))
    (by push_cast; linear_combination L.fn.half) rfl
  rw [zpow_one] at h32
  have h33 := L.root_ne (u := d * I.fn .csc (e + f * x)) (by tauto) (mul_ne_zero d0 S0)
  rw [h32.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (d * σ) (by assumption)
  generalize I.root (d * σ) 2 = r1 at *
  have q2 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r2 at *
  field_simp

theorem rule41_fractional_real : rule41.HoldsF .real :=
  rule41_linear Laws.real

theorem rule41_fractional_complex : rule41.HoldsF .complex :=
  rule41_linear Laws.complex

theorem rule42_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule42_source.conditions rule42_source.body rule42_source.result
      rule42_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule42_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "A" = A, env "B" = B, env "d" = d at *
  have r0 : I.root (0 : 𝕜) 2 = 0 := by simpa using L.root_sq 0 L.root_zero
  have d0 : d ≠ 0 := by
    rintro rfl
    simp [r0] at hF
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  have q2 := L.root_sq (d * σ) (by assumption)
  generalize I.root (d * σ) 2 = r2 at *
  field_simp
  simp only [q1, q2]
  ring1

theorem rule42_source_fractional_real : rule42_source.HoldsF .real :=
  rule42_source_linear Laws.real

theorem rule42_source_fractional_complex : rule42_source.HoldsF .complex :=
  rule42_source_linear Laws.complex

theorem rule46_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body rule46.result
      rule46.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule46, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "p" = p at *
  obtain ⟨h1, h2, ⟨m, rfl⟩, ⟨n, rfl⟩, ⟨p, rfl⟩, a0, b0, -, -, c0, -⟩ := hc
  obtain ⟨⟨⟨hs, u0⟩, -, v0⟩, -, w0⟩ := hF
  have S0 := L.fn.csc_ne _ hs
  have e1 : (2 : 𝕜) * (m : 𝕜) = ((2 * m : ℤ) : 𝕜) := by push_cast; ring
  have e2 : (n : 𝕜) - m = ((n - m : ℤ) : 𝕜) := by push_cast; ring
  have e3 : (m : 𝕜) + n + p = ((m + n + p : ℤ) : 𝕜) := by push_cast; ring
  have h3 : b * d = -(a * c) := by
    refine mul_left_cancel₀ a0 ?_
    linear_combination b * h1 + c * h2
  simp only [e1, e2, e3, L.dom_int, L.pow_int, L.fn.csc_eq] at u0 v0 w0 ⊢
  have h4 := L.fn.sq (e + f * x)
  generalize I.sin (e + f * x) = s at *
  generalize I.cos (e + f * x) = t at *
  have i1 : a + b * s⁻¹ = (b + a * s) * s⁻¹ := by field_simp; ring
  have i2 : c + d * s⁻¹ = (d + c * s) * s⁻¹ := by field_simp; ring
  have i3 : A + B * s⁻¹ = (B + A * s) * s⁻¹ := by field_simp; ring
  rw [i1] at u0 ⊢
  rw [i2] at v0 ⊢
  rw [i3] at w0 ⊢
  replace u0 := left_ne_zero_of_mul u0
  replace v0 := left_ne_zero_of_mul v0
  replace w0 := left_ne_zero_of_mul w0
  have h5 : -(a * c) * t ^ 2 = (b + a * s) * (d + c * s) := by
    linear_combination (-(a * c)) * h4 - h3 - s * h1
  have t0 : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero u0 v0 (by rw [← h5]; ring)
  have ac := neg_ne_zero.2 (mul_ne_zero a0 c0)
  refine ⟨⟨⟨⟨t0, v0⟩, w0⟩, S0, zpow_ne_zero _ S0⟩, ac, ?_⟩
  have h6 : (-(a * c)) ^ m * t ^ (2 * m) = (b + a * s) ^ m * (d + c * s) ^ m := by
    rw [zpow_mul, ← mul_zpow, ← mul_zpow, ← h5, zpow_ofNat]
  have s1 := zpow_ne_zero m S0
  have s2 := zpow_ne_zero n S0
  have s3 := zpow_ne_zero p S0
  have v1 := zpow_ne_zero m v0
  simp only [mul_zpow, inv_zpow, zpow_add₀ S0, zpow_sub₀ v0]
  have v2 := zpow_ne_zero n v0
  have w1 := zpow_ne_zero p w0
  generalize (-(a * c)) ^ m = k1 at *
  generalize t ^ (2 * m) = k2 at *
  generalize (b + a * s) ^ m = U at *
  generalize (d + c * s) ^ m = V at *
  generalize (d + c * s) ^ n = V' at *
  generalize (B + A * s) ^ p = W at *
  field_simp
  linear_combination h6

theorem rule46_fractional_real : rule46.HoldsF .real :=
  rule46_linear Laws.real

theorem rule46_fractional_complex : rule46.HoldsF .complex :=
  rule46_linear Laws.complex

end OSR.Rubi.S4_5_3_1
