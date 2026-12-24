module

public import OSR.Rubi.C7.S7_3_6.Stated3
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule8_complexCoefficients_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule8_complexCoefficients.conditions rule8_complexCoefficients.body rule8_complexCoefficients.result rule8_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule8_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨d1, d2, d3, h3⟩ := L.exp_arctanh_half n h2
  rw [show -1 * a * x = -(a * x) by ring, h3]
  exact ⟨⟨⟨h1, d1⟩, d2, d3⟩, by ring⟩

theorem rule8_complexCoefficients_fractional_real : rule8_complexCoefficients.HoldsF .real := rule8_complexCoefficients_linear FunLaws.real

theorem rule8_complexCoefficients_fractional_complex : rule8_complexCoefficients.HoldsF .complex := rule8_complexCoefficients_linear FunLaws.complex

theorem rule19_exponent_complexCoefficients_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule19_exponent_complexCoefficients.conditions rule19_exponent_complexCoefficients.body rule19_exponent_complexCoefficients.result rule19_exponent_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule19_exponent_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : c ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + -1 * (2 * (k : 𝕜)) * 2⁻¹) 1 (-k) h1 rfl (by push_cast; ring) rfl
  have p2 := L.int_pow (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.int_pow (e := 2 * (k : 𝕜)) (k + k) h3 (by push_cast; ring) rfl
  rw [h5, p1.2, p2.2, p3.2]
  refine ⟨⟨p1.1, p3.1⟩, p2.1, ?_⟩
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [zpow_neg, h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h3, zpow_one]
  field_simp

theorem rule19_exponent_complexCoefficients_fractional_real : rule19_exponent_complexCoefficients.HoldsF .real := rule19_exponent_complexCoefficients_linear FunLaws.real

theorem rule19_exponent_complexCoefficients_fractional_complex : rule19_exponent_complexCoefficients.HoldsF .complex := rule19_exponent_complexCoefficients_linear FunLaws.complex

theorem rule20_exponent_complexCoefficients_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule20_exponent_complexCoefficients.conditions rule20_exponent_complexCoefficients.body rule20_exponent_complexCoefficients.result rule20_exponent_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule20_exponent_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : c ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + 2 * (k : 𝕜) * 2⁻¹) 1 k h1 rfl (by push_cast; ring) rfl
  have p2 := L.int_pow (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.int_pow (e := 2 * (k : 𝕜)) (k + k) h4 (by push_cast; ring) rfl
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [show 1 + -1 * a * x = 1 + -(a * x) by ring, h5, p1.2, p2.2, p3.2]
  refine ⟨⟨p1.1, p3.1, zpow_ne_zero _ h4⟩, ⟨p2.1, h7⟩, ?_⟩
  rw [h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h4, zpow_one]
  field_simp

theorem rule20_exponent_complexCoefficients_fractional_real : rule20_exponent_complexCoefficients.HoldsF .real := rule20_exponent_complexCoefficients_linear FunLaws.real

theorem rule20_exponent_complexCoefficients_fractional_complex : rule20_exponent_complexCoefficients.HoldsF .complex := rule20_exponent_complexCoefficients_linear FunLaws.complex

theorem rule30_complexCoefficients_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule30_complexCoefficients.conditions rule30_complexCoefficients.body rule30_complexCoefficients.result rule30_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule30_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : c ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + -1 * (2 * (k : 𝕜)) * 2⁻¹) 1 (-k) h1 rfl (by push_cast; ring) rfl
  have p2 := L.int_pow (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.int_pow (e := 2 * (k : 𝕜)) (k + k) h3 (by push_cast; ring) rfl
  rw [h5, p1.2, p2.2, p3.2]
  refine ⟨⟨⟨h0, p1.1⟩, p3.1⟩, p2.1, ?_⟩
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [zpow_neg, h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h3, zpow_one]
  field_simp

theorem rule30_complexCoefficients_fractional_real : rule30_complexCoefficients.HoldsF .real := rule30_complexCoefficients_linear FunLaws.real

theorem rule30_complexCoefficients_fractional_complex : rule30_complexCoefficients.HoldsF .complex := rule30_complexCoefficients_linear FunLaws.complex

theorem rule31_complexCoefficients_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule31_complexCoefficients.conditions rule31_complexCoefficients.body rule31_complexCoefficients.result rule31_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule31_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : c ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + 2 * (k : 𝕜) * 2⁻¹) 1 k h1 rfl (by push_cast; ring) rfl
  have p2 := L.int_pow (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.int_pow (e := 2 * (k : 𝕜)) (k + k) h4 (by push_cast; ring) rfl
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [show 1 + -1 * a * x = 1 + -(a * x) by ring, h5, p1.2, p2.2, p3.2]
  refine ⟨⟨⟨h0, p1.1⟩, p3.1, zpow_ne_zero _ h4⟩, ⟨p2.1, h7⟩, ?_⟩
  rw [h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h4, zpow_one]
  field_simp

theorem rule31_complexCoefficients_fractional_real : rule31_complexCoefficients.HoldsF .real := rule31_complexCoefficients_linear FunLaws.real

theorem rule31_complexCoefficients_fractional_complex : rule31_complexCoefficients.HoldsF .complex := rule31_complexCoefficients_linear FunLaws.complex

end OSR.Rubi.S7_3_6
