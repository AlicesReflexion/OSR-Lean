module

public import OSR.Rubi.C6.S6_7_9.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Rubi.C6.S6_7_9.Proofs4
public import OSR.Rubi.C6.S6_7_9.Proofs11
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: an integrated term and a new integral, and quotients of two powers -/

namespace OSR.Rubi.S6_7_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_source_reduction (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3_source.conditions rule3_source.body rule3_source.result rule3_source.integrals := by
  refine L.reduction (derivative% rule3_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3_source, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
    Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hab, hm, hf, hb⟩ := hc
  obtain ⟨⟨Hm, -⟩, -, h0⟩ := hF
  have hm' : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have h1 := L.shift (e := m + 1) (r := P.pow (e + f * x) m * (e + f * x)) 1 1 Hm rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have E0 := L.fn.exp_ne (c + d * x)
  rw [L.fn.sinh_exp] at h0 ⊢
  rw [L.fn.cosh_exp, show m + 1 + -1 = m by ring]
  generalize I.exp (c + d * x) = E at *
  generalize P.pow (e + f * x) m = M at *
  have h2 : (a + b * E) ^ 2 = 2 * b * E * (a + b * ((E - E⁻¹) * 2⁻¹)) := by
    field_simp
    linear_combination hab
  have h3 : a + b * E ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at h2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) E0) h0 h2.symm
  have h4 : (a + b * ((E - E⁻¹) * 2⁻¹))⁻¹ = 2 * b * E * ((a + b * E) ^ 2)⁻¹ := by
    rw [h2]
    field_simp
  refine ⟨⟨Hm, h3⟩, ⟨h1.1, mul_ne_zero (mul_ne_zero hb hf) hm'⟩, ?_⟩
  rw [h4]
  field_simp
  linear_combination -M * hab

theorem rule3_source_fractional_real : rule3_source.HoldsF .real := rule3_source_reduction .real

theorem rule3_source_fractional_complex : rule3_source.HoldsF .complex := rule3_source_reduction .complex

theorem rule90_reduction (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule90.conditions rule90.body rule90.result rule90.integrals := by
  refine L.reduction (derivative% rule90) rfl (by decide) fun env hc x hF => ?_
  simp only [rule90, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
    Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hbd, hd⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have n1 := L.fn.tanh_ne _ h1
  have n2 := L.fn.tanh_ne _ h2
  have hs : d = b ∨ d = -b := by
    have : (d - b) * (d + b) = 0 := by linear_combination -hbd
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by linear_combination h)
    · exact .inr (by linear_combination h)
  refine ⟨⟨L.fn.sech_of _ n1, L.fn.sech_of _ n2⟩, by simp [hd, L.cosh_defined], ?_⟩
  simp only [L.fn.csch_eq, L.fn.sech_eq, L.fn.tanh_eq, L.fn.coth_eq]
  rcases hs with rfl | rfl
  · rw [cosh_diff L (u := c + d * x) (v := a + d * x) (w := (d * c + -1 * a * d) * d⁻¹) (by field_simp; ring)]
    field_simp
    ring
  · have b0 : b ≠ 0 := fun h => hd (by rw [h, neg_zero])
    rw [cosh_diff L (u := -(c + -b * x)) (v := a + b * x) (w := (b * c + -1 * a * -b) * (-b)⁻¹) (by field_simp; ring),
      (hyperbolic_neg L (c + -b * x)).1, (hyperbolic_neg L (c + -b * x)).2]
    generalize I.fn .sinh (a + b * x) = SA at *
    generalize I.fn .cosh (a + b * x) = CA at *
    generalize I.fn .sinh (c + -b * x) = SC at *
    generalize I.fn .cosh (c + -b * x) = CC at *
    field_simp
    ring

theorem rule90_fractional_real : rule90.HoldsF .real := rule90_reduction .real

theorem rule90_fractional_complex : rule90.HoldsF .complex := rule90_reduction .complex

theorem rule91_reduction (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule91.conditions rule91.body rule91.result rule91.integrals := by
  refine L.reduction (derivative% rule91) rfl (by decide) fun env hc x hF => ?_
  simp only [rule91, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
    Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hbd, hd⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have n1 := L.fn.coth_ne _ h1
  have n2 := L.fn.coth_ne _ h2
  have hs : d = b ∨ d = -b := by
    have : (d - b) * (d + b) = 0 := by linear_combination -hbd
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by linear_combination h)
    · exact .inr (by linear_combination h)
  refine ⟨⟨L.fn.csch_of _ n1, L.fn.csch_of _ n2⟩, by simp [hd, L.cosh_defined], ?_⟩
  simp only [L.fn.csch_eq, L.fn.sech_eq, L.fn.tanh_eq, L.fn.coth_eq]
  rcases hs with rfl | rfl
  · rw [cosh_diff L (u := c + d * x) (v := a + d * x) (w := (d * c + -1 * a * d) * d⁻¹) (by field_simp; ring)]
    field_simp
    ring
  · have b0 : b ≠ 0 := fun h => hd (by rw [h, neg_zero])
    rw [cosh_diff L (u := -(c + -b * x)) (v := a + b * x) (w := (b * c + -1 * a * -b) * (-b)⁻¹) (by field_simp; ring),
      (hyperbolic_neg L (c + -b * x)).1, (hyperbolic_neg L (c + -b * x)).2]
    generalize I.fn .sinh (a + b * x) = SA at *
    generalize I.fn .cosh (a + b * x) = CA at *
    generalize I.fn .sinh (c + -b * x) = SC at *
    generalize I.fn .cosh (c + -b * x) = CC at *
    field_simp
    ring

theorem rule91_fractional_real : rule91.HoldsF .real := rule91_reduction .real

theorem rule91_fractional_complex : rule91.HoldsF .complex := rule91_reduction .complex

theorem rule84_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule84.conditions rule84.body rule84.result rule84.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [Toolkit.sechReduce, Toolkit.cschReduce, Toolkit.mkRule, rule84, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "v" = v, env "m" = m, env "n" = n at *
  obtain ⟨⟨k, rfl⟩, hn⟩ := hc
  obtain rfl : n = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination hn
  obtain ⟨⟨h1, -⟩, -, h2⟩ := hF
  have n1 := L.fn.sech_ne _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have e1 : a * I.fn .cosh v + b * I.fn .sinh v = I.fn .cosh v * (a + b * I.fn .tanh v) := by
    rw [L.fn.tanh_eq]
    field_simp
  rw [e1]
  refine ⟨⟨⟨L.cosh_defined _, L.sinh_defined _⟩, L.pow.int_defined _ _ (mul_ne_zero n1 n2)⟩, ?_⟩
  simp only [L.pow.pow_int]
  rw [L.fn.sech_eq, mul_zpow, inv_zpow, zpow_neg]

theorem rule84_fractional_real : rule84.HoldsF .real := rule84_linear .real

theorem rule84_fractional_complex : rule84.HoldsF .complex := rule84_linear .complex

theorem rule85_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule85.conditions rule85.body rule85.result rule85.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [Toolkit.sechReduce, Toolkit.cschReduce, Toolkit.mkRule, rule85, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "v" = v, env "m" = m, env "n" = n at *
  obtain ⟨⟨k, rfl⟩, hn⟩ := hc
  obtain rfl : n = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination hn
  obtain ⟨⟨h1, -⟩, -, h2⟩ := hF
  have n1 := L.fn.csch_ne _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have e1 : b * I.fn .cosh v + a * I.fn .sinh v = I.fn .sinh v * (a + b * I.fn .coth v) := by
    rw [L.fn.coth_eq]
    field_simp
    ring
  rw [e1]
  refine ⟨⟨⟨L.cosh_defined _, L.sinh_defined _⟩, L.pow.int_defined _ _ (mul_ne_zero n1 n2)⟩, ?_⟩
  simp only [L.pow.pow_int]
  rw [L.fn.csch_eq, mul_zpow, inv_zpow, zpow_neg]

theorem rule85_fractional_real : rule85.HoldsF .real := rule85_linear .real

theorem rule85_fractional_complex : rule85.HoldsF .complex := rule85_linear .complex

end

end OSR.Rubi.S6_7_9
