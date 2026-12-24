module

public import OSR.Rubi.C6.S6_7_9.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: products and quotients of hyperbolic functions, in exponentials or with doubled arguments -/

namespace OSR.Rubi.S6_7_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem cosh_double (L : Laws I P) {u v : 𝕜} (h : v = u + u) :
    I.fn .cosh v = 2 * I.fn .sinh u ^ 2 + 1 := by
  rw [h, L.fn.cosh_exp, L.fn.sinh_exp, L.fn.exp_add]
  have := L.fn.exp_ne u
  field_simp
  ring

theorem sinh_diff (L : Laws I P) {u v w : 𝕜} (h : w = u + -v) :
    I.fn .sinh w = I.fn .sinh u * I.fn .cosh v - I.fn .cosh u * I.fn .sinh v := by
  simp only [h, L.fn.sinh_exp, L.fn.cosh_exp, L.fn.exp_add, L.fn.exp_neg]
  have := L.fn.exp_ne u
  have := L.fn.exp_ne v
  field_simp
  ring

theorem cosh_diff (L : Laws I P) {u v w : 𝕜} (h : w = u + -v) :
    I.fn .cosh w = I.fn .cosh u * I.fn .cosh v - I.fn .sinh u * I.fn .sinh v := by
  simp only [h, L.fn.sinh_exp, L.fn.cosh_exp, L.fn.exp_add, L.fn.exp_neg]
  have := L.fn.exp_ne u
  have := L.fn.exp_ne v
  field_simp
  ring

/-- `sinh` is odd and `cosh` is even. -/
theorem hyperbolic_neg (L : Laws I P) (u : 𝕜) :
    I.fn .sinh (-u) = -I.fn .sinh u ∧ I.fn .cosh (-u) = I.fn .cosh u := by
  simp only [L.fn.sinh_exp, L.fn.cosh_exp, L.fn.exp_neg, inv_inv]
  exact ⟨by ring, by ring⟩

theorem rule46_source_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule46_source.conditions rule46_source.body rule46_source.result rule46_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule46_source, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, h1⟩ := hF
  have nS := L.fn.coth_ne _ h1
  have e2 : I.exp (2 * (c + d * x)) = I.exp (c + d * x) ^ 2 := by rw [two_mul, L.fn.exp_add, sq]
  have e1 : I.exp (-1 * (a + b * x)) = (I.exp (a + b * x))⁻¹ := by rw [neg_one_mul, L.fn.exp_neg]
  rw [e1, e2, L.fn.coth_eq, L.fn.cosh_exp (a + b * x), L.fn.cosh_exp, L.fn.sinh_exp]
  rw [L.fn.sinh_exp] at nS
  have hE := L.fn.exp_ne (c + d * x)
  have hG := L.fn.exp_ne (a + b * x)
  generalize I.exp (c + d * x) = E at *
  generalize I.exp (a + b * x) = G at *
  have h2 : 1 - E ^ 2 ≠ 0 := fun h => nS (by field_simp; linear_combination -h)
  have h3 : (E - E⁻¹) * 2⁻¹ = -(1 - E ^ 2) * (2 * E)⁻¹ := by field_simp; ring
  rw [h3, show 1 + -1 * E ^ 2 = 1 - E ^ 2 by ring]
  refine ⟨?_, ?_⟩
  · tauto
  · field_simp
    ring

theorem rule46_source_fractional_real : rule46_source.HoldsF .real := rule46_source_linear .real

theorem rule46_source_fractional_complex : rule46_source.HoldsF .complex := rule46_source_linear .complex

theorem rule47_source_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule47_source.conditions rule47_source.body rule47_source.result rule47_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule47_source, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, h1⟩ := hF
  have nS := L.fn.coth_ne _ h1
  have e2 : I.exp (2 * (c + d * x)) = I.exp (c + d * x) ^ 2 := by rw [two_mul, L.fn.exp_add, sq]
  have e1 : I.exp (-1 * (a + b * x)) = (I.exp (a + b * x))⁻¹ := by rw [neg_one_mul, L.fn.exp_neg]
  rw [e1, e2, L.fn.coth_eq, L.fn.sinh_exp (a + b * x), L.fn.cosh_exp, L.fn.sinh_exp]
  rw [L.fn.sinh_exp] at nS
  have hE := L.fn.exp_ne (c + d * x)
  have hG := L.fn.exp_ne (a + b * x)
  generalize I.exp (c + d * x) = E at *
  generalize I.exp (a + b * x) = G at *
  have h2 : 1 - E ^ 2 ≠ 0 := fun h => nS (by field_simp; linear_combination -h)
  have h3 : (E - E⁻¹) * 2⁻¹ = -(1 - E ^ 2) * (2 * E)⁻¹ := by field_simp; ring
  rw [h3, show 1 + -1 * E ^ 2 = 1 - E ^ 2 by ring]
  refine ⟨?_, ?_⟩
  · tauto
  · field_simp
    ring

theorem rule47_source_fractional_real : rule47_source.HoldsF .real := rule47_source_linear .real

theorem rule47_source_fractional_complex : rule47_source.HoldsF .complex := rule47_source_linear .complex

theorem rule73_source_linear (L : Laws I P) (S : ScaleLaws I P) (h2 : I.lt 0 2) :
    AntiderivRecHoldsF I P "x" rule73_source.conditions rule73_source.body rule73_source.result rule73_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule73_source, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  have e1 : 2 * a + -1 * b + b * I.fn .cosh (2 * c + 2 * d * x) = 2 * (a + b * I.fn .sinh (c + d * x) ^ 2) := by
    rw [cosh_double L (u := c + d * x) (by ring)]
    ring
  rw [e1]
  obtain ⟨Hm, -, Hn⟩ := hF
  have h3 := S.scale 2 _ n (.inr h2) two_ne_zero Hn
  obtain ⟨h4, h5⟩ := L.alg.mul_base 2 _ n (.inr h2) h3 Hn
  have h6 := L.alg.ne_zero _ _ h4
  rw [h5]
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨Hm, L.cosh_defined _, h3⟩
  · exact ⟨h4, h6⟩
  · field_simp

theorem rule73_source_fractional_real : rule73_source.HoldsF .real := rule73_source_linear .real .real (show (0 : ℝ) < 2 by norm_num)

theorem rule73_source_fractional_complex : rule73_source.HoldsF .complex := rule73_source_linear .complex .complex
  (show (0 : ℂ).im = 0 ∧ (2 : ℂ).im = 0 ∧ (0 : ℂ).re < (2 : ℂ).re by simp)

theorem rule74_source_linear (L : Laws I P) (S : ScaleLaws I P) (h2 : I.lt 0 2) :
    AntiderivRecHoldsF I P "x" rule74_source.conditions rule74_source.body rule74_source.result rule74_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule74_source, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  have e1 : 2 * a + b + b * I.fn .cosh (2 * c + 2 * d * x) = 2 * (a + b * I.fn .cosh (c + d * x) ^ 2) := by
    rw [cosh_double L (u := c + d * x) (by ring), L.fn.hsq]
    ring
  rw [e1]
  obtain ⟨Hm, -, Hn⟩ := hF
  have h3 := S.scale 2 _ n (.inr h2) two_ne_zero Hn
  obtain ⟨h4, h5⟩ := L.alg.mul_base 2 _ n (.inr h2) h3 Hn
  have h6 := L.alg.ne_zero _ _ h4
  rw [h5]
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨Hm, L.cosh_defined _, h3⟩
  · exact ⟨h4, h6⟩
  · field_simp

theorem rule74_source_fractional_real : rule74_source.HoldsF .real := rule74_source_linear .real .real (show (0 : ℝ) < 2 by norm_num)

theorem rule74_source_fractional_complex : rule74_source.HoldsF .complex := rule74_source_linear .complex .complex
  (show (0 : ℂ).im = 0 ∧ (2 : ℂ).im = 0 ∧ (0 : ℂ).re < (2 : ℂ).re by simp)

theorem rule76_source_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule76_source.conditions rule76_source.body rule76_source.result rule76_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule76_source, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
  obtain ⟨⟨Hm, h1⟩, h2⟩ := hF
  have nz := L.fn.sech_ne _ h1.1
  have e1 : b + -1 * c + (b + c) * I.fn .cosh (2 * d + 2 * e * x) =
      2 * (I.fn .cosh (d + e * x) ^ 2 * (b + c * I.fn .tanh (d + e * x) ^ 2)) := by
    rw [cosh_double L (u := d + e * x) (by ring)]
    simp only [L.fn.sech_eq, L.fn.csch_eq, L.fn.tanh_eq, L.fn.coth_eq]
    field_simp
    have hr := L.fn.hsq (d + e * x)
    ring_nf
    simp only [hr]
    ring
  have h3 := h2.2
  rw [e1]
  refine ⟨?_, ?_⟩
  · have h4 := L.cosh_defined (2 * d + 2 * e * x)
    exact ⟨Hm, h4, mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero 2 nz) h3)⟩
  · generalize b + c * I.fn .tanh (d + e * x) ^ 2 = Q at *
    rw [L.fn.sech_eq]
    field_simp

theorem rule76_source_fractional_real : rule76_source.HoldsF .real := rule76_source_linear .real

theorem rule76_source_fractional_complex : rule76_source.HoldsF .complex := rule76_source_linear .complex

theorem rule77_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule77.conditions rule77.body rule77.result rule77.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule77, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
  obtain ⟨⟨Hm, h1⟩, h2⟩ := hF
  have nz := L.fn.sech_ne _ h1.1
  have e1 : 2 * a + b + -1 * c + (b + c) * I.fn .cosh (2 * d + 2 * e * x) =
      2 * (I.fn .cosh (d + e * x) ^ 2 * (b + a * I.fn .sech (d + e * x) ^ 2 + c * I.fn .tanh (d + e * x) ^ 2)) := by
    rw [cosh_double L (u := d + e * x) (by ring)]
    simp only [L.fn.sech_eq, L.fn.csch_eq, L.fn.tanh_eq, L.fn.coth_eq]
    field_simp
    have hr := L.fn.hsq (d + e * x)
    ring_nf
    simp only [hr]
    ring
  have h3 := h2.2
  rw [e1]
  refine ⟨?_, ?_⟩
  · have h4 := L.cosh_defined (2 * d + 2 * e * x)
    exact ⟨Hm, h4, mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero 2 nz) h3)⟩
  · generalize b + a * I.fn .sech (d + e * x) ^ 2 + c * I.fn .tanh (d + e * x) ^ 2 = Q at *
    rw [L.fn.sech_eq]
    field_simp

theorem rule77_fractional_real : rule77.HoldsF .real := rule77_linear .real

theorem rule77_fractional_complex : rule77.HoldsF .complex := rule77_linear .complex

theorem rule78_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule78.conditions rule78.body rule78.result rule78.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule78, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
  obtain ⟨⟨Hm, h1⟩, h2⟩ := hF
  have nz := L.fn.csch_ne _ h1.1
  have e1 : b + -1 * c + (b + c) * I.fn .cosh (2 * d + 2 * e * x) =
      2 * (I.fn .sinh (d + e * x) ^ 2 * (c + b * I.fn .coth (d + e * x) ^ 2)) := by
    rw [cosh_double L (u := d + e * x) (by ring)]
    simp only [L.fn.sech_eq, L.fn.csch_eq, L.fn.tanh_eq, L.fn.coth_eq]
    field_simp
    have hr := L.fn.hsq (d + e * x)
    ring_nf
    simp only [hr]
    ring
  have h3 := h2.2
  rw [e1]
  refine ⟨?_, ?_⟩
  · have h4 := L.cosh_defined (2 * d + 2 * e * x)
    exact ⟨Hm, h4, mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero 2 nz) h3)⟩
  · generalize c + b * I.fn .coth (d + e * x) ^ 2 = Q at *
    rw [L.fn.csch_eq]
    field_simp

theorem rule78_fractional_real : rule78.HoldsF .real := rule78_linear .real

theorem rule78_fractional_complex : rule78.HoldsF .complex := rule78_linear .complex

theorem rule79_source_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule79_source.conditions rule79_source.body rule79_source.result rule79_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule79_source, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
  obtain ⟨⟨Hm, h1⟩, h2⟩ := hF
  have nz := L.fn.csch_ne _ h1.1
  have e1 : 2 * a + b + -1 * c + (b + c) * I.fn .cosh (2 * d + 2 * e * x) =
      2 * (I.fn .sinh (d + e * x) ^ 2 * (c + b * I.fn .coth (d + e * x) ^ 2 + a * I.fn .csch (d + e * x) ^ 2)) := by
    rw [cosh_double L (u := d + e * x) (by ring)]
    simp only [L.fn.sech_eq, L.fn.csch_eq, L.fn.tanh_eq, L.fn.coth_eq]
    field_simp
    have hr := L.fn.hsq (d + e * x)
    ring_nf
    simp only [hr]
    ring
  have h3 := h2.2
  rw [e1]
  refine ⟨?_, ?_⟩
  · have h4 := L.cosh_defined (2 * d + 2 * e * x)
    exact ⟨Hm, h4, mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero 2 nz) h3)⟩
  · generalize c + b * I.fn .coth (d + e * x) ^ 2 + a * I.fn .csch (d + e * x) ^ 2 = Q at *
    rw [L.fn.csch_eq]
    field_simp

theorem rule79_source_fractional_real : rule79_source.HoldsF .real := rule79_source_linear .real

theorem rule79_source_fractional_complex : rule79_source.HoldsF .complex := rule79_source_linear .complex

theorem rule88_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule88.conditions rule88.body rule88.result rule88.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule88, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hbd, hb, ⟨hd, -⟩, hw⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have n1 := L.fn.sech_ne _ h1
  have n2 := L.fn.sech_ne _ h2
  have d1 := L.fn.tanh_of _ n1
  have d2 := L.fn.tanh_of _ n2
  have hs : d = b ∨ d = -b := by
    have : (d - b) * (d + b) = 0 := by linear_combination -hbd.2
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by linear_combination h)
    · exact .inr (by linear_combination h)
  have w1 := L.fn.csch_of _ hw
  rcases hs with rfl | rfl
  · have e1 := sinh_diff L (u := c + d * x) (v := a + d * x) (w := (d * c + -1 * a * d) * d⁻¹)
      (by field_simp; ring)
    refine ⟨by tauto, by tauto, ?_⟩
    simp only [L.fn.csch_eq, L.fn.sech_eq, L.fn.tanh_eq, L.fn.coth_eq]
    rw [e1] at hw ⊢
    generalize I.fn .sinh (a + d * x) = SA at *
    generalize I.fn .cosh (a + d * x) = CA at *
    generalize I.fn .sinh (c + d * x) = SC at *
    generalize I.fn .cosh (c + d * x) = CC at *
    field_simp
    ring
  · have e0 := (hyperbolic_neg L (c + -b * x)).1
    have e0' := (hyperbolic_neg L (c + -b * x)).2
    have e1 := sinh_diff L (u := a + b * x) (v := -(c + -b * x)) (w := (b * c + -1 * a * -b) * b⁻¹)
      (by field_simp; ring)
    have e2 := (hyperbolic_neg L ((b * c + -1 * a * -b) * b⁻¹)).1
    rw [show -((b * c + -1 * a * -b) * b⁻¹) = (b * c + -1 * a * -b) * (-b)⁻¹ by rw [inv_neg]; ring] at e2
    have w2 := L.fn.csch_of _ (show I.fn .sinh ((b * c + -1 * a * -b) * b⁻¹) ≠ 0 from
      fun h => hw (by rw [e2, h, neg_zero]))
    refine ⟨by tauto, by tauto, ?_⟩
    simp only [L.fn.csch_eq, L.fn.sech_eq, L.fn.tanh_eq, L.fn.coth_eq]
    rw [e2, e1, e0, e0'] at hw ⊢
    generalize I.fn .sinh (a + b * x) = SA at *
    generalize I.fn .cosh (a + b * x) = CA at *
    generalize I.fn .sinh (c + -b * x) = SC at *
    generalize I.fn .cosh (c + -b * x) = CC at *
    have hw' : SA * CC + CA * SC ≠ 0 := fun h => hw (by linear_combination -h)
    rw [show SA * CC - CA * -SC = SA * CC + CA * SC by ring]
    field_simp

theorem rule88_fractional_real : rule88.HoldsF .real := rule88_linear .real

theorem rule88_fractional_complex : rule88.HoldsF .complex := rule88_linear .complex

theorem rule89_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule89.conditions rule89.body rule89.result rule89.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule89, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hbd, hb, ⟨hd, -⟩, hw⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have n1 := L.fn.csch_ne _ h1
  have n2 := L.fn.csch_ne _ h2
  have d1 := L.fn.coth_of _ n1
  have d2 := L.fn.coth_of _ n2
  have hs : d = b ∨ d = -b := by
    have : (d - b) * (d + b) = 0 := by linear_combination -hbd.2
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by linear_combination h)
    · exact .inr (by linear_combination h)
  have w1 := L.fn.csch_of _ hw
  rcases hs with rfl | rfl
  · have e1 := sinh_diff L (u := c + d * x) (v := a + d * x) (w := (d * c + -1 * a * d) * d⁻¹)
      (by field_simp; ring)
    refine ⟨by tauto, by tauto, ?_⟩
    simp only [L.fn.csch_eq, L.fn.sech_eq, L.fn.tanh_eq, L.fn.coth_eq]
    rw [e1] at hw ⊢
    generalize I.fn .sinh (a + d * x) = SA at *
    generalize I.fn .cosh (a + d * x) = CA at *
    generalize I.fn .sinh (c + d * x) = SC at *
    generalize I.fn .cosh (c + d * x) = CC at *
    field_simp
    ring
  · have e0 := (hyperbolic_neg L (c + -b * x)).1
    have e0' := (hyperbolic_neg L (c + -b * x)).2
    have e1 := sinh_diff L (u := a + b * x) (v := -(c + -b * x)) (w := (b * c + -1 * a * -b) * b⁻¹)
      (by field_simp; ring)
    have e2 := (hyperbolic_neg L ((b * c + -1 * a * -b) * b⁻¹)).1
    rw [show -((b * c + -1 * a * -b) * b⁻¹) = (b * c + -1 * a * -b) * (-b)⁻¹ by rw [inv_neg]; ring] at e2
    have w2 := L.fn.csch_of _ (show I.fn .sinh ((b * c + -1 * a * -b) * b⁻¹) ≠ 0 from
      fun h => hw (by rw [e2, h, neg_zero]))
    refine ⟨by tauto, by tauto, ?_⟩
    simp only [L.fn.csch_eq, L.fn.sech_eq, L.fn.tanh_eq, L.fn.coth_eq]
    rw [e2, e1, e0, e0'] at hw ⊢
    generalize I.fn .sinh (a + b * x) = SA at *
    generalize I.fn .cosh (a + b * x) = CA at *
    generalize I.fn .sinh (c + -b * x) = SC at *
    generalize I.fn .cosh (c + -b * x) = CC at *
    have hw' : SA * CC + CA * SC ≠ 0 := fun h => hw (by linear_combination -h)
    rw [show SA * CC - CA * -SC = SA * CC + CA * SC by ring]
    field_simp
    ring

theorem rule89_fractional_real : rule89.HoldsF .real := rule89_linear .real

theorem rule89_fractional_complex : rule89.HoldsF .complex := rule89_linear .complex

end

end OSR.Rubi.S6_7_9
