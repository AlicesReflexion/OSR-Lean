module

public import OSR.Rubi.C1.S1_2_1_4.Stated4
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: a reduction of `(a + c x²)^p (d + e x + f x²)^q` -/

namespace OSR.Rubi.S1_2_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.reduction (derivative% rule14) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth, mul_one, one_mul] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f,
    env "q" = q at *
  obtain ⟨ha, hc0, hp⟩ := hc
  obtain ⟨hU, hV⟩ := hF
  have hp' : p + 1 ≠ 0 := fun h => hp (by linear_combination h)
  have u0 := L.pow.ne_zero _ _ hU
  have v0 := L.pow.ne_zero _ _ hV
  have d1 := L.pow.shift_defined _ _ 1 hU
  have e1 := L.pow.pow_add_int _ p 1 u0
  have d2 := L.pow.shift_defined _ _ (-1) hV
  have e2 := L.pow.pow_add_int _ q (-1) v0
  have d3 := L.pow.shift_defined _ _ (-1) d1
  have e3 := L.pow.pow_add_int _ (p + ((1 : ℤ) : 𝕜)) (-1) u0
  simp only [Int.cast_one, Int.cast_neg, zpow_one, zpow_neg] at d1 e1 d2 e2 d3 e3
  have h4 : (-4 : 𝕜) * a * c * (p + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hc0) hp'
  have h5 : (4 : 𝕜) ≠ 0 := by norm_num
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [e3, e1, e2]
  generalize P.pow (a + c * x ^ 2) p = X at *
  generalize P.pow (d + e * x + f * x ^ 2) q = Y at *
  generalize hu : a + c * x ^ 2 = u at *
  generalize hv : d + e * x + f * x ^ 2 = v at *
  field_simp
  subst hu hv
  ring

theorem rule14_fractional_real : rule14.HoldsF .real := rule14_reduction Laws.real

theorem rule14_fractional_complex : rule14.HoldsF .complex := rule14_reduction Laws.complex

end

end OSR.Rubi.S1_2_1_4
