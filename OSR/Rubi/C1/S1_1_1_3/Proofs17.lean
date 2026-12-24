module

public import OSR.Rubi.C1.S1_1_1_3.Stated7
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule58_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule58_complexCoefficients.conditions rule58_complexCoefficients.body
      rule58_complexCoefficients.result rule58_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule58_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  obtain ⟨hq, rfl, ha, hc⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hj := L.conj (a + b * x) (c + d * x) a c n
    (ha.elim Or.inl fun ha => hc.imp_right fun hc => ⟨ha, hc⟩) (by linear_combination x * hq)
  have e : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by linear_combination -x * hq
  rw [e]
  have h := hj.1.2 ⟨H1, H2⟩
  exact ⟨⟨h, H3⟩, by rw [hj.2 h]⟩

theorem rule58_complexCoefficients_fractional_real : rule58_complexCoefficients.HoldsF .real :=
  rule58_complexCoefficients_linear NearLaws.real

theorem rule58_complexCoefficients_fractional_complex : rule58_complexCoefficients.HoldsF .complex :=
  rule58_complexCoefficients_linear NearLaws.complex

/-- Over ℝ, the power of a product is the product of the powers wherever both have a value. -/
theorem real_mul_pow {u v p : ℝ} (hu : PowerExt.real.powDefined u p)
    (hv : PowerExt.real.powDefined v p) : PowerExt.real.powDefined (u * v) p ∧
      PowerExt.real.pow (u * v) p = PowerExt.real.pow u p * PowerExt.real.pow v p := by
  have h : (∃ k : ℤ, p = k) ∨ Interp.real.lt 0 u := hu.elim .inr fun h => .inl h.2
  rcases h with ⟨k, rfl⟩ | h
  · have h0 := mul_ne_zero (PowerCalc.real.ne_zero _ _ hu) (PowerCalc.real.ne_zero _ _ hv)
    exact ⟨PowerCalc.real.int_defined _ k h0, by simp only [PowerCalc.real.pow_int, mul_zpow]⟩
  · have h1 := NearLaws.real.scale_mul u v p (.inr h) (ne_of_gt h) hv
    exact ⟨h1, (NearLaws.real.scale u v p (.inr h) h1).2.2⟩

theorem rule58_realCoefficients_linear : AntiderivRecHoldsF Interp.real PowerExt.real "x"
    rule58_realCoefficients.conditions rule58_realCoefficients.body rule58_realCoefficients.result
    rule58_realCoefficients.integrals := by
  refine NearLaws.real.linear (by decide) fun env hc x hF => ?_
  simp only [rule58_realCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  obtain ⟨hq, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have e : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by linear_combination -x * hq
  rw [e]
  have h := real_mul_pow H1 H2
  exact ⟨⟨h.1, H3⟩, by rw [h.2]⟩

theorem rule58_realCoefficients_fractional_real : rule58_realCoefficients.HoldsF .real :=
  rule58_realCoefficients_linear

theorem listRule50_complexCoefficients_fractional_real : listRule50_complexCoefficients.HoldsF .real :=
  rule58_complexCoefficients_fractional_real

theorem listRule50_complexCoefficients_fractional_complex : listRule50_complexCoefficients.HoldsF .complex :=
  rule58_complexCoefficients_fractional_complex

theorem listRule50_realCoefficients_fractional_real : listRule50_realCoefficients.HoldsF .real :=
  rule58_realCoefficients_fractional_real

end OSR.Rubi.S1_1_1_3
