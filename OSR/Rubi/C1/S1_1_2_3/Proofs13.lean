module

public import OSR.Rubi.C1.S1_1_2_3.Proofs1
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs for every exponent -/

namespace OSR.Rubi.S1_1_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule18` with the condition `a ≠ 0`, which is necessary: for `a = 0` the result divides by 0. -/
def rule18_nondegenerate : CRule := {rule18 with
  id := rule18.id ++ "_nondegenerate"
  conditions := rule18.conditions ++ [.ne (.var "a") (.int 0)]}

theorem rule18_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule18_nondegenerate.conditions rule18_nondegenerate.body
        rule18_nondegenerate.result rule18_nondegenerate.integrals := by
  refine L.reduction (derivative% rule18_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18_nondegenerate, rule18, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, hq1, H4⟩ := hc
  have H2 : b ≠ 0 := fun h => H1 (by linear_combination -hq1 - 2 * c * (p + 1) * h)
  have H3 : c ≠ 0 := fun h => H1 (by linear_combination -hq1 - 2 * b * (p + 1) * h)
  have hn1 : (-1) * 2 * b * c ≠ 0 := by
    rw [show (-1) * 2 * b * c = (-2) * b * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)
  obtain rfl : p = (-(a * d) + 3 * b * c) / ((-1) * 2 * b * c) := (eq_div_iff (hn1)).2
      (by linear_combination hq1)
  have hp1 := L.shift (v := a + b * x ^ 2) (e := (-(a * d) + 3 * b * c) / ((-1) * 2 * b * c) + 1)
      (r := P.pow (a + b * x ^ 2) ((-(a * d) + 3 * b * c) / ((-1) * 2 * b * c)) *
      (a + b * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := (-(a * d) + 3 * b * c) /
      ((-1) * 2 * b * c) + 1 + -1) (r := P.pow (a + b * x ^ 2) ((-(a * d) + 3 * b * c) /
      ((-1) * 2 * b * c))) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, H4⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2) ((-(a * d) + 3 * b * c) / ((-1) * 2 * b * c)) = X1 at *
  field_simp
  ring

theorem rule18_nondegenerate_fractional_real : rule18_nondegenerate.HoldsF .real :=
    (rule18_nondegenerate_reduction Laws.real).noIntegrals

theorem rule18_nondegenerate_fractional_complex : rule18_nondegenerate.HoldsF .complex :=
    (rule18_nondegenerate_reduction Laws.complex).noIntegrals

end OSR.Rubi.S1_1_2_3
