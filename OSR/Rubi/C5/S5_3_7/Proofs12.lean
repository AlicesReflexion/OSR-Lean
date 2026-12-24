module

public import OSR.Rubi.C5.S5_3_7.Proofs1
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs for every exponent -/

namespace OSR.Rubi.S5_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule12_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.reduction (derivative% rule12) rfl (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Smooth] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨⟨⟨⟨H1, H2⟩, H3⟩, H4⟩, H5⟩ := hF
  rw [show (c * (a + b * P.pow x n)⁻¹)⁻¹ = a * c⁻¹ + b * P.pow x n * c⁻¹ by
      rw [mul_inv, inv_inv]; ring] at *
  have H6 : c ≠ 0 := left_ne_zero_of_mul H3
  exact ⟨⟨⟨⟨H6, H1, H6⟩, H4⟩, H5⟩, rfl⟩

theorem rule12_fractional_complex : rule12.HoldsF .complex := rule12_reduction Laws.complex

end OSR.Rubi.S5_3_7
