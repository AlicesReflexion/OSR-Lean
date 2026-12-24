module

public import OSR.Rubi.C5.S5_3_2.Proofs
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.2: proofs for every exponent -/

namespace OSR.Rubi.S5_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
      Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have h0 := L.pow.ne_zero _ _ H5
  have e : (P.pow x (-(k2 : 𝕜)) * c⁻¹)⁻¹ = c * P.pow x k2 := by
    rw [show -(k2 : 𝕜) = ((-k2 : ℤ) : 𝕜) by
        push_cast; rfl, L.pow.pow_int, L.pow.pow_int, zpow_neg, mul_inv, inv_inv, inv_inv, mul_comm]
  first | rw [e] | rw [neg_one_mul, e] | simp only [e]
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  simp only [hp1.2, and_true] at H6 H7 ⊢
  have hn1 : a + I.arctan (c * x ^ k2) * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H7)
      (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.arctan (c * x ^ k2)) (e := (k1 : 𝕜)) (r := (a + I.arctan
      (c * x ^ k2) * b) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * I.arctan (c * x ^ k2) = (a + I.arctan (c * x ^ k2) * b) by ring, ])
  have h9 : P.powDefined x (-(k2 : 𝕜)) := by simpa using L.pow.int_defined x (-k2) h0
  exact ⟨H4, ⟨⟨⟨h9, H3⟩, mul_ne_zero (L.alg.ne_zero _ _ h9) (inv_ne_zero H3)⟩, H6⟩, H7⟩

theorem rule15_fractional_complex : rule15.HoldsF .complex := rule15_reduction Laws.complex

end OSR.Rubi.S5_3_2
