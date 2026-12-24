module

public import OSR.Rubi.C1.S1_1_1_3.Proofs3
public import OSR.Toolkit.BasePowers

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs for every exponent -/

namespace OSR.Rubi.S1_1_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule58_reduction [CharZero 𝕜] (L : Laws I P) (S : ScaleLaws I P) (U : Unscale I P)
    (Q : OppositeProd I P) :
    AntiderivRecHoldsF I P "x" rule58.conditions rule58.body rule58.result rule58.integrals := by
  refine L.reduction (derivative% rule58) rfl (by decide) fun env hc x hF => ?_
  simp only [rule58, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  obtain ⟨hq1, rfl, hb1, hb2, -⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hm1 : PowerIs P (a * c + b * d * x ^ 2) n (P.pow (a + b * x) n * P.pow (c + d * x) n) :=
      Q.linear L S U hq1 hb1 hb2 H7 H8
  have hp1 := L.shift (v := a * c + b * d * x ^ 2) (e := n) (r := P.pow (a + b * x) n * P.pow
      (c + d * x) n) 1 0 hm1.1 rfl
      (by push_cast; ring) (by rw [hm1.2] <;> simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨hp1.1, H9⟩

theorem rule58_fractional_real : rule58.HoldsF .real := rule58_reduction Laws.real .real .real .real

theorem rule58_fractional_complex : rule58.HoldsF .complex :=
    rule58_reduction Laws.complex .complex .complex .complex

theorem listRule50_reduction [CharZero 𝕜] (L : Laws I P) (S : ScaleLaws I P) (U : Unscale I P)
    (Q : OppositeProd I P) :
    AntiderivRecHoldsF I P "x" listRule50.conditions listRule50.body listRule50.result
        listRule50.integrals := by
  refine L.reduction (derivative% listRule50) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule50, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  obtain ⟨hq1, rfl, hb1, hb2⟩ := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hm1 : PowerIs P (a * c + b * d * x ^ 2) n (P.pow (a + b * x) n * P.pow (c + d * x) n) :=
      Q.linear L S U hq1 hb1 hb2 H2 H3
  have hp1 := L.shift (v := a * c + b * d * x ^ 2) (e := n) (r := P.pow (a + b * x) n * P.pow
      (c + d * x) n) 1 0 hm1.1 rfl
      (by push_cast; ring) (by rw [hm1.2] <;> simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨hp1.1, H4⟩

theorem listRule50_fractional_real : listRule50.HoldsF .real :=
    listRule50_reduction Laws.real .real .real .real

theorem listRule50_fractional_complex : listRule50.HoldsF .complex :=
    listRule50_reduction Laws.complex .complex .complex .complex

end OSR.Rubi.S1_1_1_3
