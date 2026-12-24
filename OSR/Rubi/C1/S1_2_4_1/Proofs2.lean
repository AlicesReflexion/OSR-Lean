module

public import OSR.Rubi.C1.S1_2_4_1.Proofs

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.1: proofs for every exponent -/

namespace OSR.Rubi.S1_2_4_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule1.conditions listRule1.body listRule1.result
        listRule1.integrals := by
  refine L.reduction (derivative% listRule1) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Smooth] at hc hF ⊢
  generalize env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r,
      env "p" = p at *
  obtain ⟨rfl, rfl⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := (a + b + c) * P.pow x r) (e := p) (r := P.pow
      (a * P.pow x r + b * P.pow x r + c * P.pow x r) p) 1 0 H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H1, hp1.1⟩

theorem listRule1_fractional_real : listRule1.HoldsF .real := listRule1_reduction Laws.real

theorem listRule1_fractional_complex : listRule1.HoldsF .complex := listRule1_reduction Laws.complex

end OSR.Rubi.S1_2_4_1
