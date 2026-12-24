module

public import OSR.Rubi.C1.S1_1_1_2.Stated6
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule2_complexCoefficients.conditions rule2_complexCoefficients.body
      rule2_complexCoefficients.result rule2_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq, hs, hd⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have e1 : a + b * x = b * d⁻¹ * (c + d * x) := by
    field_simp
    linear_combination -hq
  rw [e1] at h1 ⊢
  obtain ⟨h4, h5, h6⟩ := L.scale _ _ m (hs.imp_right And.right) h1
  have p1 := L.shift₂ (e := m + n) 1 1 0 h5 h2 rfl (by push_cast; ring) rfl
  rw [h6, p1.2, zpow_one, zpow_one, zpow_zero]
  exact ⟨p1.1, ⟨hd, h4⟩, by ring⟩

theorem rule2_complexCoefficients_fractional_real : rule2_complexCoefficients.HoldsF .real :=
  rule2_complexCoefficients_linear NearLaws.real

theorem rule2_complexCoefficients_fractional_complex : rule2_complexCoefficients.HoldsF .complex :=
  rule2_complexCoefficients_linear NearLaws.complex

end OSR.Rubi.S1_1_1_2
