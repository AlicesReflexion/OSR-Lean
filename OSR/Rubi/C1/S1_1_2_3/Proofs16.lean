module

public import OSR.Rubi.C1.S1_1_2_3.Stated8
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule3_complexCoefficients.conditions rule3_complexCoefficients.body
      rule3_complexCoefficients.result rule3_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨hq, hs, hd⟩ := hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF
  have e1 : a + b * P.pow x n = b * d⁻¹ * (c + d * P.pow x n) := by
    field_simp
    linear_combination -hq
  rw [e1] at h1 ⊢
  obtain ⟨h4, h5, h6⟩ := L.scale _ _ p (hs.imp_right And.right) h1
  have p1 := L.shift₂ (e := p + q) 1 1 0 h5 h2.2 rfl (by push_cast; ring) rfl
  rw [h6, p1.2, zpow_one, zpow_one, zpow_zero]
  exact ⟨⟨h0, p1.1⟩, ⟨hd, h4⟩, by ring⟩

theorem rule3_complexCoefficients_fractional_real : rule3_complexCoefficients.HoldsF .real :=
  rule3_complexCoefficients_linear NearLaws.real

theorem rule3_complexCoefficients_fractional_complex : rule3_complexCoefficients.HoldsF .complex :=
  rule3_complexCoefficients_linear NearLaws.complex

theorem rule48_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule48_complexCoefficients.conditions rule48_complexCoefficients.body rule48_complexCoefficients.result rule48_complexCoefficients.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule48_complexCoefficients, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H5, H6, H7⟩ := hF
  have hr1 : a + b * x ^ 2 ≠ 0 := L.radicand_pow (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hn1 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne H5 hr1)) (H7)
  refine ⟨⟨⟨⟨H5, H6⟩, hn1⟩, ⟨H5, H6⟩, hn1⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne H5 hr1)
  have hs1 := L.root_sq _ H5
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize I.root (c + d * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rule48_complexCoefficients_fractional_real : rule48_complexCoefficients.HoldsF .real := rule48_complexCoefficients_linear NearLaws.real

theorem rule48_complexCoefficients_fractional_complex : rule48_complexCoefficients.HoldsF .complex := rule48_complexCoefficients_linear NearLaws.complex

end OSR.Rubi.S1_1_2_3
