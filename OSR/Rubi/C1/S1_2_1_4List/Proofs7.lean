module

public import OSR.Rubi.C1.S1_2_1_4List.Proofs3

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4List: proofs for every exponent -/

namespace OSR.Rubi.S1_2_1_4List

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule70_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule70.conditions listRule70.body listRule70.result
        listRule70.integrals := by
  refine L.reduction_near (derivative% listRule70) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule70, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
      true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, ⟨k1, hi1⟩, Hge, H4, H5, H6, H7, H8⟩ := hc
  have H9 : 2 * m + 5 ≠ 0 := by
    rcases Hge with h | h
    · exact fun e => O.combination _ _ _ _ 2 0 3 (by decide) h h
        (by push_cast; linear_combination e)
    · rw [h]; norm_num
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (d + e * x)
      ((k1 : 𝕜) / 2) * (d + e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (d + e * x)
      ((k1 : 𝕜) / 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H2 (by linear_combination -1 * h)
  have hn2 : b ^ 2 - 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn3 : a + b * x + c * x ^ 2 ≠ 0 := fun h => E.quadratic a b c x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) hn2
          (by linear_combination 1 * h)
  have hn4 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : g ^ 2 - 4 * f * 0 ≠ 0 := by
    rw [show g ^ 2 - 4 * f * 0 = g ^ 2 by ring]
    exact pow_ne_zero _ H6
  have hn6 : f + g * x ≠ 0 := fun h => E.quadratic f g 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn5
          (by linear_combination 1 * h)
  have hn7 : f + g * x ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root
        (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H12 hn4)) ((L.root_ne H11 hn7))
  refine ⟨⟨H10, ⟨H11, H12⟩, hn8⟩, ⟨⟨⟨⟨⟨hp1.1, H11⟩, H12⟩, mul_ne_zero (H4) (H9)⟩, mul_ne_zero (H4)
      (H9)⟩, fun _ => hn7, fun _ => hn4⟩, ?_⟩
  have hx1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne H12 hn4)
  have hx2 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H11 hn7)
  have hs1 := L.root_sq _ H11
  have hs2 := L.root_sq _ H12
  generalize P.pow (d + e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) - c * x ^ 2 + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(b * x) - c * x ^ 2 + X3 ^ 2) + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : 2 * ((k1 : 𝕜) / 2) + 5 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem listRule70_fractional_real : listRule70.HoldsF .real :=
    listRule70_reduction Laws.real .real .real

theorem listRule70_fractional_complex : listRule70.HoldsF .complex :=
    listRule70_reduction Laws.complex .complex .complex

end OSR.Rubi.S1_2_1_4List
