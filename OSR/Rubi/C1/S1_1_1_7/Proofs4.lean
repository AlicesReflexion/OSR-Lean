module

public import OSR.Rubi.C1.S1_1_1_7.Proofs

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.7: proofs for every exponent -/

namespace OSR.Rubi.S1_1_1_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule9_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.reduction (derivative% rule9) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "A" = A, env "B" = B, env "C" = C,
      env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, ⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow (a + b * x)
      ((k1 : 𝕜) / 2) * (a + b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (a + b * x)
      ((k1 : 𝕜) / 2) * (a + b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : (k1 : 𝕜) + 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 3 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn2 : d * f * h₀ * (2 * ((k1 : 𝕜) / 2) + 3) ≠ 0 := by
    rw [show d * f * h₀ * (2 * ((k1 : 𝕜) / 2) + 3) = d * f * h₀ * ((k1 : 𝕜) + 3) by field_simp]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) (H6)) (hn1)
  have hn3 : I.root (c + d * x) 2 ≠ 0 := fun h => H11 (by
      linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn4 := L.of_root_ne H8 hn3
  have hn5 : c + d * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (e + f * x) 2 ≠ 0 := fun h => H11 (by
      linear_combination (I.root (c + d * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn7 := L.of_root_ne H9 hn6
  have hn8 : e + f * x ≠ 0 := fun h => hn7 (by linear_combination h)
  have hn9 : I.root (g + h₀ * x) 2 ≠ 0 := fun h => H11 (by
      linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2) * h)
  have hn10 := L.of_root_ne H10 hn9
  have hn11 : g + h₀ * x ≠ 0 := fun h => hn10 (by linear_combination h)
  refine ⟨⟨hp2.1, ⟨⟨H8, H9⟩, H10⟩, H11⟩, ⟨⟨⟨⟨⟨⟨H7, H8⟩, H9⟩, H10⟩, hn2⟩, hn2⟩, ⟨fun _ => hn5,
      fun _ => hn8⟩, fun _ => hn11⟩, ?_⟩
  have hx1 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn12 : 2 * ((k1 : 𝕜) / 2) + 3 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
  have hs3 := L.root_sq _ H10
  generalize P.pow (a + b * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : (-(d * x) + X2 ^ 2) + d * x = D2 at *
  generalize eD3 : (-(f * x) + X3 ^ 2) + f * x = D3 at *
  generalize eD4 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D4 at *
  generalize eD5 : 2 * ((k1 : 𝕜) / 2) + 3 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_reduction Laws.real .real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_reduction Laws.complex .complex

end OSR.Rubi.S1_1_1_7
