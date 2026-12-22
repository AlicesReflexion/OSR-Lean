module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_3_3List.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_3_3List

end OSR.Rubi.S1_3_3List

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_3_3List

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule46_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" listRule46.conditions listRule46.body listRule46.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [listRule46, Conds, CondVal, Dom, val, evalF, DefinedF, evalArgsF, DefinedArgsF,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero]
    at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "nn" = nn, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, -, -, -, H5, H6, H7, H8, H9, H10⟩ := hc
  have hn1 : -d ≠ 0 := fun h => H6 (by linear_combination -h)
  have hd : ∀ᶠ y in 𝓝 x, P.powDefined y n := hN.mono fun y hy => by
    obtain ⟨⟨H, _⟩, _⟩ := hy
    exact H
  have hp := hd.self_of_nhds
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds,
      L.eventually_ne_zero_pow (c) (b := -d) hn1 H7 hp] with y hy h
  exact ⟨hy, fun h0 => h (by linear_combination h0)⟩

theorem listRule46_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" listRule46.conditions (away listRule46.body listRule46.excluded) listRule46.result listRule46.integrals := by
  refine L.linear_near listRule46.excluded (by decide) fun env hc x hN => ?_
  simp only [listRule46, Away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "nn" = nn, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, -, -, -, H5, H6, H7, H8, H9, H10⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H11, H12⟩, H13, H16⟩, _, Hx⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2]
  have hn1 : P.pow x n * d + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hn3 : -(P.pow x n * d) + c ≠ 0 := fun h => Hx (by linear_combination h)
  have hn4 : c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2 = (-(P.pow x n * d) + c) * (P.pow x n
        * d + c) by ring]
    exact mul_ne_zero (hn3) (hn1)
  have hp2 := L.int_pow (v := c + d * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n
      * d + c) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show c + d * P.pow x n = (P.pow x n * d + c) by ring, ])
  have hn2 : c * (c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * d * P.pow x n * (c ^ 2 + -1
      * d ^ 2 * P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c * (c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * d * P.pow x n * (c ^ 2 + -1
        * d ^ 2 * P.pow x n ^ 2)⁻¹ = (1) / ((P.pow x n
        * d + c)) by (rw [one_div]; refine eq_inv_of_mul_eq_one_left ?_; generalize eD : c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2 = D at *; field_simp; linear_combination eD)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hp3 := L.int_pow (v := c * (c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * d * P.pow x n
      * (c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2)⁻¹) (e := -1 * (k1 : 𝕜)) (r := (P.pow x n
      * d + c) ^ k1) (-k1) (hn2)
      (by push_cast; ring) (by
      rw [show c * (c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * d * P.pow x n * (c ^ 2 + -1
          * d ^ 2 * P.pow x n ^ 2)⁻¹ = (P.pow x n
          * d + c) ^ (-1 : ℤ) by (rw [zpow_neg_one]; refine eq_inv_of_mul_eq_one_left ?_; generalize eD : c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2 = D at *; field_simp; linear_combination eD), ← zpow_mul (P.pow x n * d + c), show (-1 : ℤ) * (-k1) = k1 by ring])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨⟨H13, H16⟩, ⟨⟨hp1.1, hn4⟩, H11, hp1.1, hn4⟩, hp3.1⟩, ?_⟩
  ring

theorem listRule46_v2fractional_real : CRule.HoldsFX listRule46.heads listRule46 .real :=
  ⟨by simp [Supported, listRule46.heads], fun E _ => ⟨listRule46_isolated (NearLaws.realWith E),
      listRule46_linear (NearLaws.realWith E)⟩⟩

theorem listRule46_v2fractional_complex : CRule.HoldsFX listRule46.heads listRule46 .complex :=
  ⟨by simp [Supported, listRule46.heads], fun E _ => ⟨listRule46_isolated (NearLaws.complexWith E),
      listRule46_linear (NearLaws.complexWith E)⟩⟩

end

end OSR.Rubi.S1_3_3List
