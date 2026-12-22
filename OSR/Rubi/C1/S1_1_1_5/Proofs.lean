module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_1_5.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule5_v2fractional_real : CRule.HoldsFX listRule5.heads listRule5 .real :=
  ⟨by simp [Supported, listRule5.heads, Heads.polyQ, Heads.exponent], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule5_v2fractional_complex : CRule.HoldsFX listRule5.heads listRule5 .complex :=
  ⟨by simp [Supported, listRule5.heads, Heads.polyQ, Heads.exponent], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_1_1_5

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_1_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨-, ⟨k1, hi1⟩, -, H1, H2, H3⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H5 (by ring)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp1 := L.half_pow (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) H5
      (by push_cast; ring) (by rw [hb1])
  have hp2 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H5))⟩, ⟨H4, hp2.1⟩, H6⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H5))
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hs1 := L.root_sq _ hr1
  generalize I.root (c + d * x) 2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize I.ext.fn "Px" [x] = X3 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : (-(d * x) + X1 ^ 2) + d * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ], fun E _ => rule4_linear (Laws.realWith E)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ], fun E _ => rule4_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_1_1_5
