module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_7.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule40_v2fractional_real : CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨by simp [Supported, rule40.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨by simp [Supported, rule40.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_1_3_7

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule48_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule48, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2,
      env "b2" = b2 at *
  obtain ⟨-, hq1, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2]
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(a2 * b1) / b2) ∧ I.lt 0 a2) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · exact hHo1
    · exact hHo2
  have hj1 := L.conj (-(a2 * b1) / b2 + b1 * P.pow x n) (a2 + b2 * P.pow x n) (-(a2
      * b1) / b2) a2 p hc_1 (by field_simp; ring)
  have hs_1 : -(a2 * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2 = (-(a2 * b1) / b2 + b1 * P.pow x n)
      * (a2 + b2 * P.pow x n) := by field_simp; ring
  have hp2 : P.powDefined (-(a2 * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2) p ∧ P.pow (-(a2
      * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2) p = P.pow (-(a2 * b1) / b2 + b1 * P.pow x n) p
      * P.pow (a2 + b2 * P.pow x n) p := by
    rw [hs_1]
    exact ⟨hj1.1.2 ⟨H9, H11⟩, hj1.2 (hj1.1.2 ⟨H9, H11⟩)⟩
  simp only [hp2.2]
  refine ⟨⟨H7, hp1.1, hp2.1⟩, ?_⟩
  ring

theorem rule48_v2fractional_real : CRule.HoldsFX rule48.heads rule48 .real :=
  ⟨by simp [Supported, rule48.heads, Heads.polyQ], fun E _ => rule48_linear (NearLaws.realWith E)⟩

theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex :=
  ⟨by simp [Supported, rule48.heads, Heads.polyQ],
      fun E _ => rule48_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S1_1_3_7
