module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_1_6.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_6

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_1_1_6

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_1_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨-, hq1, rfl, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hc_1 : (∃ k : ℤ, m = k) ∨ (I.lt 0 (-(b * c) / d) ∧ I.lt 0 c) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · exact hHo1
    · exact hHo2
  have hj1 := L.conj (-(b * c) / d + b * x) (c + d * x) (-(b
      * c) / d) c m hc_1 (by field_simp; ring)
  have hs_1 : -(b * c) / d * c + b * d * x ^ 2 = (-(b * c) / d + b * x) * (c + d
      * x) := by field_simp; ring
  have hp1 : P.powDefined (-(b * c) / d * c + b * d * x ^ 2) m ∧ P.pow (-(b * c) / d * c + b * d
      * x ^ 2) m = P.pow (-(b * c) / d + b * x) m * P.pow (c + d * x) m := by
    rw [hs_1]
    exact ⟨hj1.1.2 ⟨H8, H9⟩, hj1.2 (hj1.1.2 ⟨H8, H9⟩)⟩
  simp only [hp1.2]
  refine ⟨⟨⟨H7, hp1.1⟩, H10⟩, ?_⟩
  ring

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ], fun E _ => rule1_linear (NearLaws.realWith E)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ], fun E _ => rule1_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S1_1_1_6
