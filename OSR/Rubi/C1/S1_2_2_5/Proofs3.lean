module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_2_5.Stated3
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_5

end OSR.Rubi.S1_2_2_5

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "r" = r, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  exact ⟨⟨H5, H6⟩, H7⟩

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun E _ => rule2_linear (Laws.realWith E)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun E _ => rule2_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_2_2_5
