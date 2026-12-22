module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_6.Stated4
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_6

end OSR.Rubi.S1_2_3_6

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_3_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, -, H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  exact ⟨⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩, rfl⟩

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads, Heads.polyQ], fun E _ => rule14_linear (Laws.realWith E)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads, Heads.polyQ], fun E _ => rule14_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_2_3_6
