module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_4.Stated2
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_4

end OSR.Rubi.S1_2_3_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule94_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule94.conditions rule94.body rule94.result rule94.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule94, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, -, -, -, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  exact ⟨⟨⟨H9, H10, H11⟩, H12, H13⟩, rfl⟩

theorem rule94_v2fractional_real : CRule.HoldsFX rule94.heads rule94 .real :=
  ⟨by simp [Supported, rule94.heads], fun E _ => rule94_linear (Laws.realWith E)⟩

theorem rule94_v2fractional_complex : CRule.HoldsFX rule94.heads rule94 .complex :=
  ⟨by simp [Supported, rule94.heads], fun E _ => rule94_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_2_3_4
