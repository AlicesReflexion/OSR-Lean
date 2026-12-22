module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C2.S2_1.Stated4
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_1

end OSR.Rubi.S2_1

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S2_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule11_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule11.conditions listRule11.body listRule11.result listRule11.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule11, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "F" = F, env "g" = g, env "v0" = v0,
      env "v1" = v1, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  exact ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩

theorem listRule11_v2fractional_real : CRule.HoldsFX listRule11.heads listRule11 .real :=
  ⟨by simp [Supported, listRule11.heads], fun E _ => listRule11_linear (Laws.realWith E)⟩

theorem listRule11_v2fractional_complex : CRule.HoldsFX listRule11.heads listRule11 .complex :=
  ⟨by simp [Supported, listRule11.heads], fun E _ => listRule11_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S2_1
