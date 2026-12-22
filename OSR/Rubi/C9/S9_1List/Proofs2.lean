module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C9.S9_1List.Stated2
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 9.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S9_1List

end OSR.Rubi.S9_1List

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S9_1List

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule12_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule12.conditions listRule12.body listRule12.result listRule12.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule12, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a at *
  have H1 := hc
  exact hF

theorem listRule12_v2fractional_real : CRule.HoldsFX listRule12.heads listRule12 .real :=
  ⟨by simp [Supported, listRule12.heads], fun E _ => listRule12_linear (Laws.realWith E)⟩

theorem listRule12_v2fractional_complex : CRule.HoldsFX listRule12.heads listRule12 .complex :=
  ⟨by simp [Supported, listRule12.heads], fun E _ => listRule12_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S9_1List
