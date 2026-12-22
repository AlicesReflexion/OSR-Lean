module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C8.S8_1.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S8_1

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule68_v2fractional_real : CRule.HoldsFX rule68.heads rule68 .real :=
  ⟨by simp [Supported, rule68.heads], fun E _ =>
    antiderivSubstHoldsF_linear (PowerCalc.realWith E) "d" "e" rfl rfl (List.mem_of_getElem? (i := 4) rfl)⟩

theorem rule68_v2fractional_complex : CRule.HoldsFX rule68.heads rule68 .complex :=
  ⟨by simp [Supported, rule68.heads], fun E _ =>
    antiderivSubstHoldsF_linear (PowerCalc.complexWith E) "d" "e" rfl rfl (List.mem_of_getElem? (i := 4) rfl)⟩

end

end OSR.Rubi.S8_1
