module

public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_7.Stated3
public import OSR.Rubi.C4.S4_7_7.Stated5
public import OSR.Toolkit.BracketMoves
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  ⟨by simp [Supported, rule47.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule50_v2fractional_real : CRule.HoldsFX rule50.heads rule50 .real :=
  ⟨by simp [Supported, rule50.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule50_v2fractional_complex : CRule.HoldsFX rule50.heads rule50 .complex :=
  ⟨by simp [Supported, rule50.heads], fun _ _ => mul_assoc_integral (by decide)⟩

end

end OSR.Rubi.S4_7_7
