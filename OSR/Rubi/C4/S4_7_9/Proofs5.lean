module

public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_9.Stated2
public import OSR.Rubi.C4.S4_7_9.Stated3
public import OSR.Rubi.C4.S4_7_9.Stated4
public import OSR.Toolkit.BracketMoves
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_9

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule57_v2fractional_real : CRule.HoldsFX rule57.heads rule57 .real :=
  ⟨by simp [Supported, rule57.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex :=
  ⟨by simp [Supported, rule57.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule58_v2fractional_real : CRule.HoldsFX rule58.heads rule58 .real :=
  ⟨by simp [Supported, rule58.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex :=
  ⟨by simp [Supported, rule58.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule61_v2fractional_real : CRule.HoldsFX rule61.heads rule61 .real :=
  ⟨by simp [Supported, rule61.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule61_v2fractional_complex : CRule.HoldsFX rule61.heads rule61 .complex :=
  ⟨by simp [Supported, rule61.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule94_v2fractional_real : CRule.HoldsFX rule94.heads rule94 .real :=
  ⟨by simp [Supported, rule94.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule94_v2fractional_complex : CRule.HoldsFX rule94.heads rule94 .complex :=
  ⟨by simp [Supported, rule94.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule95_v2fractional_real : CRule.HoldsFX rule95.heads rule95 .real :=
  ⟨by simp [Supported, rule95.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule95_v2fractional_complex : CRule.HoldsFX rule95.heads rule95 .complex :=
  ⟨by simp [Supported, rule95.heads], fun _ _ => mul_assoc_integral (by decide)⟩

end

end OSR.Rubi.S4_7_9
