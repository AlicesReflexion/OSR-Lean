module

public import OSR.Rubi.C6.S6_1_12.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 6.1.12: rules with a locally constant factor
-/

namespace OSR.Rubi.S6_1_12

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule25_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals :=
  L.monomial_rule "e" "m" "k" [] (by decide) (by decide) (.of_ratio L "n" (by decide))

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ =>
    rule25_holdsF (Laws.realWith E)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads], fun E _ =>
    rule25_holdsF (Laws.complexWith E)⟩

theorem rule26_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals :=
  L.monomial_rule "e" "m" "k" [] (by decide) (by decide) (.of_ratio L "n" (by decide))

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads], fun E _ =>
    rule26_holdsF (Laws.realWith E)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads], fun E _ =>
    rule26_holdsF (Laws.complexWith E)⟩

theorem rule57_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule57.conditions rule57.body rule57.result rule57.integrals :=
  L.monomial_rule "e" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rule57_v2fractional_real : CRule.HoldsFX rule57.heads rule57 .real :=
  ⟨by simp [Supported, rule57.heads], fun E _ =>
    rule57_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex :=
  ⟨by simp [Supported, rule57.heads], fun E _ =>
    rule57_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

theorem rule58_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule58.conditions rule58.body rule58.result rule58.integrals :=
  L.monomial_rule "e" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rule58_v2fractional_real : CRule.HoldsFX rule58.heads rule58 .real :=
  ⟨by simp [Supported, rule58.heads], fun E _ =>
    rule58_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex :=
  ⟨by simp [Supported, rule58.heads], fun E _ =>
    rule58_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

theorem rule61_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule61.conditions rule61.body rule61.result rule61.integrals :=
  L.monomial_rule "e" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rule61_v2fractional_real : CRule.HoldsFX rule61.heads rule61 .real :=
  ⟨by simp [Supported, rule61.heads], fun E _ =>
    rule61_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule61_v2fractional_complex : CRule.HoldsFX rule61.heads rule61 .complex :=
  ⟨by simp [Supported, rule61.heads], fun E _ =>
    rule61_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

theorem rule62_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule62.conditions rule62.body rule62.result rule62.integrals :=
  L.monomial_rule "e" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rule62_v2fractional_real : CRule.HoldsFX rule62.heads rule62 .real :=
  ⟨by simp [Supported, rule62.heads], fun E _ =>
    rule62_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule62_v2fractional_complex : CRule.HoldsFX rule62.heads rule62 .complex :=
  ⟨by simp [Supported, rule62.heads], fun E _ =>
    rule62_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

end OSR.Rubi.S6_1_12
