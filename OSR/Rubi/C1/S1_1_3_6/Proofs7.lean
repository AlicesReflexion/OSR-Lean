module

public import OSR.Rubi.C1.S1_1_3_6.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.1.3.6: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_1_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule8_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals :=
  L.monomial_rule "g" "m" "k" [] (by decide) (by decide) (.of_ratio L "n" (by decide))

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ =>
    rule8_holdsF (Laws.realWith E)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads], fun E _ =>
    rule8_holdsF (Laws.complexWith E)⟩

theorem rule25_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals :=
  L.monomial_rule "g" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ =>
    rule25_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads], fun E _ =>
    rule25_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

end OSR.Rubi.S1_1_3_6
