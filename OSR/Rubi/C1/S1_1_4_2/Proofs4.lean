module

public import OSR.Rubi.C1.S1_1_4_2.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.1.4.2: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_1_4_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule7_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals :=
  L.monomial_rule "c" "m" "k" [] (by decide) (by decide) (.of_ratio L "n" (by decide))

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ =>
    rule7_holdsF (Laws.realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ =>
    rule7_holdsF (Laws.complexWith E)⟩

end OSR.Rubi.S1_1_4_2
