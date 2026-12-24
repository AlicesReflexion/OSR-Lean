module

public import OSR.Rubi.C1.S1_1_4_3.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.1.4.3: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_1_4_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule2_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals :=
  L.monomial_rule "e" "m" "k1" [] (by decide) (by decide) (.of_ratio L "n" (by decide))

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ =>
    rule2_holdsF (Laws.realWith E)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads], fun E _ =>
    rule2_holdsF (Laws.complexWith E)⟩

end OSR.Rubi.S1_1_4_3
