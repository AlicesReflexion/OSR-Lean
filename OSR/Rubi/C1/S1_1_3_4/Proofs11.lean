module

public import OSR.Rubi.C1.S1_1_3_4.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.1.3.4: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_1_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule7_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals :=
  L.monomial_rule "e" "m" "k" [] (by decide) (by decide) (.of_ratio L "n" (by decide))

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ =>
    rule7_holdsF (Laws.realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ =>
    rule7_holdsF (Laws.complexWith E)⟩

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

theorem rule64_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule64.conditions rule64.body rule64.result rule64.integrals :=
  L.monomial_rule "e" "m" "k" [] (by decide) (by decide) (.of_nint L A "n" (by decide))

theorem rule64_v2fractional_real : CRule.HoldsFX rule64.heads rule64 .real :=
  ⟨by simp [Supported, rule64.heads], fun E _ =>
    rule64_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule64_v2fractional_complex : CRule.HoldsFX rule64.heads rule64 .complex :=
  ⟨by simp [Supported, rule64.heads], fun E _ =>
    rule64_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

end OSR.Rubi.S1_1_3_4
