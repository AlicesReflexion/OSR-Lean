module

public import OSR.Rubi.C1.S1_2_3_2.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.2.3.2: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_2_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule7_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule7.conditions listRule7.body listRule7.result
      listRule7.integrals :=
  L.monomial_rule "d" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_ratio L "n" (by decide))

theorem listRule7_v2fractional_real : CRule.HoldsFX listRule7.heads listRule7 .real :=
  ⟨by simp [Supported, listRule7.heads], fun E _ =>
    listRule7_holdsF (Laws.realWith E)⟩

theorem listRule7_v2fractional_complex : CRule.HoldsFX listRule7.heads listRule7 .complex :=
  ⟨by simp [Supported, listRule7.heads], fun E _ =>
    listRule7_holdsF (Laws.complexWith E)⟩

theorem rule9_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals :=
  L.monomial_rule "d" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_ratio L "n" (by decide))

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_holdsF (Laws.realWith E)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_holdsF (Laws.complexWith E)⟩

theorem rule31_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals :=
  L.monomial_rule "d" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads], fun E _ =>
    rule31_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads], fun E _ =>
    rule31_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

theorem rule33_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals :=
  L.monomial_rule "d" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun E _ =>
    rule33_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads], fun E _ =>
    rule33_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

end OSR.Rubi.S1_2_3_2
