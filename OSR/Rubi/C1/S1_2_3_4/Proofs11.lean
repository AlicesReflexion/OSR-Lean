module

public import OSR.Rubi.C1.S1_2_3_4.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.2.3.4: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_2_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule13_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals :=
  L.monomial_rule "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_ratio L "n" (by decide))

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    rule13_holdsF (Laws.realWith E)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    rule13_holdsF (Laws.complexWith E)⟩

theorem rule14_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals :=
  L.monomial_rule "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_ratio L "n" (by decide))

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ =>
    rule14_holdsF (Laws.realWith E)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads], fun E _ =>
    rule14_holdsF (Laws.complexWith E)⟩

theorem rule83_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule83.conditions rule83.body rule83.result rule83.integrals :=
  L.monomial_rule "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem rule83_v2fractional_real : CRule.HoldsFX rule83.heads rule83 .real :=
  ⟨by simp [Supported, rule83.heads], fun E _ =>
    rule83_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule83_v2fractional_complex : CRule.HoldsFX rule83.heads rule83 .complex :=
  ⟨by simp [Supported, rule83.heads], fun E _ =>
    rule83_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

theorem rule84_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule84.conditions rule84.body rule84.result rule84.integrals :=
  L.monomial_rule "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem rule84_v2fractional_real : CRule.HoldsFX rule84.heads rule84 .real :=
  ⟨by simp [Supported, rule84.heads], fun E _ =>
    rule84_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule84_v2fractional_complex : CRule.HoldsFX rule84.heads rule84 .complex :=
  ⟨by simp [Supported, rule84.heads], fun E _ =>
    rule84_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

theorem listRule79_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" listRule79.conditions listRule79.body listRule79.result
      listRule79.integrals :=
  L.monomial_rule "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem listRule79_v2fractional_real : CRule.HoldsFX listRule79.heads listRule79 .real :=
  ⟨by simp [Supported, listRule79.heads], fun E _ =>
    listRule79_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem listRule79_v2fractional_complex : CRule.HoldsFX listRule79.heads listRule79 .complex :=
  ⟨by simp [Supported, listRule79.heads], fun E _ =>
    listRule79_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

theorem listRule80_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" listRule80.conditions listRule80.body listRule80.result
      listRule80.integrals :=
  L.monomial_rule "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem listRule80_v2fractional_real : CRule.HoldsFX listRule80.heads listRule80 .real :=
  ⟨by simp [Supported, listRule80.heads], fun E _ =>
    listRule80_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem listRule80_v2fractional_complex : CRule.HoldsFX listRule80.heads listRule80 .complex :=
  ⟨by simp [Supported, listRule80.heads], fun E _ =>
    listRule80_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

theorem rule87_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule87.conditions rule87.body rule87.result rule87.integrals :=
  L.monomial_rule "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem rule87_v2fractional_real : CRule.HoldsFX rule87.heads rule87 .real :=
  ⟨by simp [Supported, rule87.heads], fun E _ =>
    rule87_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule87_v2fractional_complex : CRule.HoldsFX rule87.heads rule87 .complex :=
  ⟨by simp [Supported, rule87.heads], fun E _ =>
    rule87_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

theorem rule88_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (A : AllPowers P) :
    AntiderivRecHoldsF I P "x" rule88.conditions rule88.body rule88.result rule88.integrals :=
  L.monomial_rule "f" "m" "k" [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide)
      (.of_nint L A "n" (by decide))

theorem rule88_v2fractional_real : CRule.HoldsFX rule88.heads rule88 .real :=
  ⟨by simp [Supported, rule88.heads], fun E _ =>
    rule88_holdsF (Laws.realWith E) (AllPowers.realWith E)⟩

theorem rule88_v2fractional_complex : CRule.HoldsFX rule88.heads rule88 .complex :=
  ⟨by simp [Supported, rule88.heads], fun E _ =>
    rule88_holdsF (Laws.complexWith E) (AllPowers.complexWith E)⟩

end OSR.Rubi.S1_2_3_4
