module

public import OSR.Rubi.C1.S1_2_3_6.Stated
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.2.3.6: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_2_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule8_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals :=
  L.monomial_rule' "d" "m" [("n2", .app2 .mul (.int 2) (.var "n")),
      ("q", .app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
      ("r", .app2 .mul (.app2 .mul (.int 3) (.var "n")) (.pow (.int 2) (.int (-1)))),
      ("s", .app2 .mul (.int 2) (.var "n"))] (by decide)
      (.of_multiple L "q" (by decide) fun env hc => ⟨1, by
      have h1 := (hc.get 5 rfl).2.2
      have h2 := (hc.get 1 rfl).2.2
      read_values at h1 h2
      rw [h2]
      push_cast
      linear_combination h1 / 2⟩)

theorem rule8_fractional_real : rule8.HoldsF .real :=
  rule8_holdsF Laws.real

theorem rule8_fractional_complex : rule8.HoldsF .complex :=
  rule8_holdsF Laws.complex

end OSR.Rubi.S1_2_3_6
