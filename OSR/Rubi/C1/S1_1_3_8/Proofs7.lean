module

public import OSR.Rubi.C1.S1_1_3_8.Stated
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.1.3.8: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_1_3_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule2_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals :=
  L.monomial_rule' "d" "m" [("q", .app2 .mul (.var "n") (.pow (.int 4) (.int (-1)))),
      ("r", .app2 .mul (.app2 .mul (.int 3) (.var "n")) (.pow (.int 4) (.int (-1))))] (by decide)
      (.of_multiple L "q" (by decide) fun env hc => ⟨1, by
      have h1 := (hc.get 0 rfl).2.2
      have h2 := (hc.get 1 rfl).2.2
      read_values at h1 h2
      rw [h2]
      push_cast
      linear_combination h1 / 4⟩)

theorem rule2_fractional_real : rule2.HoldsF .real :=
  rule2_holdsF Laws.real

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  rule2_holdsF Laws.complex

end OSR.Rubi.S1_1_3_8
