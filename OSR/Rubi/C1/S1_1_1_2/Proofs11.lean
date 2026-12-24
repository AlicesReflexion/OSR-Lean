module

public import OSR.Rubi.C1.S1_1_1_2.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.1.1.2: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_1_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule12_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals :=
  Mo.conjugate_rule L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
    (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
    (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d"))
      (.pow (.var "x") (.int 2))))
    "m" "m" "m" "k" [] (by decide) (fun _ _ => ⟨rfl, rfl⟩)
    fun env hc x hu hw => by
      have h1 := (hc.get 0 rfl).2.2
      read_values at h1 hu hw ⊢
      linear_combination (-x) * h1

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_holdsF (Laws.realWith E) (.realWith E)⟩

end OSR.Rubi.S1_1_1_2
