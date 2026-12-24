module

public import OSR.Rubi.C1.S1_1_2_3.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.1.2.3: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_1_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule10_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals :=
  Mo.conjugate_rule L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
    (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
    (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d"))
      (.pow (.var "x") (.int 4))))
    "p" "p" "p" "k" [] (by decide) (fun _ _ => ⟨rfl, rfl⟩)
    fun env hc x hu hw => by
      have h1 := (hc.get 0 rfl).2.2
      read_values at h1 hu hw ⊢
      linear_combination (-x ^ 2) * h1

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_holdsF (Laws.realWith E) (.realWith E)⟩

end OSR.Rubi.S1_1_2_3
