module

public import OSR.Rubi.C1.S1_1_3_1.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.1.3.1: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule52_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule52.conditions rule52.body rule52.result rule52.integrals :=
  Mo.conjugate_rule L (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n"))))
    (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n"))))
    (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul
      (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))
    "p" "p" "p" "k" [] (by decide) (fun _ _ => ⟨rfl, rfl⟩)
    fun env hc x hu hw => by
      have h1 := (hc.get 0 rfl).2.2
      read_values at h1 hu hw ⊢
      obtain ⟨d, e⟩ := L.pow_double hu
      exact ⟨d, by rw [e]; linear_combination (-P.pow x (env "n")) * h1⟩

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads], fun E _ => rule52_holdsF (Laws.realWith E) (.realWith E)⟩

end OSR.Rubi.S1_1_3_1
