module

public import OSR.Rubi.C1.S1_1_1_3.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.1.1.3: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_1_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule51_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" listRule51.conditions listRule51.body listRule51.result
      listRule51.integrals :=
  Mo.conjugate_rule L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
    (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
    (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d"))
      (.pow (.var "x") (.int 2))))
    "m" "n" "m" "k" [("n", .var "m")] (by decide) (fun env hc => by
      have h := (hc.get 1 rfl).2.2
      read_values at h
      exact ⟨rfl, by linear_combination h⟩)
    fun env hc x hu hw => by
      have h1 := (hc.get 0 rfl).2.2
      read_values at h1 hu hw ⊢
      linear_combination (-x) * h1

theorem listRule51_v2fractional_real : CRule.HoldsFX listRule51.heads listRule51 .real :=
  ⟨by simp [Supported, listRule51.heads], fun E _ => listRule51_holdsF (Laws.realWith E)
      (.realWith E)⟩

theorem rule59_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule59.conditions rule59.body rule59.result rule59.integrals :=
  Mo.conjugate_rule L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
    (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
    (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d"))
      (.pow (.var "x") (.int 2))))
    "m" "n" "m" "k" [("n", .var "m")] (by decide) (fun env hc => by
      have h := (hc.get 1 rfl).2.2
      read_values at h
      exact ⟨rfl, by linear_combination h⟩)
    fun env hc x hu hw => by
      have h1 := (hc.get 0 rfl).2.2
      read_values at h1 hu hw ⊢
      linear_combination (-x) * h1

theorem rule59_v2fractional_real : CRule.HoldsFX rule59.heads rule59 .real :=
  ⟨by simp [Supported, rule59.heads], fun E _ => rule59_holdsF (Laws.realWith E) (.realWith E)⟩

end OSR.Rubi.S1_1_1_3
