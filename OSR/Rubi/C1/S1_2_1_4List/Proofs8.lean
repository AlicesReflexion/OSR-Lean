module

public import OSR.Rubi.C1.S1_2_1_4List.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.2.1.4: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_2_1_4List

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule53_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" listRule53.conditions listRule53.body listRule53.result
      listRule53.integrals :=
  Mo.conjugate_rule L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
    (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))
    (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.var "e") (.var "g"))
      (.pow (.var "x") (.int 2))))
    "m" "n" "m" "k" [] (by decide) (fun env hc => by
      have h := (hc.get 0 rfl).2.2
      read_values at h
      exact ⟨rfl, by linear_combination -h⟩)
    fun env hc x hu hw => by
      have h1 := (hc.get 1 rfl).2.2
      read_values at h1 hu hw ⊢
      linear_combination (-x) * h1

theorem listRule53_v2fractional_real : CRule.HoldsFX listRule53.heads listRule53 .real :=
  ⟨by simp [Supported, listRule53.heads], fun E _ => listRule53_holdsF (Laws.realWith E)
      (.realWith E)⟩

theorem listRule54_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" listRule54.conditions listRule54.body listRule54.result
      listRule54.integrals :=
  Mo.conjugate_rule L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
    (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))
    (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.var "e") (.var "g"))
      (.pow (.var "x") (.int 2))))
    "m" "n" "m" "k" [] (by decide) (fun env hc => by
      have h := (hc.get 0 rfl).2.2
      read_values at h
      exact ⟨rfl, by linear_combination -h⟩)
    fun env hc x hu hw => by
      have h1 := (hc.get 1 rfl).2.2
      read_values at h1 hu hw ⊢
      linear_combination (-x) * h1

theorem listRule54_v2fractional_real : CRule.HoldsFX listRule54.heads listRule54 .real :=
  ⟨by simp [Supported, listRule54.heads], fun E _ => listRule54_holdsF (Laws.realWith E)
      (.realWith E)⟩

theorem listRule67_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" listRule67.conditions listRule67.body listRule67.result
      listRule67.integrals :=
  Mo.conjugate_rule L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
    (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
      (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))
    (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.var "c") (.var "e"))
      (.pow (.var "x") (.int 3))))
    "m" "p" "p" "k" [] (by decide) (fun env hc => by
      have h := (hc.get 0 rfl).2.2
      read_values at h
      exact ⟨by linear_combination h, rfl⟩)
    fun env hc x hu hw => by
      have h1 := (hc.get 1 rfl).2.2
      have h2 := (hc.get 2 rfl).2.2
      read_values at h1 h2 hu hw ⊢
      linear_combination (-x) * h1 - x ^ 2 * h2

theorem listRule67_v2fractional_real : CRule.HoldsFX listRule67.heads listRule67 .real :=
  ⟨by simp [Supported, listRule67.heads], fun E _ => listRule67_holdsF (Laws.realWith E)
      (.realWith E)⟩

end OSR.Rubi.S1_2_1_4List
