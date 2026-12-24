module

public import OSR.Rubi.C1.S1_4_1.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.4.1: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_4_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule47_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule47.conditions rule47.body rule47.result rule47.integrals :=
  Mo.conjugate_rule L (.app2 .add (.var "e1") (.app2 .mul (.var "f1")
      (.pow (.var "x") (.var "n2"))))
    (.app2 .add (.var "e2") (.app2 .mul (.var "f2") (.pow (.var "x") (.var "n2"))))
    (.app2 .add (.app2 .mul (.var "e1") (.var "e2")) (.app2 .mul
      (.app2 .mul (.var "f1") (.var "f2")) (.pow (.var "x") (.var "n"))))
    "r" "r" "r" "k" [("n2", .app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))] (by decide)
      (fun _ _ => ⟨rfl, rfl⟩)
    fun env hc x hu hw => by
      have h1 := (hc.get 1 rfl).2.2
      have h0 := (hc.get 0 rfl).2.2
      read_values at h1 h0 hu hw ⊢
      obtain ⟨d, e⟩ := L.pow_of_half h0 hu
      exact ⟨d, by rw [e]; linear_combination (-P.pow x (env "n2")) * h1⟩

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads], fun E _ => rule47_holdsF (Laws.realWith E) (.realWith E)⟩

theorem rule44_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions rule44.body rule44.result rule44.integrals :=
  Mo.conjugate_rule L (.app2 .add (.var "a1") (.app2 .mul (.var "b1")
      (.pow (.var "x") (.var "non2"))))
    (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2"))))
    (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul
      (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n"))))
    "p" "p" "p" "k" [("non2", .app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))] (by decide)
      (fun _ _ => ⟨rfl, rfl⟩)
    fun env hc x hu hw => by
      have h1 := (hc.get 1 rfl).2.2
      have h0 := (hc.get 0 rfl).2.2
      read_values at h1 h0 hu hw ⊢
      obtain ⟨d, e⟩ := L.pow_of_half h0 hu
      exact ⟨d, by rw [e]; linear_combination (-P.pow x (env "non2")) * h1⟩

theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨by simp [Supported, rule44.heads], fun E _ => rule44_holdsF (Laws.realWith E) (.realWith E)⟩

theorem rule45_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule45.conditions rule45.body rule45.result rule45.integrals :=
  Mo.conjugate_rule L (.app2 .add (.var "a1") (.app2 .mul (.var "b1")
      (.pow (.var "x") (.var "non2"))))
    (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2"))))
    (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul
      (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n"))))
    "p" "p" "p" "k" [("non2", .app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
      ("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (fun _ _ => ⟨rfl, rfl⟩)
    fun env hc x hu hw => by
      have h1 := (hc.get 2 rfl).2.2
      have h0 := (hc.get 0 rfl).2.2
      read_values at h1 h0 hu hw ⊢
      obtain ⟨d, e⟩ := L.pow_of_half h0 hu
      exact ⟨d, by rw [e]; linear_combination (-P.pow x (env "non2")) * h1⟩

theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨by simp [Supported, rule45.heads], fun E _ => rule45_holdsF (Laws.realWith E) (.realWith E)⟩

end OSR.Rubi.S1_4_1
