module

public import OSR.Rubi.C1.S1_2_3_3.Stated2
public import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.2.3.3: rules with a locally constant factor
-/

namespace OSR.Rubi.S1_2_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule65_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule65.conditions rule65.body rule65.result rule65.integrals :=
  Mo.conjugate_rule L (.app2 .add (.var "d1") (.app2 .mul (.var "e1")
      (.pow (.var "x") (.var "non2"))))
    (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.pow (.var "x") (.var "non2"))))
    (.app2 .add (.app2 .mul (.var "d1") (.var "d2")) (.app2 .mul
      (.app2 .mul (.var "e1") (.var "e2")) (.pow (.var "x") (.var "n"))))
    "q" "q" "q" "k" [("n2", .app2 .mul (.int 2) (.var "n")),
      ("non2", .app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))] (by decide)
      (fun _ _ => ⟨rfl, rfl⟩)
    fun env hc x hu hw => by
      have h1 := (hc.get 2 rfl).2.2
      have h0 := (hc.get 1 rfl).2.2
      read_values at h1 h0 hu hw ⊢
      obtain ⟨d, e⟩ := L.pow_of_half h0 hu
      exact ⟨d, by rw [e]; linear_combination (-P.pow x (env "non2")) * h1⟩

theorem rule65_v2fractional_real : CRule.HoldsFX rule65.heads rule65 .real :=
  ⟨by simp [Supported, rule65.heads], fun E _ => rule65_holdsF (Laws.realWith E) (.realWith E)⟩

end OSR.Rubi.S1_2_3_3
