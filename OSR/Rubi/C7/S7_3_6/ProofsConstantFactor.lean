module

public import OSR.Rubi.C7.S7_3_6.StatedConstantFactor
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 7.3.6: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule66_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule66.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x"))
        (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x"))
        (.int (-1)))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rule66_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule66.body G (.app2 .add (.int 1) (.app2 .mul (.var "d")
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) :
    AntiderivRecHoldsF I P "x" rule66.conditions G rule66.result rule66.integrals :=
  S.rule_quotient L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x"))
        (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x"))
        (.int (-1)))))
      (.var "c")
      (.var "p") []
    (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule66_splits L)

theorem rule66_v2fractional_real : CRule.HoldsFX rule66.heads rule66 .real :=
  ⟨by simp [Supported, rule66.heads], fun E _ =>
    rule66_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule66_v2fractional_complex : CRule.HoldsFX rule66.heads rule66 .complex :=
  holdsFX_split (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x"))
        (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x"))
        (.int (-1)))))
      (.var "c")
      (.var "p")
    (by decide) (by simp [Supported, rule66.heads]) (fun E => rule66_splits (Laws.complexWith E))
    fun E => rule66_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S7_3_6
