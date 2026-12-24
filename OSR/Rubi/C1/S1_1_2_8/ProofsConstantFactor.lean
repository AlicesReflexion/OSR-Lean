module

public import OSR.Rubi.C1.S1_1_2_8.StatedConstantFactor
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.2.8: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S1_1_2_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule111_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule111.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule111.conditions G rule111.result rule111.integrals :=
  S.rule_quotient L (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m") []
    (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule111_v2fractional_real : CRule.HoldsFX rule111.heads rule111 .real :=
  ⟨by simp [Supported, rule111.heads], fun E _ =>
    rule111_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E)
      (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule111_v2fractional_complex : CRule.HoldsFX rule111.heads rule111 .complex :=
  holdsFX_split (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m")
    (by decide) (by simp [Supported, rule111.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule111_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S1_1_2_8
