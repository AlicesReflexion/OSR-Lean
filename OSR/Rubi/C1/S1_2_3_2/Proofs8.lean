module

public import OSR.Rubi.C1.S1_2_3_2.Stated2
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.2.3.2: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S1_2_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule39_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule39.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule39.conditions G rule39.result rule39.integrals :=
  S.rule_parts L (.app2 .mul (.var "d") (.var "x"))
      (.app2 .mul (.var "d") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "d")
      (.var "m") "k" [("mn", .app2 .mul (.int (-1)) (.var "n"))]
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads], fun E _ =>
    rule39_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  holdsFX_split (.app2 .mul (.var "d") (.var "x"))
      (.app2 .mul (.var "d") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "d")
      (.var "m")
    (by decide) (by simp [Supported, rule39.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule39_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S1_2_3_2
