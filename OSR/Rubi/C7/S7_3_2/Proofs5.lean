module

public import OSR.Rubi.C7.S7_3_2.Stated2
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 7.3.2: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S7_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule21_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule21.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule21.conditions G rule21.result rule21.integrals :=
  S.rule_parts L (.app2 .mul (.var "d") (.var "x"))
      (.app2 .mul (.var "d") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "d")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ =>
    rule21_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  holdsFX_split (.app2 .mul (.var "d") (.var "x"))
      (.app2 .mul (.var "d") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "d")
      (.var "m")
    (by decide) (by simp [Supported, rule21.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule21_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule22_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule22.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule22.conditions G rule22.result rule22.integrals :=
  S.rule_parts L (.app2 .mul (.var "d") (.var "x"))
      (.app2 .mul (.var "d") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "d")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ =>
    rule22_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  holdsFX_split (.app2 .mul (.var "d") (.var "x"))
      (.app2 .mul (.var "d") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "d")
      (.var "m")
    (by decide) (by simp [Supported, rule22.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule22_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S7_3_2
