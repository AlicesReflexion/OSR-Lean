module

public import OSR.Rubi.C1.S1_1_4_2.Stated2
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.4.2: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S1_1_4_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule5_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule5.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule5.conditions G rule5.result rule5.integrals :=
  S.rule_parts L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ =>
    rule5_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  holdsFX_split (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [Supported, rule5.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule5_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule15_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule15.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule15.conditions G rule15.result rule15.integrals :=
  S.rule_parts L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    rule15_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  holdsFX_split (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [Supported, rule15.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule15_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule19_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule19.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule19.conditions G rule19.result rule19.integrals :=
  S.rule_parts L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ =>
    rule19_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  holdsFX_split (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [Supported, rule19.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule19_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S1_1_4_2
