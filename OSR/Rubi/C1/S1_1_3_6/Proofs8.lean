module

public import OSR.Rubi.C1.S1_1_3_6.Stated2
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.3.6: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S1_1_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule3_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule3.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule3.conditions G rule3.result rule3.integrals :=
  S.rule_parts L (.app2 .mul (.var "g") (.var "x"))
      (.app2 .mul (.var "g") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "g")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ =>
    rule3_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_split (.app2 .mul (.var "g") (.var "x"))
      (.app2 .mul (.var "g") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "g")
      (.var "m")
    (by decide) (by simp [Supported, rule3.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule3_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule27_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule27.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule27.conditions G rule27.result rule27.integrals :=
  S.rule_parts L (.app2 .mul (.var "g") (.var "x"))
      (.app2 .mul (.var "g") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "g")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ =>
    rule27_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  holdsFX_split (.app2 .mul (.var "g") (.var "x"))
      (.app2 .mul (.var "g") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "g")
      (.var "m")
    (by decide) (by simp [Supported, rule27.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule27_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule36_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule36.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule36.conditions G rule36.result rule36.integrals :=
  S.rule_parts L (.app2 .mul (.var "g") (.var "x"))
      (.app2 .mul (.var "g") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "g")
      (.var "m") "k" [("mn", .app2 .mul (.int (-1)) (.var "n"))]
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨by simp [Supported, rule36.heads], fun E _ =>
    rule36_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  holdsFX_split (.app2 .mul (.var "g") (.var "x"))
      (.app2 .mul (.var "g") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "g")
      (.var "m")
    (by decide) (by simp [Supported, rule36.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule36_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S1_1_3_6
