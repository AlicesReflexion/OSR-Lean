module

public import OSR.Rubi.C1.S1_2_3_4.Stated2
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.2.3.4: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S1_2_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule5_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule5.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule5.conditions G rule5.result rule5.integrals :=
  S.rule_parts L (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m") "k" [("n2", .app2 .mul (.int 2) (.var "n"))]
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ =>
    rule5_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  holdsFX_split (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m")
    (by decide) (by simp [Supported, rule5.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule5_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule6_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule6.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule6.conditions G rule6.result rule6.integrals :=
  S.rule_parts L (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m") "k" [("n2", .app2 .mul (.int 2) (.var "n"))]
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ =>
    rule6_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  holdsFX_split (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m")
    (by decide) (by simp [Supported, rule6.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule6_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule111_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule111.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule111.conditions G rule111.result rule111.integrals :=
  S.rule_parts L (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule111_v2fractional_real : CRule.HoldsFX rule111.heads rule111 .real :=
  ⟨by simp [Supported, rule111.heads], fun E _ =>
    rule111_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E)
      (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule111_v2fractional_complex : CRule.HoldsFX rule111.heads rule111 .complex :=
  holdsFX_split (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m")
    (by decide) (by simp [Supported, rule111.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule111_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule114_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule114.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule114.conditions G rule114.result rule114.integrals :=
  S.rule_parts L (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m") "k" [("mn", .app2 .mul (.int (-1)) (.var "n"))]
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule114_v2fractional_real : CRule.HoldsFX rule114.heads rule114 .real :=
  ⟨by simp [Supported, rule114.heads], fun E _ =>
    rule114_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E)
      (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule114_v2fractional_complex : CRule.HoldsFX rule114.heads rule114 .complex :=
  holdsFX_split (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m")
    (by decide) (by simp [Supported, rule114.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule114_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S1_2_3_4
