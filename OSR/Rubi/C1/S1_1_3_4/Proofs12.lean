module

public import OSR.Rubi.C1.S1_1_3_4.Stated2
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.3.4: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S1_1_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule3_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule3.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule3.conditions G rule3.result rule3.integrals :=
  S.rule_parts L (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ =>
    rule3_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_split (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m")
    (by decide) (by simp [Supported, rule3.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule3_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule75_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule75.conditions
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.var "a") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rule75_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule75.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1)))))) :
    AntiderivRecHoldsF I P "x" rule75.conditions G rule75.result rule75.integrals :=
  S.rule_parts L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule75_splits L)

theorem rule75_v2fractional_real : CRule.HoldsFX rule75.heads rule75 .real :=
  ⟨by simp [Supported, rule75.heads], fun E _ =>
    rule75_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule75_v2fractional_complex : CRule.HoldsFX rule75.heads rule75 .complex :=
  holdsFX_split (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p")
    (by decide) (by simp [Supported, rule75.heads]) (fun E => rule75_splits (Laws.complexWith E))
    fun E => rule75_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule81_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule81.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule81.conditions G rule81.result rule81.integrals :=
  S.rule_parts L (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m") "k" [("mn", .app2 .mul (.int (-1)) (.var "n"))]
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule81_v2fractional_real : CRule.HoldsFX rule81.heads rule81 .real :=
  ⟨by simp [Supported, rule81.heads], fun E _ =>
    rule81_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule81_v2fractional_complex : CRule.HoldsFX rule81.heads rule81 .complex :=
  holdsFX_split (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m")
    (by decide) (by simp [Supported, rule81.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule81_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem listRule71_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S listRule71.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" listRule71.conditions G listRule71.result listRule71.integrals :=
  S.rule_parts L (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m") "k" [("mn", .app2 .mul (.int (-1)) (.var "n"))]
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem listRule71_v2fractional_real : CRule.HoldsFX listRule71.heads listRule71 .real :=
  ⟨by simp [Supported, listRule71.heads], fun E _ =>
    listRule71_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E)
      (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule71_v2fractional_complex : CRule.HoldsFX listRule71.heads listRule71 .complex :=
  holdsFX_split (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m")
    (by decide) (by simp [Supported, listRule71.heads]) (fun E => splits_mul_var (by decide))
    fun E => listRule71_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S1_1_3_4
