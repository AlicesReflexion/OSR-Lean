module

public import OSR.Rubi.C7.S7_1_5.StatedConstantFactor
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 7.1.5: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S7_1_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule20_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule20.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  have h0 := (hcs.get 0 rfl).2.2
  read_values at c1 c0 hu h0 ⊢
  split_bases L

theorem rule20_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule20.body G (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2))
      (.pow (.var "x") (.int 2))))) :
    AntiderivRecHoldsF I P "x" rule20.conditions G rule20.result rule20.integrals :=
  S.rule_quotient L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p") []
    (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule20_splits L)

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ =>
    rule20_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  holdsFX_split (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p")
    (by decide) (by simp [Supported, rule20.heads]) (fun E => rule20_splits (Laws.complexWith E))
    fun E => rule20_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule22_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule22.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  have h0 := (hcs.get 0 rfl).2.2
  read_values at c1 c0 hu h0 ⊢
  split_bases L

theorem rule22_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule22.body G (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2))
      (.pow (.var "x") (.int 2))))) :
    AntiderivRecHoldsF I P "x" rule22.conditions G rule22.result rule22.integrals :=
  S.rule_quotient L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p") []
    (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule22_splits L)

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ =>
    rule22_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  holdsFX_split (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "p")
    (by decide) (by simp [Supported, rule22.heads]) (fun E => rule22_splits (Laws.complexWith E))
    fun E => rule22_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S7_1_5
