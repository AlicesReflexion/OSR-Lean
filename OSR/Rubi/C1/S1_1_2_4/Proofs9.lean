module

public import OSR.Rubi.C1.S1_1_2_4.Stated2
public import OSR.Rubi.C1.S1_1_2_4.Stated4
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.2.4: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S1_1_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule13_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule13.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule13.conditions G rule13.result rule13.integrals :=
  S.rule_parts L (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    rule13_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  holdsFX_split (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m")
    (by decide) (by simp [Supported, rule13.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule13_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule67_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule67.conditions
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rule67_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule67.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) :
    AntiderivRecHoldsF I P "x" rule67.conditions G rule67.result rule67.integrals :=
  S.rule_parts L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule67_splits L)

theorem rule67_v2fractional_real : CRule.HoldsFX rule67.heads rule67 .real :=
  ⟨by simp [Supported, rule67.heads], fun E _ =>
    rule67_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule67_v2fractional_complex : CRule.HoldsFX rule67.heads rule67 .complex :=
  holdsFX_split (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p")
    (by decide) (by simp [Supported, rule67.heads]) (fun E => rule67_splits (Laws.complexWith E))
    fun E => rule67_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S1_1_2_4
