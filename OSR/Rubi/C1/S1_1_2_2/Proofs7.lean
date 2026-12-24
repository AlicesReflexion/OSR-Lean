module

public import OSR.Rubi.C1.S1_1_2_2.Stated2
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.2.2: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S1_1_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule31_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule31.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule31.conditions G rule31.result rule31.integrals :=
  S.rule_parts L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads], fun E _ =>
    rule31_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  holdsFX_split (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [Supported, rule31.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule31_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule34_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule34.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule34.conditions G rule34.result rule34.integrals :=
  S.rule_parts L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads], fun E _ =>
    rule34_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  holdsFX_split (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [Supported, rule34.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule34_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule38_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule38.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule38.conditions G rule38.result rule38.integrals :=
  S.rule_parts L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads], fun E _ =>
    rule38_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  holdsFX_split (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [Supported, rule38.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule38_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule40_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule40.conditions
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

theorem rule40_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule40.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) :
    AntiderivRecHoldsF I P "x" rule40.conditions G rule40.result rule40.integrals :=
  S.rule_parts L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule40_splits L)

theorem rule40_v2fractional_real : CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨by simp [Supported, rule40.heads], fun E _ =>
    rule40_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  holdsFX_split (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p")
    (by decide) (by simp [Supported, rule40.heads]) (fun E => rule40_splits (Laws.complexWith E))
    fun E => rule40_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S1_1_2_2
