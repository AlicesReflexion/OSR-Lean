module

public import OSR.Rubi.C1.S1_1_3_2.Stated2
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.3.2: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S1_1_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule89_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule89.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule89.conditions G rule89.result rule89.integrals :=
  S.rule_parts L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule89_v2fractional_real : CRule.HoldsFX rule89.heads rule89 .real :=
  ⟨by simp [Supported, rule89.heads], fun E _ =>
    rule89_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule89_v2fractional_complex : CRule.HoldsFX rule89.heads rule89 .complex :=
  holdsFX_split (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [Supported, rule89.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule89_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule90_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule90.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule90.conditions G rule90.result rule90.integrals :=
  S.rule_parts L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule90_v2fractional_real : CRule.HoldsFX rule90.heads rule90 .real :=
  ⟨by simp [Supported, rule90.heads], fun E _ =>
    rule90_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule90_v2fractional_complex : CRule.HoldsFX rule90.heads rule90 .complex :=
  holdsFX_split (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [Supported, rule90.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule90_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule98_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule98.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule98.conditions G rule98.result rule98.integrals :=
  S.rule_parts L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule98_v2fractional_real : CRule.HoldsFX rule98.heads rule98 .real :=
  ⟨by simp [Supported, rule98.heads], fun E _ =>
    rule98_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule98_v2fractional_complex : CRule.HoldsFX rule98.heads rule98 .complex :=
  holdsFX_split (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [Supported, rule98.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule98_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule99_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule99.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule99.conditions G rule99.result rule99.integrals :=
  S.rule_parts L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule99_v2fractional_real : CRule.HoldsFX rule99.heads rule99 .real :=
  ⟨by simp [Supported, rule99.heads], fun E _ =>
    rule99_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule99_v2fractional_complex : CRule.HoldsFX rule99.heads rule99 .complex :=
  holdsFX_split (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [Supported, rule99.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule99_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule102_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule102.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" rule102.conditions G rule102.result rule102.integrals :=
  S.rule_parts L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem rule102_v2fractional_real : CRule.HoldsFX rule102.heads rule102 .real :=
  ⟨by simp [Supported, rule102.heads], fun E _ =>
    rule102_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E)
      (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule102_v2fractional_complex : CRule.HoldsFX rule102.heads rule102 .complex :=
  holdsFX_split (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [Supported, rule102.heads]) (fun E => splits_mul_var (by decide))
    fun E => rule102_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule105_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule105.conditions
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

theorem rule105_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule105.body G (.app2 .add (.int 1)
      (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
      (.pow (.var "a") (.int (-1)))))) :
    AntiderivRecHoldsF I P "x" rule105.conditions G rule105.result rule105.integrals :=
  S.rule_parts L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule105_splits L)

theorem rule105_v2fractional_real : CRule.HoldsFX rule105.heads rule105 .real :=
  ⟨by simp [Supported, rule105.heads], fun E _ =>
    rule105_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E)
      (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule105_v2fractional_complex : CRule.HoldsFX rule105.heads rule105 .complex :=
  holdsFX_split (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p")
    (by decide) (by simp [Supported, rule105.heads]) (fun E => rule105_splits (Laws.complexWith E))
    fun E => rule105_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem listRule74_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S listRule74.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" listRule74.conditions G listRule74.result listRule74.integrals :=
  S.rule_parts L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem listRule74_v2fractional_real : CRule.HoldsFX listRule74.heads listRule74 .real :=
  ⟨by simp [Supported, listRule74.heads], fun E _ =>
    listRule74_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E)
      (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule74_v2fractional_complex : CRule.HoldsFX listRule74.heads listRule74 .complex :=
  holdsFX_split (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [Supported, listRule74.heads]) (fun E => splits_mul_var (by decide))
    fun E => listRule74_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem listRule75_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S listRule75.body G (.var "x")) :
    AntiderivRecHoldsF I P "x" listRule75.conditions G listRule75.result listRule75.integrals :=
  S.rule_parts L (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (splits_mul_var (by decide))

theorem listRule75_v2fractional_real : CRule.HoldsFX listRule75.heads listRule75 .real :=
  ⟨by simp [Supported, listRule75.heads], fun E _ =>
    listRule75_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E)
      (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule75_v2fractional_complex : CRule.HoldsFX listRule75.heads listRule75 .complex :=
  holdsFX_split (.app2 .mul (.var "c") (.var "x"))
      (.app2 .mul (.var "c") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "c")
      (.var "m")
    (by decide) (by simp [Supported, listRule75.heads]) (fun E => splits_mul_var (by decide))
    fun E => listRule75_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S1_1_3_2
