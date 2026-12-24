module

public import OSR.Rubi.C1.S1_2_1_2.Stated2
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.2.1.2: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S1_2_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule43_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule43.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rule43_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule43.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1)))))) :
    AntiderivRecHoldsF I P "x" rule43.conditions G rule43.result rule43.integrals :=
  S.rule_parts L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule43_splits L)

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun E _ =>
    rule43_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  holdsFX_split (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d")
      (.var "m")
    (by decide) (by simp [Supported, rule43.heads]) (fun E => rule43_splits (Laws.complexWith E))
    fun E => rule43_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem listRule52_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P listRule52.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem listRule52_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S listRule52.body G (.app2 .add (.int 1)
      (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1)))))) :
    AntiderivRecHoldsF I P "x" listRule52.conditions G listRule52.result listRule52.integrals :=
  S.rule_parts L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (listRule52_splits L)

theorem listRule52_v2fractional_real : CRule.HoldsFX listRule52.heads listRule52 .real :=
  ⟨by simp [Supported, listRule52.heads], fun E _ =>
    listRule52_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E)
      (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule52_v2fractional_complex : CRule.HoldsFX listRule52.heads listRule52 .complex :=
  holdsFX_split (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d")
      (.var "m")
    (by decide) (by simp [Supported, listRule52.heads]) (fun E => listRule52_splits
      (Laws.complexWith E))
    fun E => listRule52_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem listRule53_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P listRule53.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem listRule53_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S listRule53.body G (.app2 .add (.int 1)
      (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1)))))) :
    AntiderivRecHoldsF I P "x" listRule53.conditions G listRule53.result listRule53.integrals :=
  S.rule_parts L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (listRule53_splits L)

theorem listRule53_v2fractional_real : CRule.HoldsFX listRule53.heads listRule53 .real :=
  ⟨by simp [Supported, listRule53.heads], fun E _ =>
    listRule53_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E)
      (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule53_v2fractional_complex : CRule.HoldsFX listRule53.heads listRule53 .complex :=
  holdsFX_split (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d")
      (.var "m")
    (by decide) (by simp [Supported, listRule53.heads]) (fun E => listRule53_splits
      (Laws.complexWith E))
    fun E => listRule53_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S1_2_1_2
