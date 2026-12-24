module

public import OSR.Rubi.C1.S1_1_1_2.Stated2
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 1.1.1.2: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S1_1_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule46_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule46.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rule46_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule46.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1)))))) :
    AntiderivRecHoldsF I P "x" rule46.conditions G rule46.result rule46.integrals :=
  S.rule_parts L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c")
      (.var "n") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule46_splits L)

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun E _ =>
    rule46_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  holdsFX_split (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c")
      (.var "n")
    (by decide) (by simp [Supported, rule46.heads]) (fun E => rule46_splits (Laws.complexWith E))
    fun E => rule46_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule47_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule47.conditions
      (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.pow (.var "d") (.int (-1)))) := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rule47_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule47.body G (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d"))
      (.var "x")) (.pow (.var "c") (.int (-1))))) :
    AntiderivRecHoldsF I P "x" rule47.conditions G rule47.result rule47.integrals :=
  S.rule_parts L (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.pow (.var "d") (.int (-1))))
      (.var "m") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule47_splits L)

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads], fun E _ =>
    rule47_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  holdsFX_split (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.pow (.var "d") (.int (-1))))
      (.var "m")
    (by decide) (by simp [Supported, rule47.heads]) (fun E => rule47_splits (Laws.complexWith E))
    fun E => rule47_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule50_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule50.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
        := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rule50_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule50.body G (.app2 .mul (.app2 .mul (.var "b")
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
      (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))) :
    AntiderivRecHoldsF I P "x" rule50.conditions G rule50.result rule50.integrals :=
  S.rule_parts_inv L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
      (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule50_splits L) (by decide) fun env hcs c1 c0 => by
      read_values at c1 c0 ⊢
      split_bases L

theorem rule50_v2fractional_real : CRule.HoldsFX rule50.heads rule50 .real :=
  ⟨by simp [Supported, rule50.heads], fun E _ =>
    rule50_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule50_v2fractional_complex : CRule.HoldsFX rule50.heads rule50 .complex :=
  holdsFX_split (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
      (.var "n")
    (by decide) (by simp [Supported, rule50.heads]) (fun E => rule50_splits (Laws.complexWith E))
    fun E => rule50_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem listRule32_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P listRule32.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
        := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem listRule32_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S listRule32.body G (.app2 .mul (.app2 .mul (.var "b")
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
      (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))) :
    AntiderivRecHoldsF I P "x" listRule32.conditions G listRule32.result listRule32.integrals :=
  S.rule_parts_inv L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
      (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (listRule32_splits L) (by decide) fun env hcs c1 c0 => by
      read_values at c1 c0 ⊢
      split_bases L

theorem listRule32_v2fractional_real : CRule.HoldsFX listRule32.heads listRule32 .real :=
  ⟨by simp [Supported, listRule32.heads], fun E _ =>
    listRule32_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E)
      (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule32_v2fractional_complex : CRule.HoldsFX listRule32.heads listRule32 .complex :=
  holdsFX_split (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
      (.var "n")
    (by decide) (by simp [Supported, listRule32.heads]) (fun E => listRule32_splits
      (Laws.complexWith E))
    fun E => listRule32_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S1_1_1_2
