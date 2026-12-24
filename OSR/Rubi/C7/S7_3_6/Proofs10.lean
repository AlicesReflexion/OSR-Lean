module

public import OSR.Rubi.C7.S7_3_6.Stated2
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 7.3.6: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule21_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule21.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  have h1 := (hcs.get 1 rfl).2.2
  read_values at c1 c0 hu h1 ⊢
  split_bases L

theorem rule21_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule21.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2))))) :
    AntiderivRecHoldsF I P "x" rule21.conditions G rule21.result rule21.integrals :=
  S.rule_parts L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule21_splits L)

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ =>
    rule21_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  holdsFX_split (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p")
    (by decide) (by simp [Supported, rule21.heads]) (fun E => rule21_splits (Laws.complexWith E))
    fun E => rule21_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule32_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule32.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  have h1 := (hcs.get 1 rfl).2.2
  read_values at c1 c0 hu h1 ⊢
  split_bases L

theorem rule32_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule32.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2))))) :
    AntiderivRecHoldsF I P "x" rule32.conditions G rule32.result rule32.integrals :=
  S.rule_parts L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule32_splits L)

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    rule32_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  holdsFX_split (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p")
    (by decide) (by simp [Supported, rule32.heads]) (fun E => rule32_splits (Laws.complexWith E))
    fun E => rule32_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule35_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule35.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  have h1 := (hcs.get 1 rfl).2.2
  read_values at c1 c0 hu h1 ⊢
  split_bases L

theorem rule35_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule35.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2))))) :
    AntiderivRecHoldsF I P "x" rule35.conditions G rule35.result rule35.integrals :=
  S.rule_parts L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule35_splits L)

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads], fun E _ =>
    rule35_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  holdsFX_split (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p")
    (by decide) (by simp [Supported, rule35.heads]) (fun E => rule35_splits (Laws.complexWith E))
    fun E => rule35_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule81_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule81.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1))
        (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1))
        (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  have h1 := (hcs.get 1 rfl).2.2
  read_values at c1 c0 hu h1 ⊢
  split_bases L

theorem rule81_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule81.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "a") (.int 2))
      (.pow (.var "x") (.int 2))) (.int (-1)))))) :
    AntiderivRecHoldsF I P "x" rule81.conditions G rule81.result rule81.integrals :=
  S.rule_parts L (.app2 .add (.var "c") (.app2 .mul (.var "d")
      (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1))
        (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1))
        (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))
      (.var "c")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule81_splits L)

theorem rule81_v2fractional_real : CRule.HoldsFX rule81.heads rule81 .real :=
  ⟨by simp [Supported, rule81.heads], fun E _ =>
    rule81_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule81_v2fractional_complex : CRule.HoldsFX rule81.heads rule81 .complex :=
  holdsFX_split (.app2 .add (.var "c") (.app2 .mul (.var "d")
      (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1))
        (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1))
        (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))
      (.var "c")
      (.var "p")
    (by decide) (by simp [Supported, rule81.heads]) (fun E => rule81_splits (Laws.complexWith E))
    fun E => rule81_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

end OSR.Rubi.S7_3_6
