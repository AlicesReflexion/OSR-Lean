module

public import OSR.Rubi.C2.S2_3.StatedConstantFactor
public import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# Rubi section 2.3: a constant taken out of a power

Over ℂ off the branch cut of the new base.
-/

namespace OSR.Rubi.S2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule23_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule23.conditions
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1)))) := by
  intro env hcs c1 c0 y hu
  have h0 := (hcs.get 0 rfl).2.2
  read_values at c1 c0 hu h0 ⊢
  split_bases L

theorem rule23_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule23.body G (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) :
    AntiderivRecHoldsF I P "x" rule23.conditions G rule23.result rule23.integrals :=
  S.rule_quotient L (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))
      (.var "m") []
    (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule23_splits L)

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun E _ =>
    rule23_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  holdsFX_split (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))
      (.var "m")
    (by decide) (by simp [Supported, rule23.heads]) (fun E => rule23_splits (Laws.complexWith E))
    fun E => rule23_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

theorem rule59_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule59.conditions
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F")
        (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F")
        (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
        (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x")))))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
        (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x")))))))
      (.var "a") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rule59_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule59.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
      (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c")
      (.app2 .mul (.var "d") (.var "x"))))))))
    (hv : ContinuousIn S (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
      (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c")
      (.app2 .mul (.var "d") (.var "x")))))))) :
    AntiderivRecHoldsF I P "x" rule59.conditions G rule59.result rule59.integrals :=
  S.rule_quotient L (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c")
      (.app2 .mul (.var "d") (.var "x")))))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F")
        (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
        (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x")))))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
        (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x")))))))
      (.var "a")
      (.var "p") []
    (by decide) (by decide) hG hv
    (rule59_splits L)

theorem rule59_v2fractional_real : CRule.HoldsFX rule59.heads rule59 .real :=
  ⟨by simp [Supported, rule59.heads], fun E _ =>
    rule59_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _) fun h => h.elim⟩

end OSR.Rubi.S2_3
