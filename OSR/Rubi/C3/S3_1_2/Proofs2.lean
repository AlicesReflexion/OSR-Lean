module

public import OSR.Rubi.C3.S3_1_2.Proofs
public import OSR.Rubi.C3.S3_1_2.Stated
public import OSR.Toolkit.NonzeroFactors
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.BranchCutShapes

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi.S3_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule5_listRule5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule5_listRule5.conditions
      rule5_listRule5.body rule5_listRule5.result
      rule5_listRule5.integrals := fun env h =>
  rubi312r5Nondeg_holdsF I P K lc oc env (by
    simp [rule5_listRule5, CondF, DefinedF, evalF] at h
    simp [rule5_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule5_listRule5_v2fractional_real :
    CRule.HoldsFX rule5_listRule5.heads rule5_listRule5 .real :=
  ⟨by simp [Supported, rule5_listRule5.heads], fun E _ =>
    rule5_listRule5_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E) (OrdCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule5_listRule5_v2fractional_complex :
    CRule.HoldsFX rule5_listRule5.heads rule5_listRule5 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule5_listRule5.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule5_listRule5_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E) (OrdCalc.offLog E)
        (.offLog E)

theorem rule6_listRule6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule6_listRule6.conditions
      rule6_listRule6.body rule6_listRule6.result
      rule6_listRule6.integrals := fun env h =>
  rubi312r6Nondeg_holdsF I P K lc ord env (by
    simp [rule6_listRule6, CondF, DefinedF, evalF] at h
    simp [rule6_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule6_listRule6_v2fractional_real :
    CRule.HoldsFX rule6_listRule6.heads rule6_listRule6 .real :=
  ⟨by simp [Supported, rule6_listRule6.heads], fun E _ =>
    rule6_listRule6_holdsF _ _ (PowerCalc.realWith E)
      (LogCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule6_listRule6_v2fractional_complex :
    CRule.HoldsFX rule6_listRule6.heads rule6_listRule6 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule6_listRule6.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule6_listRule6_holdsF _ _ (Laws.offLog E).pow
        (LogCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (N : OrderNe I) :
    AntiderivHoldsUnderF I P "x" rule3.conditions
      rule3.body rule3.result := fun env h =>
  rubi312r3Nondeg_holdsF I P K lc env (by
    simp [rule3, CondF, DefinedF, evalF] at h
    simp [rule3_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ =>
    rule3_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E) (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule3.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule3_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E) (.offLog E)

end OSR.Rubi.S3_1_2
