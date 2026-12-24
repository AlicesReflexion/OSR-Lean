module

public import OSR.Rubi.C3.S3_1_5.Proofs1
public import OSR.Rubi.C3.S3_1_5.Stated
public import OSR.Toolkit.NonzeroFactors
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.BranchCutShapes

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi.S3_1_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule39.conditions
      rule39.body rule39.result
      rule39.integrals := fun env h =>
  rubi315r28Nondeg_holdsF I P K lc oc env (by
    simp [rule39, CondF, DefinedF, evalF] at h
    simp [rule39_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads], fun E _ =>
    rule39_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E) (OrdCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule39.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule39_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E) (OrdCalc.offLog E) (.offLog E)

theorem rule47_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule47.conditions
      rule47.body rule47.result
      rule47.integrals := fun env h =>
  rubi315r33Nondeg_holdsF I P K lc oc env (by
    simp [rule47, CondF, DefinedF, evalF] at h
    simp [rule47_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads], fun E _ =>
    rule47_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E) (OrdCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule47.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule47_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E) (OrdCalc.offLog E) (.offLog E)

end OSR.Rubi.S3_1_5
