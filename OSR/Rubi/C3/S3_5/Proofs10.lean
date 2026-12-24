module

public import OSR.Rubi.C3.S3_5.Proofs1
public import OSR.Rubi.C3.S3_5.Proofs2
public import OSR.Rubi.C3.S3_5.Stated
public import OSR.Toolkit.NonzeroFactors
public import OSR.Toolkit.BranchCutShapes

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi.S3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule23.conditions
      rule23.body rule23.result
      rule23.integrals := fun env h =>
  rubi35r16Nondeg_holdsF I P K lc env (by
    simp [rule23, CondF, DefinedF, evalF] at h
    simp [rule23_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun E _ =>
    rule23_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E) (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule23.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule23_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E) (.offLog E)

theorem rule28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule28.conditions
      rule28.body rule28.result
      rule28.integrals := fun env h =>
  rubi35r21Nondeg_holdsF I P K lc env (by
    simp [rule28, CondF, DefinedF, evalF] at h
    simp [rule28_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun E _ =>
    rule28_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E) (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule28.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule28_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E) (.offLog E)

theorem rule30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule30.conditions
      rule30.body rule30.result
      rule30.integrals := fun env h =>
  rubi35r23Nondeg_holdsF I P K lc env (by
    simp [rule30, CondF, DefinedF, evalF] at h
    simp [rule30_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads], fun E _ =>
    rule30_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E) (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule30.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule30_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E) (.offLog E)

end OSR.Rubi.S3_5
