module

public import OSR.Rubi.C3.S3_1_5.Proofs1
public import OSR.Rubi.C3.S3_1_5.Stated
public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.NonzeroFactors

@[expose] public section

/-!
# Rubi section 3.1.5: rules over ℝ and, off their branch cuts, over ℂ
-/

namespace OSR.Rubi.S3_1_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (h1 : InvCalc I) (h2 : LogCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule1.conditions
      rule1.body rule1.result
      rule1.integrals := fun env h =>
  rubi315r1Nondeg_holdsF I P K h1 h2 env (by
    simp [rule1, CondF, DefinedF, evalF] at h
    simp [rule1_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ =>
    rule1_holdsF _ _ (PowerCalc.realWith E) (InvCalc.realWith E) (LogCalc.realWith E) (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule1.heads])
    (fun E _ => cutThin_of_moves (by decide)) fun E _ =>
      rule1_holdsF _ _ (Laws.offLog E).pow (invCalc_offLog E) (LogCalc.offLog E) (.offLog E)

end OSR.Rubi.S3_1_5
