module

public import OSR.Rubi.C3.S3_1_4.Proofs1
public import OSR.Rubi.C3.S3_1_4.Stated
public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.NonzeroFactors

@[expose] public section

/-!
# Rubi section 3.1.4: rules over ℝ and, off their branch cuts, over ℂ
-/

namespace OSR.Rubi.S3_1_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule5_listRule3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (h1 : LogCalc I) (h2 : PowerAlg I P) (h3 : OrdCalc I) (N : OrderNe I) :
    AntiderivSubstHoldsF I P "x" rule5_listRule3.conditions
      rule5_listRule3.body rule5_listRule3.result
      rule5_listRule3.integrals
      rule5_listRule3.substs := fun env h =>
  rubi314r3Nondeg_holdsF I P K h1 h2 h3 env (by
    simp [rule5_listRule3, CondF, DefinedF, evalF] at h
    simp [rule5_listRule3_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule5_listRule3_v2fractional_real :
    CRule.HoldsFX rule5_listRule3.heads rule5_listRule3 .real :=
  ⟨by simp [Supported, rule5_listRule3.heads], fun E _ =>
    rule5_listRule3_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E) (PowerAlg.realWith E)
      (OrdCalc.realWith E) (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule5_listRule3_v2fractional_complex :
    CRule.HoldsFX rule5_listRule3.heads rule5_listRule3 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule5_listRule3.heads])
    (fun E _ => cutThin_of_moves (by decide)) fun E _ =>
      rule5_listRule3_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E) (PowerAlg.offLog E)
        (OrdCalc.offLog E) (.offLog E)

end OSR.Rubi.S3_1_4
