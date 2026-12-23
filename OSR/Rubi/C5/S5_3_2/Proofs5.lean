module

public import OSR.Rubi.C5.S5_3_2.Proofs
public import OSR.Rubi.C5.S5_3_2.Stated
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.OffLogLaws

@[expose] public section

/-!
# RUBI 5.3.2 #5 and #6 over ℝ and, off the branch cuts of their arctangents, over ℂ
-/

namespace OSR.Rubi.S5_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) (atc : ArctanCalc I)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals
      rule5.substs := fun env h =>
  rubi532r5Nondeg_holdsF I P K atc al oc env fun c hc =>
    h c (by simp [rule5_nondegenerate] at hc; simp [rule5]; tauto)

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_holdsF _ _ (PowerCalc.realWith E)
    (ArctanCalc.realWith E) (PowerAlg.realWith E) (OrdCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule5.heads])
    (fun _ _ => cutThin_of_moves (by decide)) fun E _ => rule5_holdsF _ _ (Laws.offLog E).pow
      (ArctanCalc.offLog E) (PowerAlg.offLog E) (OrdCalc.offLog E)

theorem rule6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) (atc : ArctanCalc I)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals
      rule6.substs := fun env h =>
  rubi532r6Nondeg_holdsF I P K atc al oc env fun c hc =>
    h c (by simp [rule6_nondegenerate] at hc; simp [rule6]; tauto)

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_holdsF _ _ (PowerCalc.realWith E)
    (ArctanCalc.realWith E) (PowerAlg.realWith E) (OrdCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule6.heads])
    (fun _ _ => cutThin_of_moves (by decide)) fun E _ => rule6_holdsF _ _ (Laws.offLog E).pow
      (ArctanCalc.offLog E) (PowerAlg.offLog E) (OrdCalc.offLog E)

end OSR.Rubi.S5_3_2
