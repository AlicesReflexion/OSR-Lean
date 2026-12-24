module

public import OSR.Rubi.C5.S5_3_2.Proofs
public import OSR.Rubi.C5.S5_3_2.Stated
public import OSR.Toolkit.NonzeroFactors
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.BranchCutShapes

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi.S5_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule19_listRule15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (al : PowerAlg I P) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule19_listRule15.conditions
      rule19_listRule15.body rule19_listRule15.result
      rule19_listRule15.integrals := fun env h =>
  rubi532r15Nondeg_holdsF I P K atc al env (by
    simp [rule19_listRule15, CondF, DefinedF, evalF] at h
    simp [rule19_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule19_listRule15_v2fractional_real :
    CRule.HoldsFX rule19_listRule15.heads rule19_listRule15 .real :=
  ⟨by simp [Supported, rule19_listRule15.heads], fun E _ =>
    rule19_listRule15_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E)
      (PowerAlg.realWith E) (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule19_listRule15_v2fractional_complex :
    CRule.HoldsFX rule19_listRule15.heads rule19_listRule15 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule19_listRule15.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule19_listRule15_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (PowerAlg.offLog E)
        (.offLog E)

theorem rule20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (al : PowerAlg I P) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule20.conditions
      rule20.body rule20.result
      rule20.integrals := fun env h =>
  rubi532r16Nondeg_holdsF I P K atc al env (by
    simp [rule20, CondF, DefinedF, evalF] at h
    simp [rule20_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ =>
    rule20_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (PowerAlg.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule20.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule20_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (PowerAlg.offLog E) (.offLog E)

end OSR.Rubi.S5_3_2
