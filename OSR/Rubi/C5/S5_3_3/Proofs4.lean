module

public import OSR.Rubi.C5.S5_3_3.Proofs
public import OSR.Rubi.C5.S5_3_3.Stated
public import OSR.Toolkit.NonzeroFactors

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi.S5_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule9_listRule9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule9_listRule9.conditions
      rule9_listRule9.body rule9_listRule9.result
      rule9_listRule9.integrals := fun env h =>
  rubi533r9Nondeg_holdsF I P K atc env (by
    simp [rule9_listRule9, CondF, DefinedF, evalF] at h
    simp [rule9_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule9_listRule9_v2fractional_real :
    CRule.HoldsFX rule9_listRule9.heads rule9_listRule9 .real :=
  ⟨by simp [Supported, rule9_listRule9.heads], fun E _ =>
    rule9_listRule9_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule9_listRule9_v2fractional_complex :
    CRule.HoldsFX rule9_listRule9.heads rule9_listRule9 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule9_listRule9.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule9_listRule9_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (.offLog E)

theorem rule10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule10.conditions
      rule10.body rule10.result
      rule10.integrals := fun env h =>
  rubi533r10Nondeg_holdsF I P K atc env (by
    simp [rule10, CondF, DefinedF, evalF] at h
    simp [rule10_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ =>
    rule10_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule10.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule10_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (.offLog E)

end OSR.Rubi.S5_3_3
