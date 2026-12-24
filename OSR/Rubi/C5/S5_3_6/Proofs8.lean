module

public import OSR.Rubi.C5.S5_3_6.Proofs3
public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Toolkit.NonzeroFactors
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.BranchCutShapes

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi.S5_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule62_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (fc : FunCalc I) (N : OrderNe I) :
    AntiderivHoldsUnderF I P "x" rule62.conditions
      rule62.body rule62.result := fun env h =>
  rubi536r60Nondeg_holdsF I P K atc fc env (by
    have h3 : ∀ u, P.pow u 3 = u ^ 3 := fun u => by simpa using K.pow_int u 3
    simp [rule62, CondF, DefinedF, evalF, K.pow_two] at h
    simp [rule62_nondegenerate, CondF, DefinedF, evalF, K.pow_two, h3]
    implied_conditions N)

theorem rule62_v2fractional_real : CRule.HoldsFX rule62.heads rule62 .real :=
  ⟨by simp [Supported, rule62.heads], fun E _ =>
    rule62_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (FunCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule62_v2fractional_complex : CRule.HoldsFX rule62.heads rule62 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule62.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule62_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (FunCalc.offLog E) (.offLog E)

end OSR.Rubi.S5_3_6
