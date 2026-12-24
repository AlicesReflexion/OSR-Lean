module

public import OSR.Rubi.C3.S3_2_2.Proofs
public import OSR.Rubi.C3.S3_2_2.Stated
public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.NonzeroFactors

@[expose] public section

/-!
# Rubi section 3.2.2: rules over ℝ and, off their branch cuts, over ℂ
-/

namespace OSR.Rubi.S3_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (h1 : LogCalc I) (h2 : OrdCalc I)
    (h3 : ∀ m, I.lt (-2) m → ¬m + 2 = 0) :
    AntiderivRecHoldsF I P "x" rule1.conditions
      rule1.body rule1.result
      rule1.integrals := fun env h =>
  rubi322r1Nondeg_holdsF I P K h1 h2 env (by
    simp [rule1, CondF, DefinedF, evalF] at h
    simp [rule1_nondegenerate, CondF, DefinedF, evalF]
    casesm* _ ∧ _
    (repeat' apply And.intro) <;> first
      | assumption
      | exact h3 _ (by assumption))

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ =>
    rule1_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E) (OrdCalc.realWith E)
      fun m (h : (-2 : ℝ) < m) => by linarith⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule1.heads])
    (fun E _ => cutThin_of_moves (by decide)) fun E _ =>
      rule1_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E) (OrdCalc.offLog E) fun m h e => by
        obtain rfl : m = -2 := eq_neg_of_add_eq_zero_left e
        exact lt_irrefl _ (show (-2 : ℂ).re < (-2 : ℂ).re from h.2.2)

end OSR.Rubi.S3_2_2
