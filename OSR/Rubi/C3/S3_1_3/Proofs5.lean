module

public import OSR.Rubi.C3.S3_1_3.Proofs
public import OSR.Rubi.C3.S3_1_3.Stated
public import OSR.Toolkit.NonzeroFactors
public import OSR.Toolkit.OffLogLaws

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi.S3_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule3.conditions
      rule3.body rule3.result
      rule3.integrals := fun env h =>
  rubi313r1Nondeg_holdsF I P K lc env (by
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

theorem rule13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule13.conditions
      rule13.body rule13.result
      rule13.integrals := fun env h =>
  rubi313r10Nondeg_holdsF I P K lc ord env (by
    simp [rule13, CondF, DefinedF, evalF] at h
    simp [rule13_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    rule13_holdsF _ _ (PowerCalc.realWith E)
      (LogCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule13.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule13_holdsF _ _ (Laws.offLog E).pow
        (LogCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule10_listRule7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule10_listRule7.conditions
      rule10_listRule7.body rule10_listRule7.result
      rule10_listRule7.integrals := fun env h =>
  rubi313r7Nondeg_holdsF I P K lc oc ord env (by
    simp [rule10_listRule7, CondF, DefinedF, evalF] at h
    simp [rule10_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule10_listRule7_v2fractional_real :
    CRule.HoldsFX rule10_listRule7.heads rule10_listRule7 .real :=
  ⟨by simp [Supported, rule10_listRule7.heads], fun E _ =>
    rule10_listRule7_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule10_listRule7_v2fractional_complex :
    CRule.HoldsFX rule10_listRule7.heads rule10_listRule7 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule10_listRule7.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule10_listRule7_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

end OSR.Rubi.S3_1_3
