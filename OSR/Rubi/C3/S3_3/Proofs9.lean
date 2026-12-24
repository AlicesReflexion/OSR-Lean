module

public import OSR.Rubi.C3.S3_3.Proofs1
public import OSR.Rubi.C3.S3_3.Proofs2
public import OSR.Rubi.C3.S3_3.Stated
public import OSR.Toolkit.NonzeroFactors
public import OSR.Toolkit.OffLogLaws

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi.S3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule25_listRule22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule25_listRule22.conditions
      rule25_listRule22.body rule25_listRule22.result
      rule25_listRule22.integrals := fun env h =>
  rubi33r22Nondeg_holdsF I P K lc oc env (by
    simp [rule25_listRule22, CondF, DefinedF, evalF] at h
    simp [rule25_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule25_listRule22_v2fractional_real :
    CRule.HoldsFX rule25_listRule22.heads rule25_listRule22 .real :=
  ⟨by simp [Supported, rule25_listRule22.heads], fun E _ =>
    rule25_listRule22_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E) (OrdCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule25_listRule22_v2fractional_complex :
    CRule.HoldsFX rule25_listRule22.heads rule25_listRule22 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule25_listRule22.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule25_listRule22_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E) (OrdCalc.offLog E)
        (.offLog E)

theorem rule12_listRule12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule12_listRule12.conditions
      rule12_listRule12.body rule12_listRule12.result
      rule12_listRule12.integrals := fun env h =>
  rubi33r12Nondeg_holdsF I P K lc oc ord env (by
    simp [rule12_listRule12, CondF, DefinedF, evalF] at h
    simp [rule12_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule12_listRule12_v2fractional_real :
    CRule.HoldsFX rule12_listRule12.heads rule12_listRule12 .real :=
  ⟨by simp [Supported, rule12_listRule12.heads], fun E _ =>
    rule12_listRule12_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule12_listRule12_v2fractional_complex :
    CRule.HoldsFX rule12_listRule12.heads rule12_listRule12 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule12_listRule12.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule12_listRule12_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule39.conditions
      rule39.body rule39.result
      rule39.integrals := fun env h =>
  rubi33r31Nondeg_holdsF I P K lc oc env (by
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

end OSR.Rubi.S3_3
