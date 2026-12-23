module

public import OSR.Rubi.C3.S3_1_4.Proofs1
public import OSR.Rubi.C3.S3_1_4.Proofs2
public import OSR.Rubi.C3.S3_1_4.Stated
public import OSR.Toolkit.NonzeroFactors

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi.S3_1_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule18_listRule12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule18_listRule12.conditions
      rule18_listRule12.body rule18_listRule12.result
      rule18_listRule12.integrals := fun env h =>
  rubi314r12Nondeg_holdsF I P K lc oc ord env (by
    simp [rule18_listRule12, CondF, DefinedF, evalF] at h
    simp [rule18_listRule12_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule18_listRule12_v2fractional_real :
    CRule.HoldsFX rule18_listRule12.heads rule18_listRule12 .real :=
  ⟨by simp [Supported, rule18_listRule12.heads], fun E _ =>
    rule18_listRule12_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule18_listRule12_v2fractional_complex :
    CRule.HoldsFX rule18_listRule12.heads rule18_listRule12 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule18_listRule12.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule18_listRule12_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule18_listRule8Section3_1_5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule18_listRule8Section3_1_5.conditions
      rule18_listRule8Section3_1_5.body rule18_listRule8Section3_1_5.result
      rule18_listRule8Section3_1_5.integrals := fun env h =>
  rubi315r8Nondeg_holdsF I P K lc oc ord env (by
    simp [rule18_listRule8Section3_1_5, CondF, DefinedF, evalF] at h
    simp [rule18_listRule8Section3_1_5_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule18_listRule8Section3_1_5_v2fractional_real :
    CRule.HoldsFX rule18_listRule8Section3_1_5.heads rule18_listRule8Section3_1_5 .real :=
  ⟨by simp [Supported, rule18_listRule8Section3_1_5.heads], fun E _ =>
    rule18_listRule8Section3_1_5_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule18_listRule8Section3_1_5_v2fractional_complex :
    CRule.HoldsFX rule18_listRule8Section3_1_5.heads rule18_listRule8Section3_1_5 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule18_listRule8Section3_1_5.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule18_listRule8Section3_1_5_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule4_listRule2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule4_listRule2.conditions
      rule4_listRule2.body rule4_listRule2.result
      rule4_listRule2.integrals := fun env h =>
  rubi314r2Nondeg_holdsF I P K lc env (by
    simp [rule4_listRule2, CondF, DefinedF, evalF] at h
    simp [rule4_listRule2_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule4_listRule2_v2fractional_real :
    CRule.HoldsFX rule4_listRule2.heads rule4_listRule2 .real :=
  ⟨by simp [Supported, rule4_listRule2.heads], fun E _ =>
    rule4_listRule2_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E) (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule4_listRule2_v2fractional_complex :
    CRule.HoldsFX rule4_listRule2.heads rule4_listRule2 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule4_listRule2.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule4_listRule2_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E) (.offLog E)

theorem rule4_listRule3Section3_1_5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule4_listRule3Section3_1_5.conditions
      rule4_listRule3Section3_1_5.body rule4_listRule3Section3_1_5.result
      rule4_listRule3Section3_1_5.integrals := fun env h =>
  rubi315r3Nondeg_holdsF I P K lc env (by
    simp [rule4_listRule3Section3_1_5, CondF, DefinedF, evalF] at h
    simp [rule4_listRule3Section3_1_5_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule4_listRule3Section3_1_5_v2fractional_real :
    CRule.HoldsFX rule4_listRule3Section3_1_5.heads rule4_listRule3Section3_1_5 .real :=
  ⟨by simp [Supported, rule4_listRule3Section3_1_5.heads], fun E _ =>
    rule4_listRule3Section3_1_5_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule4_listRule3Section3_1_5_v2fractional_complex :
    CRule.HoldsFX rule4_listRule3Section3_1_5.heads rule4_listRule3Section3_1_5 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule4_listRule3Section3_1_5.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule4_listRule3Section3_1_5_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E) (.offLog E)

theorem rule19_listRule13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule19_listRule13.conditions
      rule19_listRule13.body rule19_listRule13.result
      rule19_listRule13.integrals := fun env h =>
  rubi314r13Nondeg_holdsF I P K lc oc ord env (by
    simp [rule19_listRule13, CondF, DefinedF, evalF] at h
    simp [rule19_listRule13_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule19_listRule13_v2fractional_real :
    CRule.HoldsFX rule19_listRule13.heads rule19_listRule13 .real :=
  ⟨by simp [Supported, rule19_listRule13.heads], fun E _ =>
    rule19_listRule13_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule19_listRule13_v2fractional_complex :
    CRule.HoldsFX rule19_listRule13.heads rule19_listRule13 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule19_listRule13.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule19_listRule13_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule19_listRule9Section3_1_5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule19_listRule9Section3_1_5.conditions
      rule19_listRule9Section3_1_5.body rule19_listRule9Section3_1_5.result
      rule19_listRule9Section3_1_5.integrals := fun env h =>
  rubi315r9Nondeg_holdsF I P K lc oc ord env (by
    simp [rule19_listRule9Section3_1_5, CondF, DefinedF, evalF] at h
    simp [rule19_listRule9Section3_1_5_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule19_listRule9Section3_1_5_v2fractional_real :
    CRule.HoldsFX rule19_listRule9Section3_1_5.heads rule19_listRule9Section3_1_5 .real :=
  ⟨by simp [Supported, rule19_listRule9Section3_1_5.heads], fun E _ =>
    rule19_listRule9Section3_1_5_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule19_listRule9Section3_1_5_v2fractional_complex :
    CRule.HoldsFX rule19_listRule9Section3_1_5.heads rule19_listRule9Section3_1_5 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule19_listRule9Section3_1_5.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule19_listRule9Section3_1_5_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body rule15.result
      rule15.integrals := fun env h =>
  rubi314r10Nondeg_holdsF I P K lc oc ord env (by
    simp [rule15, CondF, DefinedF, evalF] at h
    simp [rule15_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    rule15_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule15.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule15_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule32_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule32.conditions
      rule32.body rule32.result
      rule32.integrals := fun env h =>
  rubi314r22Nondeg_holdsF I P K lc oc ord env (by
    simp [rule32, CondF, DefinedF, evalF] at h
    simp [rule32_nondegenerate, CondF, DefinedF, evalF]
    implied_conditions N)

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    rule32_holdsF _ _ (PowerCalc.realWith E) (LogCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule32.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule32_holdsF _ _ (Laws.offLog E).pow (LogCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

end OSR.Rubi.S3_1_4
