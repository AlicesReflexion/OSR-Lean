module

public import OSR.Rubi.C5.S5_3_4.Proofs1
public import OSR.Rubi.C5.S5_3_4.Proofs2
public import OSR.Rubi.C5.S5_3_4.Proofs3
public import OSR.Rubi.C5.S5_3_4.Proofs4
public import OSR.Rubi.C5.S5_3_4.Proofs5
public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Toolkit.NonzeroFactors

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi.S5_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (N : OrderNe I) :
    AntiderivHoldsUnderF I P "x" rule21.conditions
      rule21.body rule21.result := fun env h =>
  rubi534r15Nondeg_holdsF I P K atc env (by
    simp [rule21, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule21_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ =>
    rule21_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule21.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule21_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (.offLog E)

theorem rule22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (N : OrderNe I) :
    AntiderivHoldsUnderF I P "x" rule22.conditions
      rule22.body rule22.result := fun env h =>
  rubi534r16Nondeg_holdsF I P K atc env (by
    simp [rule22, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule22_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ =>
    rule22_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule22.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule22_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (.offLog E)

theorem rule111_listRule103_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule111_listRule103.conditions
      rule111_listRule103.body rule111_listRule103.result
      rule111_listRule103.integrals := fun env h =>
  rubi534r103Nondeg_holdsF I P K atc env (by
    simp [rule111_listRule103, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule111_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule111_listRule103_v2fractional_real :
    CRule.HoldsFX rule111_listRule103.heads rule111_listRule103 .real :=
  ⟨by simp [Supported, rule111_listRule103.heads], fun E _ =>
    rule111_listRule103_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule111_listRule103_v2fractional_complex :
    CRule.HoldsFX rule111_listRule103.heads rule111_listRule103 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule111_listRule103.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule111_listRule103_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (.offLog E)

theorem rule29_listRule23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule29_listRule23.conditions
      rule29_listRule23.body rule29_listRule23.result
      rule29_listRule23.integrals := fun env h =>
  rubi534r23Nondeg_holdsF I P K atc oc env (by
    simp [rule29_listRule23, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule29_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule29_listRule23_v2fractional_real :
    CRule.HoldsFX rule29_listRule23.heads rule29_listRule23 .real :=
  ⟨by simp [Supported, rule29_listRule23.heads], fun E _ =>
    rule29_listRule23_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule29_listRule23_v2fractional_complex :
    CRule.HoldsFX rule29_listRule23.heads rule29_listRule23 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule29_listRule23.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule29_listRule23_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E)
        (.offLog E)

theorem rule30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule30.conditions
      rule30.body rule30.result
      rule30.integrals := fun env h =>
  rubi534r24Nondeg_holdsF I P K atc oc env (by
    simp [rule30, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule30_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads], fun E _ =>
    rule30_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule30.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule30_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E) (.offLog E)

theorem rule73_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule73.conditions
      rule73.body rule73.result
      rule73.integrals := fun env h =>
  rubi534r65Nondeg_holdsF I P K atc oc env (by
    simp [rule73, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule73_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule73_v2fractional_real : CRule.HoldsFX rule73.heads rule73 .real :=
  ⟨by simp [Supported, rule73.heads], fun E _ =>
    rule73_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule73_v2fractional_complex : CRule.HoldsFX rule73.heads rule73 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule73.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule73_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E) (.offLog E)

theorem rule74_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule74.conditions
      rule74.body rule74.result
      rule74.integrals := fun env h =>
  rubi534r66Nondeg_holdsF I P K atc oc env (by
    simp [rule74, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule74_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule74_v2fractional_real : CRule.HoldsFX rule74.heads rule74 .real :=
  ⟨by simp [Supported, rule74.heads], fun E _ =>
    rule74_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule74_v2fractional_complex : CRule.HoldsFX rule74.heads rule74 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule74.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule74_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E) (.offLog E)

theorem rule54_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule54.conditions
      rule54.body rule54.result
      rule54.integrals := fun env h =>
  rubi534r46Nondeg_holdsF I P K atc oc ord env (by
    simp [rule54, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule54_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real :=
  ⟨by simp [Supported, rule54.heads], fun E _ =>
    rule54_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule54.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule54_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule55_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule55.conditions
      rule55.body rule55.result
      rule55.integrals := fun env h =>
  rubi534r47Nondeg_holdsF I P K atc oc ord env (by
    simp [rule55, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule55_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule55_v2fractional_real : CRule.HoldsFX rule55.heads rule55 .real :=
  ⟨by simp [Supported, rule55.heads], fun E _ =>
    rule55_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule55.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule55_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule56_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule56.conditions
      rule56.body rule56.result
      rule56.integrals := fun env h =>
  rubi534r48Nondeg_holdsF I P K atc oc ord env (by
    simp [rule56, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule56_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule56_v2fractional_real : CRule.HoldsFX rule56.heads rule56 .real :=
  ⟨by simp [Supported, rule56.heads], fun E _ =>
    rule56_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule56_v2fractional_complex : CRule.HoldsFX rule56.heads rule56 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule56.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule56_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule112_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule112.conditions
      rule112.body rule112.result
      rule112.integrals := fun env h =>
  rubi534r104Nondeg_holdsF I P K atc env (by
    simp [rule112, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule112_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule112_v2fractional_real : CRule.HoldsFX rule112.heads rule112 .real :=
  ⟨by simp [Supported, rule112.heads], fun E _ =>
    rule112_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule112_v2fractional_complex : CRule.HoldsFX rule112.heads rule112 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule112.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule112_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (.offLog E)

theorem rule15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body rule15.result
      rule15.integrals := fun env h =>
  rubi534r11Nondeg_holdsF I P K atc oc ord env (by
    simp [rule15, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule15_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    rule15_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule15.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule15_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule33.conditions
      rule33.body rule33.result
      rule33.integrals := fun env h =>
  rubi534r27Nondeg_holdsF I P K atc ord env (by
    simp [rule33, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule33_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun E _ =>
    rule33_holdsF _ _ (PowerCalc.realWith E)
      (ArctanCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule33.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule33_holdsF _ _ (Laws.offLog E).pow
        (ArctanCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule37_listRule31_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule37_listRule31.conditions
      rule37_listRule31.body rule37_listRule31.result
      rule37_listRule31.integrals := fun env h =>
  rubi534r31Nondeg_holdsF I P K atc ord env (by
    simp [rule37_listRule31, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule37_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule37_listRule31_v2fractional_real :
    CRule.HoldsFX rule37_listRule31.heads rule37_listRule31 .real :=
  ⟨by simp [Supported, rule37_listRule31.heads], fun E _ =>
    rule37_listRule31_holdsF _ _ (PowerCalc.realWith E)
      (ArctanCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule37_listRule31_v2fractional_complex :
    CRule.HoldsFX rule37_listRule31.heads rule37_listRule31 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule37_listRule31.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule37_listRule31_holdsF _ _ (Laws.offLog E).pow
        (ArctanCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule67_listRule59_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule67_listRule59.conditions
      rule67_listRule59.body rule67_listRule59.result
      rule67_listRule59.integrals := fun env h =>
  rubi534r59Nondeg_holdsF I P K atc oc env (by
    simp [rule67_listRule59, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule67_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule67_listRule59_v2fractional_real :
    CRule.HoldsFX rule67_listRule59.heads rule67_listRule59 .real :=
  ⟨by simp [Supported, rule67_listRule59.heads], fun E _ =>
    rule67_listRule59_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule67_listRule59_v2fractional_complex :
    CRule.HoldsFX rule67_listRule59.heads rule67_listRule59 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule67_listRule59.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule67_listRule59_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E)
        (.offLog E)

theorem rule68_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule68.conditions
      rule68.body rule68.result
      rule68.integrals := fun env h =>
  rubi534r60Nondeg_holdsF I P K atc oc env (by
    simp [rule68, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule68_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule68_v2fractional_real : CRule.HoldsFX rule68.heads rule68 .real :=
  ⟨by simp [Supported, rule68.heads], fun E _ =>
    rule68_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule68_v2fractional_complex : CRule.HoldsFX rule68.heads rule68 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule68.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule68_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E) (.offLog E)

theorem rule70_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule70.conditions
      rule70.body rule70.result
      rule70.integrals := fun env h =>
  rubi534r62Nondeg_holdsF I P K atc ord env (by
    simp [rule70, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule70_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule70_v2fractional_real : CRule.HoldsFX rule70.heads rule70 .real :=
  ⟨by simp [Supported, rule70.heads], fun E _ =>
    rule70_holdsF _ _ (PowerCalc.realWith E)
      (ArctanCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule70_v2fractional_complex : CRule.HoldsFX rule70.heads rule70 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule70.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule70_holdsF _ _ (Laws.offLog E).pow
        (ArctanCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule71_listRule63_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule71_listRule63.conditions
      rule71_listRule63.body rule71_listRule63.result
      rule71_listRule63.integrals := fun env h =>
  rubi534r63Nondeg_holdsF I P K atc ord env (by
    simp [rule71_listRule63, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule71_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule71_listRule63_v2fractional_real :
    CRule.HoldsFX rule71_listRule63.heads rule71_listRule63 .real :=
  ⟨by simp [Supported, rule71_listRule63.heads], fun E _ =>
    rule71_listRule63_holdsF _ _ (PowerCalc.realWith E)
      (ArctanCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule71_listRule63_v2fractional_complex :
    CRule.HoldsFX rule71_listRule63.heads rule71_listRule63 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule71_listRule63.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule71_listRule63_holdsF _ _ (Laws.offLog E).pow
        (ArctanCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule75_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule75.conditions
      rule75.body rule75.result
      rule75.integrals := fun env h =>
  rubi534r67Nondeg_holdsF I P K atc ord env (by
    simp [rule75, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule75_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule75_v2fractional_real : CRule.HoldsFX rule75.heads rule75 .real :=
  ⟨by simp [Supported, rule75.heads], fun E _ =>
    rule75_holdsF _ _ (PowerCalc.realWith E)
      (ArctanCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule75_v2fractional_complex : CRule.HoldsFX rule75.heads rule75 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule75.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule75_holdsF _ _ (Laws.offLog E).pow
        (ArctanCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule77_listRule69_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule77_listRule69.conditions
      rule77_listRule69.body rule77_listRule69.result
      rule77_listRule69.integrals := fun env h =>
  rubi534r69Nondeg_holdsF I P K atc ord env (by
    simp [rule77_listRule69, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule77_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule77_listRule69_v2fractional_real :
    CRule.HoldsFX rule77_listRule69.heads rule77_listRule69 .real :=
  ⟨by simp [Supported, rule77_listRule69.heads], fun E _ =>
    rule77_listRule69_holdsF _ _ (PowerCalc.realWith E)
      (ArctanCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule77_listRule69_v2fractional_complex :
    CRule.HoldsFX rule77_listRule69.heads rule77_listRule69 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule77_listRule69.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule77_listRule69_holdsF _ _ (Laws.offLog E).pow
        (ArctanCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one (.offLog E)

theorem rule81_listRule73_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule81_listRule73.conditions
      rule81_listRule73.body rule81_listRule73.result
      rule81_listRule73.integrals := fun env h =>
  rubi534r73Nondeg_holdsF I P K atc oc env (by
    simp [rule81_listRule73, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule81_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule81_listRule73_v2fractional_real :
    CRule.HoldsFX rule81_listRule73.heads rule81_listRule73 .real :=
  ⟨by simp [Supported, rule81_listRule73.heads], fun E _ =>
    rule81_listRule73_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule81_listRule73_v2fractional_complex :
    CRule.HoldsFX rule81_listRule73.heads rule81_listRule73 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule81_listRule73.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule81_listRule73_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E)
        (.offLog E)

theorem rule82_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule82.conditions
      rule82.body rule82.result
      rule82.integrals := fun env h =>
  rubi534r74Nondeg_holdsF I P K atc oc env (by
    simp [rule82, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule82_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule82_v2fractional_real : CRule.HoldsFX rule82.heads rule82 .real :=
  ⟨by simp [Supported, rule82.heads], fun E _ =>
    rule82_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule82_v2fractional_complex : CRule.HoldsFX rule82.heads rule82 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule82.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule82_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E) (.offLog E)

theorem rule13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule13.conditions
      rule13.body rule13.result
      rule13.integrals := fun env h =>
  rubi534r9Nondeg_holdsF I P K atc oc env (by
    simp [rule13, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rule13_nondegenerate, CondF, DefinedF, evalF, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    rule13_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)
      (.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule13.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule13_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E) (.offLog E)

end OSR.Rubi.S5_3_4
