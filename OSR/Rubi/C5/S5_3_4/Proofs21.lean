module

public import OSR.Rubi.C5.S5_3_4.Proofs1
public import OSR.Rubi.C5.S5_3_4.Proofs2
public import OSR.Rubi.C5.S5_3_4.Proofs3
public import OSR.Rubi.C5.S5_3_4.Proofs4
public import OSR.Rubi.C5.S5_3_4.Proofs5
public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.NonzeroFactors

@[expose] public section

/-!
# Rubi section 5.3.4: rules over ℝ and, off the branch cuts of their arctangents, over ℂ
-/

namespace OSR.Rubi.S5_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ =>
    rubi534r5_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)
      Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule5.heads])
    (fun E _ => cutThin_arctan (by decide) (by decide)) fun E _ =>
      rubi534r5_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E)
        Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun E _ =>
    rubi534r7_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule11.heads])
    (fun E _ => cutThin_arctan (by decide) (by decide)) fun E _ =>
      rubi534r7_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E)

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ =>
    rubi534r8_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule12.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi534r8_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E)

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ =>
    cotPosQuad_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdPos.realWith E)
      (OrdCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule14.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      cotPosQuad_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdPos.offLog E)
        (OrdCalc.offLog E)

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads], fun E _ =>
    cotPowers_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdPos.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule16.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      cotPowers_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdPos.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    rubi534r26_holdsF _ _ (PowerCalc.realWith E) (HalfPow.realWith E) (InvCalc.realWith E)
      (ArctanCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule32.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi534r26_holdsF _ _ (Laws.offLog E).pow (HalfPow.offLog E) (invCalc_offLog E)
        (ArctanCalc.offLog E)

theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨by simp [Supported, rule36.heads], fun E _ =>
    rubi534r30_holdsF _ _ (PowerCalc.realWith E) (HalfPow.realWith E) (InvCalc.realWith E)
      (ArctanCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule36.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi534r30_holdsF _ _ (Laws.offLog E).pow (HalfPow.offLog E) (invCalc_offLog E)
        (ArctanCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads], fun E _ =>
    rubi534r32_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E)
      Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule38.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi534r32_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E)
        Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads], fun E _ =>
    cotNegQuad_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E)
      Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule34.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      cotNegQuad_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E)
        Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨by simp [Supported, rule51.heads], fun E _ =>
    rubi534r43_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule51.heads])
    (fun E _ => cutThin_arctan (by decide) (by decide)) fun E _ =>
      rubi534r43_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E)

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads], fun E _ =>
    rubi534r44_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule52.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi534r44_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E)

theorem rule72_v2fractional_real : CRule.HoldsFX rule72.heads rule72 .real :=
  ⟨by simp [Supported, rule72.heads], fun E _ =>
    cotNegQuadX2_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E)
      Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule72_v2fractional_complex : CRule.HoldsFX rule72.heads rule72 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule72.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      cotNegQuadX2_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E)
        Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule76_v2fractional_real : CRule.HoldsFX rule76.heads rule76 .real :=
  ⟨by simp [Supported, rule76.heads], fun E _ =>
    cotQuadBalance_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E)
      Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule76_v2fractional_complex : CRule.HoldsFX rule76.heads rule76 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule76.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      cotQuadBalance_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E)
        Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule78_v2fractional_real : CRule.HoldsFX rule78.heads rule78 .real :=
  ⟨by simp [Supported, rule78.heads], fun E _ =>
    cotPowerBalance_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E)
      Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule78_v2fractional_complex : CRule.HoldsFX rule78.heads rule78 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule78.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      cotPowerBalance_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E)
        Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule65_v2fractional_real : CRule.HoldsFX rule65.heads rule65 .real :=
  ⟨by simp [Supported, rule65.heads], fun E _ =>
    rubi534r57_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule65_v2fractional_complex : CRule.HoldsFX rule65.heads rule65 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule65.heads])
    (fun E _ => cutThin_arctan (by decide) (by decide)) fun E _ =>
      rubi534r57_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E)

theorem rule66_v2fractional_real : CRule.HoldsFX rule66.heads rule66 .real :=
  ⟨by simp [Supported, rule66.heads], fun E _ =>
    rubi534r58_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule66_v2fractional_complex : CRule.HoldsFX rule66.heads rule66 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule66.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi534r58_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E)

theorem rule89_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (h1 : InvCalc I) (h2 : ArctanCalc I) (h3 : OrdCalc I)
    (h4 : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule89.conditions
      rule89.body rule89.result
      rule89.integrals := fun env h t hF => by
  have H := rubi534r81Nondeg_holdsF I P K h1 h2 h3 h4 env (by
    simp [rule89, CondF, DefinedF, evalF, K.pow_two] at h
    have m0 := (h4.1 _ h.2.2.1).1
    simp [rule89_nondegenerate, CondF, DefinedF, evalF, K.pow_two]
    tauto) t hF
  refine ⟨H.1, fun Φ hΦ => ?_⟩
  obtain ⟨d1, d2⟩ := H.2 Φ hΦ
  refine ⟨d1.mono fun v hv => ?_, d2.congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · simp only [rule89, rule89_nondegenerate, DefinedF, true_and, and_assoc] at hv ⊢
    exact hv
  · simp only [rule89, rule89_nondegenerate, evalF]
    ring

theorem rule89_v2fractional_real : CRule.HoldsFX rule89.heads rule89 .real :=
  ⟨by simp [Supported, rule89.heads], fun E _ =>
    rule89_holdsF _ _ (PowerCalc.realWith E) (InvCalc.realWith E) (ArctanCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule89_v2fractional_complex : CRule.HoldsFX rule89.heads rule89 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule89.heads])
    (fun E _ => cutThin_arctan (by decide) (by decide)) fun E _ =>
      rule89_holdsF _ _ (Laws.offLog E).pow (invCalc_offLog E) (ArctanCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule97_v2fractional_real : CRule.HoldsFX rule97.heads rule97 .real :=
  ⟨by simp [Supported, rule97.heads], fun E _ =>
    rubi534r89_holdsF _ _ (PowerCalc.realWith E) (InvCalc.realWith E) (ArctanCalc.realWith E)
      (OrdCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule97_v2fractional_complex : CRule.HoldsFX rule97.heads rule97 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule97.heads])
    (fun E _ => cutThin_arctan (by decide) (by decide)) fun E _ =>
      rubi534r89_holdsF _ _ (Laws.offLog E).pow (invCalc_offLog E) (ArctanCalc.offLog E)
        (OrdCalc.offLog E)

theorem rule99_v2fractional_real : CRule.HoldsFX rule99.heads rule99 .real :=
  ⟨by simp [Supported, rule99.heads], fun E _ =>
    rubi534r91_holdsF _ _ (PowerCalc.realWith E) (InvCalc.realWith E) (ArctanCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule99_v2fractional_complex : CRule.HoldsFX rule99.heads rule99 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule99.heads])
    (fun E _ => cutThin_arctan (by decide) (by decide)) fun E _ =>
      rubi534r91_holdsF _ _ (Laws.offLog E).pow (invCalc_offLog E) (ArctanCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule90_v2fractional_real : CRule.HoldsFX rule90.heads rule90 .real :=
  ⟨by simp [Supported, rule90.heads], fun E _ =>
    cotRootWeight_holdsF _ _ (PowerCalc.realWith E) (InvCalc.realWith E) (ArctanCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule90_v2fractional_complex : CRule.HoldsFX rule90.heads rule90 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule90.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      cotRootWeight_holdsF _ _ (Laws.offLog E).pow (invCalc_offLog E) (ArctanCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule98_v2fractional_real : CRule.HoldsFX rule98.heads rule98 .real :=
  ⟨by simp [Supported, rule98.heads], fun E _ =>
    cotRootInverse_holdsF _ _ (PowerCalc.realWith E) (InvCalc.realWith E) (ArctanCalc.realWith E)
      (OrdCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule98_v2fractional_complex : CRule.HoldsFX rule98.heads rule98 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule98.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      cotRootInverse_holdsF _ _ (Laws.offLog E).pow (invCalc_offLog E) (ArctanCalc.offLog E)
        (OrdCalc.offLog E)

theorem rule100_v2fractional_real : CRule.HoldsFX rule100.heads rule100 .real :=
  ⟨by simp [Supported, rule100.heads], fun E _ =>
    cotRootRaise_holdsF _ _ (PowerCalc.realWith E) (InvCalc.realWith E) (ArctanCalc.realWith E)
      (OrdCalc.realWith E) Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule100_v2fractional_complex : CRule.HoldsFX rule100.heads rule100 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule100.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      cotRootRaise_holdsF _ _ (Laws.offLog E).pow (invCalc_offLog E) (ArctanCalc.offLog E)
        (OrdCalc.offLog E) Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule102_v2fractional_real : CRule.HoldsFX rule102.heads rule102 .real :=
  ⟨by simp [Supported, rule102.heads], fun E _ =>
    cotLowerTwo_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E)
      Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule102_v2fractional_complex : CRule.HoldsFX rule102.heads rule102 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule102.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      cotLowerTwo_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E)
        Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule87_v2fractional_real : CRule.HoldsFX rule87.heads rule87 .real :=
  ⟨by simp [Supported, rule87.heads], fun E _ =>
    rubi534r79_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule87_v2fractional_complex : CRule.HoldsFX rule87.heads rule87 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule87.heads])
    (fun E _ => cutThin_arctan (by decide) (by decide)) fun E _ =>
      rubi534r79_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E)

theorem rule88_v2fractional_real : CRule.HoldsFX rule88.heads rule88 .real :=
  ⟨by simp [Supported, rule88.heads], fun E _ =>
    rubi534r80_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule88_v2fractional_complex : CRule.HoldsFX rule88.heads rule88 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule88.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi534r80_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E)

theorem rule103_v2fractional_real : CRule.HoldsFX rule103.heads rule103 .real :=
  ⟨by simp [Supported, rule103.heads], fun E _ =>
    rubi534r95_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)
      Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule103_v2fractional_complex : CRule.HoldsFX rule103.heads rule103 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule103.heads])
    (fun E _ => cutThin_arctan (by decide) (by decide)) fun E _ =>
      rubi534r95_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E)
        Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule104_v2fractional_real : CRule.HoldsFX rule104.heads rule104 .real :=
  ⟨by simp [Supported, rule104.heads], fun E _ =>
    cotRaiseTwo_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)
      Toolkit.real_ne_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule104_v2fractional_complex : CRule.HoldsFX rule104.heads rule104 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule104.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      cotRaiseTwo_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E)
        Toolkit.complex_ne_of_one_lt_or_lt_neg_one

theorem rule121_v2fractional_real : CRule.HoldsFX rule121.heads rule121 .real :=
  ⟨by simp [Supported, rule121.heads], fun E _ =>
    rubi534r109_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule121_v2fractional_complex : CRule.HoldsFX rule121.heads rule121 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule121.heads])
    (fun E _ => cutThin_arctan (by decide) (by decide)) fun E _ =>
      rubi534r109_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E)

theorem rule122_v2fractional_real : CRule.HoldsFX rule122.heads rule122 .real :=
  ⟨by simp [Supported, rule122.heads], fun E _ =>
    rubi534r110_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (OrdCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule122_v2fractional_complex : CRule.HoldsFX rule122.heads rule122 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule122.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi534r110_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (OrdCalc.offLog E)

end OSR.Rubi.S5_3_4
