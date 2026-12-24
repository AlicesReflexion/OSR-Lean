module

public import OSR.Rubi.C5.S5_3_7.Proofs1
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.NonzeroFactors

@[expose] public section

/-!
# Rubi section 5.3.7: rules over ℝ and, off their branch cuts, over ℂ
-/

namespace OSR.Rubi.S5_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rule17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (h1 : InvCalc I) (h2 : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule17.conditions
      rule17.body rule17.result
      rule17.integrals := fun env h t hF => by
  have H := rubi537r17Nondeg_holdsF I P K h1 h2 env (by
    simp [rule17, CondF, DefinedF, evalF] at h
    simp [rule17_nondegenerate, CondF, DefinedF, evalF]
    casesm* _ ∧ _
    (repeat' apply And.intro) <;> first
      | assumption
      | exact add_ne_zero_of_ne_neg (by assumption)) t hF
  refine ⟨H.1, fun Φ hΦ => ?_⟩
  obtain ⟨d1, d2⟩ := H.2 Φ hΦ
  refine ⟨d1.mono fun v hv => ?_, d2.congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · simp only [rule17, rule17_nondegenerate, DefinedF, true_and, and_assoc] at hv ⊢
    exact hv
  · simp only [rule17, rule17_nondegenerate, evalF]
    ring

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ =>
    rule17_holdsF _ _ (PowerCalc.realWith E) (InvCalc.realWith E) (ArctanCalc.realWith E)⟩

theorem rule17_square (E : Ext ℂ) (env : String → ℂ)
    (h : ∀ c ∈ rule17.conditions, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) :
    env "b" + env "c" ^ 2 = 0 := by
  have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rule17])
  simpa [CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_two] using H

/-- Off the branch cuts, over ℂ. -/
theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule17.heads])
    (fun E _ => cutThin_arctan_sqrt (cs := rule17.conditions) (a := "a")
      (b := "b") (c := "c") (by decide) (by decide) (by decide)
      (rule17_square E) (by decide)) fun E _ =>
      rule17_holdsF _ _ (Laws.offLog E).pow (invCalc_offLog E) (ArctanCalc.offLog E)

theorem rule18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (h1 : InvCalc I) (h2 : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule18.conditions
      rule18.body rule18.result
      rule18.integrals := fun env h =>
  rubi537r18Nondeg_holdsF I P K h1 h2 env (by
    simp [rule18, CondF, DefinedF, evalF] at h
    simp [rule18_nondegenerate, CondF, DefinedF, evalF]
    casesm* _ ∧ _
    (repeat' apply And.intro) <;> first
      | assumption
      | exact add_ne_zero_of_ne_neg (by assumption))

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ =>
    rule18_holdsF _ _ (PowerCalc.realWith E) (InvCalc.realWith E) (ArctanCalc.realWith E)⟩

theorem rule18_square (E : Ext ℂ) (env : String → ℂ)
    (h : ∀ c ∈ rule18.conditions, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) :
    env "b" + env "c" ^ 2 = 0 := by
  have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rule18])
  simpa [CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_two] using H

/-- Off the branch cuts, over ℂ. -/
theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule18.heads])
    (fun E _ => cutThin_arctan_sqrt_inv (cs := rule18.conditions) (a := "a")
      (b := "b") (c := "c") (by decide) (by decide) (by decide)
      (rule18_square E) (by decide)) fun E _ =>
      rule18_holdsF _ _ (Laws.offLog E).pow (invCalc_offLog E) (ArctanCalc.offLog E)

theorem rule21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (h1 : InvCalc I) (h2 : ArctanCalc I) :
    AntiderivHoldsUnderF I P "x" rule21.conditions
      rule21.body rule21.result := fun env h =>
  rubi537r21Nondeg_holdsF I P K h1 h2 env (by
    simp [rule21, CondF, DefinedF, evalF] at h
    simp [rule21_nondegenerate, CondF, DefinedF, evalF]
    casesm* _ ∧ _
    (repeat' apply And.intro) <;> first
      | assumption
      | exact add_ne_zero_of_ne_neg (by assumption))

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ =>
    rule21_holdsF _ _ (PowerCalc.realWith E) (InvCalc.realWith E) (ArctanCalc.realWith E)⟩

theorem rule21_square (E : Ext ℂ) (env : String → ℂ)
    (h : ∀ c ∈ rule21.conditions, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) :
    env "b" + env "c" ^ 2 = 0 := by
  have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rule21])
  simpa [CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_two] using H

/-- Off the branch cuts, over ℂ. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule21.heads])
    (fun E _ => cutThin_arctan_sqrt (cs := rule21.conditions) (a := "a")
      (b := "b") (c := "c") (by decide) (by decide) (by decide)
      (rule21_square E) (by decide)) fun E _ =>
      rule21_holdsF _ _ (Laws.offLog E).pow (invCalc_offLog E) (ArctanCalc.offLog E)

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ =>
    cotRadicalPower_holdsF _ _ (PowerCalc.realWith E) (InvCalc.realWith E) (ArctanCalc.realWith E)⟩

theorem rule22_square (E : Ext ℂ) (env : String → ℂ)
    (h : ∀ c ∈ rule22.conditions, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) :
    env "b" + env "c" ^ 2 = 0 := by
  have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rule22])
  simpa [CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_two] using H

/-- Off the branch cuts, over ℂ. -/
theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule22.heads])
    (fun E _ => cutThin_arctan_sqrt_inv (cs := rule22.conditions) (a := "a")
      (b := "b") (c := "c") (by decide) (by decide) (by decide)
      (rule22_square E) (by decide)) fun E _ =>
      cotRadicalPower_holdsF _ _ (Laws.offLog E).pow (invCalc_offLog E) (ArctanCalc.offLog E)

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun E _ =>
    rubi537r23_holdsF _ _ (PowerCalc.realWith E) (InvCalc.realWith E) (ArctanCalc.realWith E)⟩

theorem rule23_square (E : Ext ℂ) (env : String → ℂ)
    (h : ∀ c ∈ rule23.conditions, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) :
    env "b" + env "c" ^ 2 = 0 := by
  have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rule23])
  simpa [CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_two] using H

/-- Off the branch cuts, over ℂ. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule23.heads])
    (fun E _ => cutThin_arctan_sqrt (cs := rule23.conditions) (a := "a")
      (b := "b") (c := "c") (by decide) (by decide) (by decide)
      (rule23_square E) (by decide)) fun E _ =>
      rubi537r23_holdsF _ _ (Laws.offLog E).pow (invCalc_offLog E) (ArctanCalc.offLog E)

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads], fun E _ =>
    cotRootRatio_holdsF _ _ (PowerCalc.realWith E) (InvCalc.realWith E) (ArctanCalc.realWith E)⟩

theorem rule24_square (E : Ext ℂ) (env : String → ℂ)
    (h : ∀ c ∈ rule24.conditions, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) :
    env "b" + env "c" ^ 2 = 0 := by
  have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rule24])
  simpa [CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_two] using H

/-- Off the branch cuts, over ℂ. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule24.heads])
    (fun E _ => cutThin_arctan_sqrt_inv (cs := rule24.conditions) (a := "a")
      (b := "b") (c := "c") (by decide) (by decide) (by decide)
      (rule24_square E) (by decide)) fun E _ =>
      cotRootRatio_holdsF _ _ (Laws.offLog E).pow (invCalc_offLog E) (ArctanCalc.offLog E)

end OSR.Rubi.S5_3_7
