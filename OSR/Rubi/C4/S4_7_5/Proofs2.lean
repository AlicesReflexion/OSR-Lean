module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_5.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.TrigExcluded
public import OSR.Toolkit.TrigUnknown

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_5

/-! An unknown function of a trigonometric or hyperbolic function. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule17_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) (hO : ∀ u, OpenFnAt (I.fn .sinh) u) :
    AntiderivSubstHoldsF I P rule17.x rule17.conditions rule17.body rule17.result
      rule17.integrals rule17.substs :=
  antiderivSubstHoldsF_unknown_one K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor (.sinh A) hO (fun _ _ => rfl) (by field_simp)⟩

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ =>
    rule17_substF (PowerCalc.realWith E) (FunCalc.realWith E) (OpenFnAt.real_sinh E)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun E _ =>
    rule17_substF (PowerCalc.complexWith E) (FunCalc.complexWith E) (OpenFnAt.complex_sinh E)⟩

theorem rule18_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule18.HoldsShapeF I P :=
  away_unknown_one K (.sinh A) A.cosh_ne_of_sinh (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => ⟨h, A.sinh_def _⟩) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.away_cofactor (.cosh A) (fun _ _ => rfl) (by field_simp)⟩

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ =>
    rule18_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun E _ =>
    rule18_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule21_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) (hO : ∀ u, OpenFnAt (I.fn .sinh) u) :
    AntiderivSubstHoldsF I P rule21.x rule21.conditions rule21.body rule21.result
      rule21.integrals rule21.substs :=
  antiderivSubstHoldsF_unknown K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_ratio K (.sinh A) hO (fun _ _ h => ⟨A.coth_ne _ h.2, A.coth_eq
      _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ =>
    rule21_substF (PowerCalc.realWith E) (FunCalc.realWith E) (OpenFnAt.real_sinh E)⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads], fun E _ =>
    rule21_substF (PowerCalc.complexWith E) (FunCalc.complexWith E) (OpenFnAt.complex_sinh E)⟩

theorem rule22_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule22.HoldsShapeF I P :=
  away_unknown K (.sinh A) A.cosh_ne_of_sinh (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => ⟨h, A.sinh_def _⟩) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.away_ratio K (.cosh A) (fun _ _ => rfl) (fun _ _ h => ⟨A.tanh_ne _
      h.2, A.tanh_eq _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ =>
    rule22_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads], fun E _ =>
    rule22_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule24_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule24.x rule24.conditions rule24.body rule24.result
      rule24.integrals rule24.substs :=
  antiderivSubstHoldsF_unknown_one K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_square (μ := 1) (.tan A) (fun _ _ h => h.2) (A.tan_inv_square K)
      (by field_simp)⟩

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads], fun E _ =>
    rule24_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads], fun E _ =>
    rule24_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule26_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule26.x rule26.conditions rule26.body rule26.result
      rule26.integrals rule26.substs :=
  antiderivSubstHoldsF_unknown_one K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.mul (.int (-1)) s) (.inv K (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_square (μ := 1) (.cot A) (fun _ _ h => h.2) (A.cot_inv_square K)
      (by
          push_cast
          field_simp)
      ⟩

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads], fun E _ =>
    rule26_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads], fun E _ =>
    rule26_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule27_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule27.x rule27.conditions rule27.body rule27.result
      rule27.integrals rule27.substs :=
  antiderivSubstHoldsF_unknown_one K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_square (μ := 1) (.tanh A) (fun _ _ h => h.2) (A.tanh_square K)
      (by field_simp)⟩

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ =>
    rule27_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ =>
    rule27_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule28_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule28.x rule28.conditions rule28.body rule28.result
      rule28.integrals rule28.substs :=
  antiderivSubstHoldsF_unknown_one K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.mul (.int (-1)) s) (.inv K (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_square (μ := -1) (.coth A) (fun _ _ h => h.2) (A.coth_square K)
      (by
          push_cast
          field_simp)
      ⟩

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun E _ =>
    rule28_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads], fun E _ =>
    rule28_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule31_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule31.x rule31.conditions rule31.body rule31.result
      rule31.integrals rule31.substs :=
  antiderivSubstHoldsF_unknown K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, env "n" = n := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun _
      => (I.toInt?_eq _ _).1
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_reciprocal K (.tanh A) (by decide) hn (fun _ _ h => h.2) (fun _
      _ => A.coth_inv _) (s.quadratic_neg K (by simp)) (by
          have hδn := zpow_ne_zero n hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads], fun E _ =>
    rule31_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads], fun E _ =>
    rule31_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule32_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule32.x rule32.conditions rule32.body rule32.result
      rule32.integrals rule32.substs :=
  antiderivSubstHoldsF_unknown K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, env "n" = n := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun _
      => (I.toInt?_eq _ _).1
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_reciprocal K (.coth A) (by decide) hn (fun _ _ h => h.2) (fun _
      _ => A.tanh_inv _) (s.quadratic_neg K (by simp)) (by
          have hδn := zpow_ne_zero n hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    rule32_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    rule32_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule33_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule33.x rule33.conditions rule33.body rule33.result
      rule33.integrals rule33.substs :=
  antiderivSubstHoldsF_unknown_alone K (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_alone K (.cot A) (fun _ _ h => h.2) (s.quadratic K (by simp))
      (by
          push_cast
          field_simp)
      ⟩

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun E _ =>
    rule33_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads], fun E _ =>
    rule33_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule34_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule34.x rule34.conditions rule34.body rule34.result
      rule34.integrals rule34.substs :=
  antiderivSubstHoldsF_unknown_alone K (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_alone K (.tan A) (fun _ _ h => h.2) (s.quadratic K (by simp))
      (by field_simp)⟩

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads], fun E _ =>
    rule34_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads], fun E _ =>
    rule34_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule39_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) (hO : ∀ u, OpenFnAt (I.fn .sinh) u) :
    AntiderivSubstHoldsF I P rule39.x rule39.conditions rule39.body rule39.result
      rule39.integrals rule39.substs :=
  antiderivSubstHoldsF_unknown_one K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor (.sinh A) hO (fun _ _ => rfl) (by field_simp)⟩

theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads], fun E _ =>
    rule39_substF (PowerCalc.realWith E) (FunCalc.realWith E) (OpenFnAt.real_sinh E)⟩

theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨by simp [Supported, rule39.heads], fun E _ =>
    rule39_substF (PowerCalc.complexWith E) (FunCalc.complexWith E) (OpenFnAt.complex_sinh E)⟩

theorem rule40_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule40.HoldsShapeF I P :=
  away_unknown_one K (.sinh A) A.cosh_ne_of_sinh (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => ⟨h, A.sinh_def _⟩) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.away_cofactor (.cosh A) (fun _ _ => rfl) (by field_simp)⟩

theorem rule40_v2fractional_real : CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨by simp [Supported, rule40.heads], fun E _ =>
    rule40_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨by simp [Supported, rule40.heads], fun E _ =>
    rule40_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule43_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) (hO : ∀ u, OpenFnAt (I.fn .sinh) u) :
    AntiderivSubstHoldsF I P rule43.x rule43.conditions rule43.body rule43.result
      rule43.integrals rule43.substs :=
  antiderivSubstHoldsF_unknown K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_ratio K (.sinh A) hO (fun _ _ h => ⟨A.coth_ne _ h.2, A.coth_eq
      _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun E _ =>
    rule43_substF (PowerCalc.realWith E) (FunCalc.realWith E) (OpenFnAt.real_sinh E)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads], fun E _ =>
    rule43_substF (PowerCalc.complexWith E) (FunCalc.complexWith E) (OpenFnAt.complex_sinh E)⟩

theorem rule44_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule44.HoldsShapeF I P :=
  away_unknown K (.sinh A) A.cosh_ne_of_sinh (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => ⟨h, A.sinh_def _⟩) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.away_ratio K (.cosh A) (fun _ _ => rfl) (fun _ _ h => ⟨A.tanh_ne _
      h.2, A.tanh_eq _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨by simp [Supported, rule44.heads], fun E _ =>
    rule44_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨by simp [Supported, rule44.heads], fun E _ =>
    rule44_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule49_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule49.x rule49.conditions rule49.body rule49.result
      rule49.integrals rule49.substs :=
  antiderivSubstHoldsF_unknown K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := odd_param K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_odd K (.sinh A) (by decide) hn (fun _ _ => rfl) (fun _ h => ⟨h,
      rfl⟩) (s.quadratic K (by simp)) (.halfPred K (by decide) (by decide) hn) (by field_simp)⟩

theorem rule49_v2fractional_real : CRule.HoldsFX rule49.heads rule49 .real :=
  ⟨by simp [Supported, rule49.heads], fun E _ =>
    rule49_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule49_v2fractional_complex : CRule.HoldsFX rule49.heads rule49 .complex :=
  ⟨by simp [Supported, rule49.heads], fun E _ =>
    rule49_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule50_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule50.x rule50.conditions rule50.body rule50.result
      rule50.integrals rule50.substs :=
  antiderivSubstHoldsF_unknown K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := odd_param K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_odd K (.sinh A) (G := fun u => (I.fn .cosh u)⁻¹) (by decide) hn
      (fun _ _ => A.sech_eq _) (fun _ h => ⟨fun h0 => h (by simp only [h0, inv_zero]), by rw
      [inv_zpow', show 2 * (-j - 1) + 1 = -(2 * j + 1) by ring]⟩) (s.quadratic K (by simp))
      (.halfPred_neg K (by decide) (by decide) hn) (by field_simp)⟩

theorem rule50_v2fractional_real : CRule.HoldsFX rule50.heads rule50 .real :=
  ⟨by simp [Supported, rule50.heads], fun E _ =>
    rule50_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule50_v2fractional_complex : CRule.HoldsFX rule50.heads rule50 .complex :=
  ⟨by simp [Supported, rule50.heads], fun E _ =>
    rule50_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule51_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule51.x rule51.conditions rule51.body rule51.result
      rule51.integrals rule51.substs :=
  antiderivSubstHoldsF_unknown K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := odd_param K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_odd K (.cosh A) (by decide) hn (fun _ _ => rfl) (fun _ h => ⟨h,
      rfl⟩) (s.quadratic K (by simp)) (.halfPred K (by decide) (by decide) hn) (by field_simp)⟩

theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨by simp [Supported, rule51.heads], fun E _ =>
    rule51_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  ⟨by simp [Supported, rule51.heads], fun E _ =>
    rule51_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule52_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule52.x rule52.conditions rule52.body rule52.result
      rule52.integrals rule52.substs :=
  antiderivSubstHoldsF_unknown K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := odd_param K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_odd K (.cosh A) (G := fun u => (I.fn .sinh u)⁻¹) (by decide) hn
      (fun _ _ => A.csch_eq _) (fun _ h => ⟨fun h0 => h (by simp only [h0, inv_zero]), by rw
      [inv_zpow', show 2 * (-j - 1) + 1 = -(2 * j + 1) by ring]⟩) (s.quadratic K (by simp))
      (.halfPred_neg K (by decide) (by decide) hn) (by field_simp)⟩

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads], fun E _ =>
    rule52_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  ⟨by simp [Supported, rule52.heads], fun E _ =>
    rule52_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule55_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule55.x rule55.conditions rule55.body rule55.result
      rule55.integrals rule55.substs :=
  antiderivSubstHoldsF_unknown K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := odd_param K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_odd_ratio K (.sinh A) (by decide) hn (fun _ _ => A.coth_eq _)
      rfl (s.quadratic K (by simp)) (.halfPred K (by decide) (by decide) hn) (by
          have hδn := zpow_ne_zero (2 * j + 1) hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rule55_v2fractional_real : CRule.HoldsFX rule55.heads rule55 .real :=
  ⟨by simp [Supported, rule55.heads], fun E _ =>
    rule55_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex :=
  ⟨by simp [Supported, rule55.heads], fun E _ =>
    rule55_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule56_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule56.x rule56.conditions rule56.body rule56.result
      rule56.integrals rule56.substs :=
  antiderivSubstHoldsF_unknown K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := odd_param K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_odd_ratio K (.cosh A) (by decide) hn (fun _ _ => A.tanh_eq _)
      rfl (s.quadratic K (by simp)) (.halfPred K (by decide) (by decide) hn) (by
          have hδn := zpow_ne_zero (2 * j + 1) hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rule56_v2fractional_real : CRule.HoldsFX rule56.heads rule56 .real :=
  ⟨by simp [Supported, rule56.heads], fun E _ =>
    rule56_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule56_v2fractional_complex : CRule.HoldsFX rule56.heads rule56 .complex :=
  ⟨by simp [Supported, rule56.heads], fun E _ =>
    rule56_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule59_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule59.HoldsShapeF I P :=
  away_unknown_one K (.cos A) A.sin_ne_of_cos (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.away_cofactor (.sin A) (fun _ _ => rfl) (by field_simp)⟩

theorem rule59_v2fractional_real : CRule.HoldsFX rule59.heads rule59 .real :=
  ⟨by simp [Supported, rule59.heads], fun E _ =>
    rule59_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule59_v2fractional_complex : CRule.HoldsFX rule59.heads rule59 .complex :=
  ⟨by simp [Supported, rule59.heads], fun E _ =>
    rule59_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule60_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule60.HoldsShapeF I P :=
  away_unknown_one K (.sin A) A.cos_ne_of_sin (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.away_cofactor (.cos A) (fun _ _ => rfl) (by
          push_cast
          field_simp)
      ⟩

theorem rule60_v2fractional_real : CRule.HoldsFX rule60.heads rule60 .real :=
  ⟨by simp [Supported, rule60.heads], fun E _ =>
    rule60_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule60_v2fractional_complex : CRule.HoldsFX rule60.heads rule60 .complex :=
  ⟨by simp [Supported, rule60.heads], fun E _ =>
    rule60_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule70_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule70.x rule70.conditions rule70.body rule70.result
      rule70.integrals rule70.substs :=
  antiderivSubstHoldsF_unknown_alone K (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_alone K (.tan A) (fun _ _ h => h.2) (s.quadratic K (by simp))
      (by field_simp)⟩

theorem rule70_v2fractional_real : CRule.HoldsFX rule70.heads rule70 .real :=
  ⟨by simp [Supported, rule70.heads], fun E _ =>
    rule70_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule70_v2fractional_complex : CRule.HoldsFX rule70.heads rule70 .complex :=
  ⟨by simp [Supported, rule70.heads], fun E _ =>
    rule70_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

end OSR.Rubi.S4_7_5
