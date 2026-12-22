module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_5.Stated3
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

theorem rule15_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule15.HoldsShapeF I P :=
  away_unknown_one K (.cos A) A.sin_ne_of_cos (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.away_cofactor (.sin A) (fun _ _ => rfl) (by field_simp)⟩

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    rule15_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    rule15_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule16_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule16.HoldsShapeF I P :=
  away_unknown_one K (.sin A) A.cos_ne_of_sin (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.mul (.int (-1)) s) (.inv K (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.away_cofactor (.cos A) (fun _ _ => rfl) (by
          push_cast
          field_simp)
      ⟩

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads], fun E _ =>
    rule16_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads], fun E _ =>
    rule16_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule19_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule19.HoldsShapeF I P :=
  away_unknown K (.cos A) A.sin_ne_of_cos (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.away_ratio K (.sin A) (fun _ _ => rfl) (fun _ _ h => ⟨A.cot_ne _ h.2,
      A.cot_eq _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ =>
    rule19_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads], fun E _ =>
    rule19_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule20_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule20.HoldsShapeF I P :=
  away_unknown K (.sin A) A.cos_ne_of_sin (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int (-1)) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.away_ratio K (.cos A) (fun _ _ => rfl) (fun _ _ h => ⟨A.tan_ne _ h.2,
      A.tan_eq _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ =>
    rule20_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads], fun E _ =>
    rule20_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule23_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule23.x rule23.conditions rule23.body rule23.result
      rule23.integrals rule23.substs :=
  antiderivSubstHoldsF_unknown_one K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_square (μ := 1) (.tan A) (fun _ _ h => h.2) (A.tan_square K) (by
      field_simp)⟩

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun E _ =>
    rule23_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads], fun E _ =>
    rule23_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule25_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule25.x rule25.conditions rule25.body rule25.result
      rule25.integrals rule25.substs :=
  antiderivSubstHoldsF_unknown_one K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.mul (.int (-1)) s) (.inv K (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_square (μ := 1) (.cot A) (fun _ _ h => h.2) (A.cot_square K) (by
          push_cast
          field_simp)
      ⟩

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ =>
    rule25_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads], fun E _ =>
    rule25_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule29_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule29.x rule29.conditions rule29.body rule29.result
      rule29.integrals rule29.substs :=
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
    exact ⟨_, _, _, _, fr, fr.step_reciprocal K (.tan A) (by decide) hn (fun _ _ h => h.2) (fun _ _
      => A.cot_inv _) (s.quadratic K (by simp)) (by
          have hδn := zpow_ne_zero n hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads], fun E _ =>
    rule29_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads], fun E _ =>
    rule29_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule30_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule30.x rule30.conditions rule30.body rule30.result
      rule30.integrals rule30.substs :=
  antiderivSubstHoldsF_unknown K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, env "n" = n := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun _
      => (I.toInt?_eq _ _).1
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int (-1)) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_reciprocal K (.cot A) (by decide) hn (fun _ _ h => h.2) (fun _ _
      => A.tan_inv _) (s.quadratic K (by simp)) (by
          have hδn := zpow_ne_zero n hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads], fun E _ =>
    rule30_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads], fun E _ =>
    rule30_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule37_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule37.HoldsShapeF I P :=
  away_unknown_one K (.cos A) A.sin_ne_of_cos (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.away_cofactor (.sin A) (fun _ _ => rfl) (by field_simp)⟩

theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads], fun E _ =>
    rule37_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads], fun E _ =>
    rule37_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule38_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule38.HoldsShapeF I P :=
  away_unknown_one K (.sin A) A.cos_ne_of_sin (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.mul (.int (-1)) s) (.inv K (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.away_cofactor (.cos A) (fun _ _ => rfl) (by
          push_cast
          field_simp)
      ⟩

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads], fun E _ =>
    rule38_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads], fun E _ =>
    rule38_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule41_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule41.HoldsShapeF I P :=
  away_unknown K (.cos A) A.sin_ne_of_cos (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.away_ratio K (.sin A) (fun _ _ => rfl) (fun _ _ h => ⟨A.cot_ne _ h.2,
      A.cot_eq _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rule41_v2fractional_real : CRule.HoldsFX rule41.heads rule41 .real :=
  ⟨by simp [Supported, rule41.heads], fun E _ =>
    rule41_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  ⟨by simp [Supported, rule41.heads], fun E _ =>
    rule41_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule42_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule42.HoldsShapeF I P :=
  away_unknown K (.sin A) A.cos_ne_of_sin (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int (-1)) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.away_ratio K (.cos A) (fun _ _ => rfl) (fun _ _ h => ⟨A.tan_ne _ h.2,
      A.tan_eq _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real :=
  ⟨by simp [Supported, rule42.heads], fun E _ =>
    rule42_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  ⟨by simp [Supported, rule42.heads], fun E _ =>
    rule42_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule45_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule45.x rule45.conditions rule45.body rule45.result
      rule45.integrals rule45.substs :=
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
    exact ⟨_, _, _, _, fr, fr.step_odd K (.sin A) (by decide) hn (fun _ _ => rfl) (fun _ h => ⟨h,
      rfl⟩) (s.quadratic_neg K (by simp)) (.halfPred K (by decide) (by decide) hn) (by field_simp)⟩

theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨by simp [Supported, rule45.heads], fun E _ =>
    rule45_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  ⟨by simp [Supported, rule45.heads], fun E _ =>
    rule45_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule46_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule46.x rule46.conditions rule46.body rule46.result
      rule46.integrals rule46.substs :=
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
    exact ⟨_, _, _, _, fr, fr.step_odd K (.sin A) (G := fun u => (I.cos u)⁻¹) (by decide) hn (fun _
      _ => A.sec_eq _) (fun _ h => ⟨fun h0 => h (by simp only [h0, inv_zero]), by rw [inv_zpow', show
      2 * (-j - 1) + 1 = -(2 * j + 1) by ring]⟩) (s.quadratic_neg K (by simp)) (.halfPred_neg K (by
      decide) (by decide) hn) (by field_simp)⟩

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun E _ =>
    rule46_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨by simp [Supported, rule46.heads], fun E _ =>
    rule46_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule47_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule47.x rule47.conditions rule47.body rule47.result
      rule47.integrals rule47.substs :=
  antiderivSubstHoldsF_unknown K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := odd_param K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.mul (.int (-1)) s) (.inv K (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_odd K (.cos A) (by decide) hn (fun _ _ => rfl) (fun _ h => ⟨h,
      rfl⟩) (s.quadratic_neg K (by simp)) (.halfPred K (by decide) (by decide) hn) (by
          push_cast
          field_simp)
      ⟩

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads], fun E _ =>
    rule47_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  ⟨by simp [Supported, rule47.heads], fun E _ =>
    rule47_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule48_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule48.x rule48.conditions rule48.body rule48.result
      rule48.integrals rule48.substs :=
  antiderivSubstHoldsF_unknown K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := odd_param K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.mul (.int (-1)) s) (.inv K (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_odd K (.cos A) (G := fun u => (I.sin u)⁻¹) (by decide) hn (fun _
      _ => A.csc_eq _) (fun _ h => ⟨fun h0 => h (by simp only [h0, inv_zero]), by rw [inv_zpow', show
      2 * (-j - 1) + 1 = -(2 * j + 1) by ring]⟩) (s.quadratic_neg K (by simp)) (.halfPred_neg K (by
      decide) (by decide) hn) (by
          push_cast
          field_simp)
      ⟩

theorem rule48_v2fractional_real : CRule.HoldsFX rule48.heads rule48 .real :=
  ⟨by simp [Supported, rule48.heads], fun E _ =>
    rule48_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex :=
  ⟨by simp [Supported, rule48.heads], fun E _ =>
    rule48_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule53_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule53.x rule53.conditions rule53.body rule53.result
      rule53.integrals rule53.substs :=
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
    exact ⟨_, _, _, _, fr, fr.step_odd_ratio K (.sin A) (by decide) hn (fun _ _ => A.cot_eq _) rfl
      (s.quadratic_neg K (by simp)) (.halfPred K (by decide) (by decide) hn) (by
          have hδn := zpow_ne_zero (2 * j + 1) hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rule53_v2fractional_real : CRule.HoldsFX rule53.heads rule53 .real :=
  ⟨by simp [Supported, rule53.heads], fun E _ =>
    rule53_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex :=
  ⟨by simp [Supported, rule53.heads], fun E _ =>
    rule53_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule54_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule54.x rule54.conditions rule54.body rule54.result
      rule54.integrals rule54.substs :=
  antiderivSubstHoldsF_unknown K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := odd_param K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_three (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.scaled (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int (-1)) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_odd_ratio K (.cos A) (by decide) hn (fun _ _ => A.tan_eq _) rfl
      (s.quadratic_neg K (by simp)) (.halfPred K (by decide) (by decide) hn) (by
          have hδn := zpow_ne_zero (2 * j + 1) hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real :=
  ⟨by simp [Supported, rule54.heads], fun E _ =>
    rule54_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  ⟨by simp [Supported, rule54.heads], fun E _ =>
    rule54_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

end OSR.Rubi.S4_7_5
