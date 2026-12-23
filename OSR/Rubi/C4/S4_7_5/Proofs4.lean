module

public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_5.Stated3
public import OSR.Toolkit.BracketMoves
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealPowers
public import OSR.Toolkit.TrigExcluded
public import OSR.Toolkit.TrigReduction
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

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_reduction (E : Ext ℝ) :
    AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule14.conditions
      rule14.body rule14.result rule14.integrals := by
  refine (Laws.realWith E).reduction_const (by decide) (fun env hc x hF => ?_)
    fun env hc x y hx hy => ?_
  · simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow, realWith_powDefined, realWith_lt] at hc hF ⊢
    obtain ⟨⟨hk, k, hk'⟩, h₁, h₂⟩ := hc
    obtain ⟨⟨hv, h⟩, hV⟩ := hF
    simp only [hk, hv, hk', true_and]
    obtain ⟨ha, d, d', -, e⟩ := h.nested_rule k hV h₁ h₂
    exact ⟨d, ⟨⟨.int_pow ha k, h, hV.sub_int k⟩, d', d'.pow_ne⟩, e⟩
  · simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow, realWith_powDefined,
          realWith_lt] at hc hx hy ⊢
    obtain ⟨⟨hk, k, hk'⟩, h₁, h₂⟩ := hc
    simp only [hk']
    rw [(hx.1.2.nested_rule k hx.2 h₁ h₂).2.2.2.1, (hy.1.2.nested_rule k hy.2 h₁ h₂).2.2.2.1]

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_reduction E⟩

/-- The range of `rule14` over ℝ: the formula holds for all functions exactly for these parameters,
    if `d ≠ 0`,
provided the integrand has a value for some functions. -/
theorem rule14_range (env : String → ℝ) (hd : env "d" ≠ 0)
    (hv : ∃ (E : Ext ℝ) (x : ℝ), DefinedF (Interp.real.withExt E) (PowerExt.realWith E)
      (Function.update env "x" x) rule14.body) :
    (∀ E : Ext ℝ, CondF (Interp.real.withExt E) (PowerExt.realWith E) env (.int (.fn "k" (.args
        [.var "n"]))) →
      AntiderivRecAt (Interp.real.withExt E) (PowerExt.realWith E) env rule14.body rule14.result
          rule14.integrals) ↔
        ((∃ i : ℤ, env "n" = i) ∨ (∃ i : ℤ, env "n" * env "p" * 2⁻¹ = i) ∨ (¬ ∃ i : ℤ,
            env "p" = i) ∨
          ∃ i : ℤ, (env "p" + 1) * 2⁻¹ = i) ∧
        ((∃ i : ℤ, env "n" = i) ∨ (∃ i : ℤ, env "n" * env "p" = i) ∨ (¬ ∃ i : ℤ, env "p" = i) ∨
          0 < env "a") := by
  constructor
  · intro h
    obtain ⟨E, x, hx⟩ := hv
    have hx := ((Laws.realWith E).read _ _).2.1 hx
    simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
        evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
        Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
        realWith_powDefined, realWith_lt] at hx
    have hb : env "b" ≠ 0 := left_ne_zero_of_mul hx.1.2.ne_zero
    have ha : env "a" ≠ 0 := left_ne_zero_of_mul hx.2.ne_zero
    by_cases hn : ∃ i : ℤ, env "n" = i
    · exact ⟨.inl hn, .inl hn⟩
    by_cases hp : ∃ i : ℤ, env "p" = i
    swap
    · exact ⟨.inr (.inr (.inl hp)), .inr (.inr (.inl hp))⟩
    obtain ⟨j, hj⟩ := hp
    have key : 0 < env "a" * (-1) ^ env "p" → ∃ i : ℤ, env "n" * env "p" = i := by
      intro h0
      by_contra hnp
      let f : String → ℝ → ℝ := fun s _ =>
        if s = "k" then 0 else if s = "F" then -(env "b")⁻¹ else 1
      have e : ∀ y, env "b" * f "F" y = -1 := fun y => by
        simp only [f, String.reduceEq, ite_false, ite_true]
        rw [mul_neg, mul_inv_cancel₀ hb]
      have hk : CondF (Interp.real.withExt (realFns f)) (PowerExt.realWith (realFns f)) env (.int
          (.fn "k" (.args [.var "n"]))) := ((Laws.realWith _).cond _ _).2 (by
          simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
            evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
            Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
            Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
            Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
            Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
            realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined]; exact ⟨0, by
            simp [f]⟩)
      refine (Laws.realWith (realFns f)).not_at_of_integral (fun v => ?_) (fun v => ?_)
        (h (realFns f) hk)
      · simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
          evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined, e]
        exact ⟨.inr ⟨by norm_num, j, hj⟩, .inl h0⟩
      · simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
          evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined, e]
        exact fun hd => hnp (hd.of_neg (by norm_num))
    rcases Int.even_or_odd j with hje | hjo
    · have ha0 : 0 < env "a" := by
        have h1 := hx.2.pos hn
        have h2 : 0 < (env "b" * (Interp.real.withExt E).ext.fn "F" [env "c" + env "d" * x]) ^
            env "p" := by
          rw [hj, Real.rpow_intCast]
          exact hje.zpow_pos hx.1.2.ne_zero
        exact pos_of_mul_pos_left h1 h2.le
      refine ⟨?_, .inr (.inr (.inr ha0))⟩
      obtain ⟨l, hl⟩ := key (by rw [RealPow.neg_one_even hj hje, mul_one]; exact ha0)
      rcases Int.even_or_odd l with ⟨r, hr⟩ | hlo
      · exact .inr (.inl ⟨r, by rw [hl, hr]; push_cast; ring⟩)
      exfalso
      let f : String → ℝ → ℝ := fun s y => if s = "k" then 0 else if s = "F" then
        if y = env "c" then (env "b")⁻¹ else -(env "b")⁻¹ else 1
      have ek : ∀ y, f "k" y = 0 := fun y => rfl
      have e₀ : env "b" * f "F" (env "c" + env "d" * 0) = 1 := by
        simp only [f, String.reduceEq, ite_false, ite_true, mul_zero, add_zero]
        exact mul_inv_cancel₀ hb
      have e₁ : ∀ v, v ≠ 0 → env "b" * f "F" (env "c" + env "d" * v) = -1 := fun v hv => by
        have : env "c" + env "d" * v ≠ env "c" := by simp [hd, hv]
        simp only [f, String.reduceEq, ite_false, ite_true, this]
        rw [mul_neg, mul_inv_cancel₀ hb]
      have z : env "n" + -1 * 0 = env "n" := by ring
      have hk : CondF (Interp.real.withExt (realFns f)) (PowerExt.realWith (realFns f)) env (.int
          (.fn "k" (.args [.var "n"]))) := ((Laws.realWith _).cond _ _).2 (by
          simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
            evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
            Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
            Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
            Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
            Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
            realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined]; exact ⟨0, by
            simp [f]⟩)
      refine (Laws.realWith (realFns f)).not_at_of_jump (c₀ := env "a" ^ env "n")
        (c₁ := -env "a" ^ env "n") (by decide) (fun v => ?_)
        (by have := Real.rpow_pos_of_pos ha0 (env "n"); linarith) ?_ (fun v hv => ?_)
        (h (realFns f) hk)
      · simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
          evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined]
        rcases eq_or_ne v 0 with rfl | hv
        · rw [e₀]
          exact ⟨.inl one_pos, .inl (by rw [Real.one_rpow, mul_one]; exact ha0)⟩
        · rw [e₁ v hv]
          exact ⟨.inr ⟨by norm_num, j, hj⟩,
            .inl (by rw [RealPow.neg_one_even hj hje, mul_one]; exact ha0)⟩
      · simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
          evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined, ek, e₀, z]
        rw [Real.one_rpow, Real.one_rpow, Real.rpow_zero, mul_one, one_mul, inv_one, mul_one]
      · simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
          evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt, realFns_fn, realFns_fnDefined, ek, e₁ v hv, z]
        rw [RealPow.neg_one_even hj hje, RealPow.neg_one_odd ((mul_comm _ _).trans hl) hlo,
          Real.rpow_zero, mul_one, one_mul, inv_neg, inv_one, mul_neg, mul_one]
    · refine ⟨.inr (.inr (.inr ?_)), ?_⟩
      · obtain ⟨r, hr⟩ := hjo
        exact ⟨r + 1, by rw [hj, hr]; push_cast; ring⟩
      · rcases lt_or_gt_of_ne ha with h0 | h0
        · exact .inr (.inl (key (by rw [RealPow.neg_one_odd hj hjo]; linarith)))
        · exact .inr (.inr (.inr h0))
  · intro h E hk t hF
    refine rule14_reduction E env (fun c hc => ?_) t hF
    simp only [rule14, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hk
    · refine ((Laws.realWith E).cond _ _).2 ?_
      simpa only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
          DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt] using h.1
    · refine ((Laws.realWith E).cond _ _).2 ?_
      simpa only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
          DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWith_pow,
          realWith_powDefined, realWith_lt] using h.2

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule57_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule57.conditions rule57.body rule57.result rule57.integrals := by
  refine L.reduction (derivative% rule57) rfl (by decide) fun env hc x hF => ?_
  simp only [rule57, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "c" = c, env "a" = a, env "b" = b, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  have hdv : I.ext.fnDefined "v" [x] := hF.2.1
  simp only [hdu, hdv, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  generalize I.ext.fn "v" [x] = v₀ at *
  obtain ⟨⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : n = 2 * (k1 : 𝕜) + 1 := by linear_combination 2 * hi1
  have hz1 : I.cos (c * (a + b * x)) ^ (2 * k1 + 1) = (I.cos (c * (a + b * x)) ^ k1) ^ 2 * I.cos
      (c * (a + b * x)) := zpow_shift (n := k1) (L.pow.ne_zero _ _ hF) 2 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := I.cos (c * (a + b * x))) (e := 2 * (k1 : 𝕜) + 1) (r := (I.cos (c *
      (a + b * x)) ^ k1) ^ 2 * I.cos (c * (a + b * x))) (2 * k1 + 1) (L.pow.ne_zero _ _ hF)
      (by push_cast; ring) (hz1)
  simp only [hp1.2, and_true]
  refine ⟨hp1.1, ?_⟩
  ring

theorem rule57_v2fractional_real : CRule.HoldsFX rule57.heads rule57 .real :=
  ⟨by simp [Supported, rule57.heads], fun E _ => rule57_reduction (Laws.realWith E)⟩

theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex :=
  ⟨by simp [Supported, rule57.heads], fun E _ => rule57_reduction (Laws.complexWith E)⟩

theorem rule58_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule58.conditions rule58.body rule58.result rule58.integrals := by
  refine L.reduction (derivative% rule58) rfl (by decide) fun env hc x hF => ?_
  simp only [rule58, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "c" = c, env "a" = a, env "b" = b, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  have hdv : I.ext.fnDefined "v" [x] := hF.2.1
  simp only [hdu, hdv, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  generalize I.ext.fn "v" [x] = v₀ at *
  obtain ⟨⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : n = 2 * (k1 : 𝕜) + 1 := by linear_combination 2 * hi1
  have hz1 : I.sin (c * (a + b * x)) ^ (2 * k1 + 1) = (I.sin (c * (a + b * x)) ^ k1) ^ 2 * I.sin
      (c * (a + b * x)) := zpow_shift (n := k1) (L.pow.ne_zero _ _ hF) 2 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := I.sin (c * (a + b * x))) (e := 2 * (k1 : 𝕜) + 1) (r := (I.sin (c *
      (a + b * x)) ^ k1) ^ 2 * I.sin (c * (a + b * x))) (2 * k1 + 1) (L.pow.ne_zero _ _ hF)
      (by push_cast; ring) (hz1)
  simp only [hp1.2, and_true]
  refine ⟨hp1.1, ?_⟩
  ring

theorem rule58_v2fractional_real : CRule.HoldsFX rule58.heads rule58 .real :=
  ⟨by simp [Supported, rule58.heads], fun E _ => rule58_reduction (Laws.realWith E)⟩

theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex :=
  ⟨by simp [Supported, rule58.heads], fun E _ => rule58_reduction (Laws.complexWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨by simp [Supported, rule35.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨by simp [Supported, rule36.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨by simp [Supported, rule36.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

end

end OSR.Rubi.S4_7_5
