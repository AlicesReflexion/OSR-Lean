module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_7.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.TanCarry
public import OSR.Toolkit.PositiveFactor

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_7

/-! Substitutions by sin, cos, tan, and cot. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule46_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule46.HoldsShapeF I P :=
  away_line K (fun _ _ => rfl) (.cos A) A.sin_ne_of_cos (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr, fr.second_order (C := I.cos) 1 (.tan A) (by field_simp) (fun _ h =>
      A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_away (o₂ := .cos) (fun _ _ => rfl) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalF I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_tan _ hC0)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [one_zpow, one_mul]) (Down.quotient K hq1 (S.tan_quad K rfl)
      (.away (.pow K (S.down_even' K rfl hq1 hq2 hS hn (by decide) (S.var (by decide)) (S.var (by
      decide))) hp (S.off "p" (by decide)))) (.add (.half K (.mul (S.int_var (m := "n") hn (by
      decide)) (S.int_var (m := "p") hp (by decide))) (jn * jp) (by ring)) (.lit 1)) (by ring))

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun E _ =>
    rule46_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨by simp [Supported, rule46.heads], fun E _ =>
    rule46_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule49_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule49.x rule49.conditions rule49.body rule49.result
      rule49.integrals rule49.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.first_order 1 (.cos A) (by
          push_cast
          field_simp)
      (fun _ h => h) fun v hF => ?_⟩
    have hc0 : I.sin _ ≠ 0 := fr.ne_of_pow K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hC : evalF I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hq := (FirstOrder.cos A).sq (env "e" + env "f" * v)
    rw [one_mul]
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (S.other_fourth K hq hC (S.var (by
      decide)) (S.var (by decide))) (S.var (by decide)) (by decide)))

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
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.first_order 1 (.cos A) (by
          push_cast
          field_simp)
      (fun _ h => h) fun v hF => ?_⟩
    have hc0 : I.sin _ ≠ 0 := fr.ne_of_pow K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hC : evalF I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hq := (FirstOrder.cos A).sq (env "e" + env "f" * v)
    rw [one_mul]
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (.app2 _ (S.var (by decide)) (.app2 _
      (S.var (by decide)) (S.other_even K hq hC hn (by decide)))) (S.var (by decide)) (by decide)))

theorem rule50_v2fractional_real : CRule.HoldsFX rule50.heads rule50 .real :=
  ⟨by simp [Supported, rule50.heads], fun E _ =>
    rule50_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule50_v2fractional_complex : CRule.HoldsFX rule50.heads rule50 .complex :=
  ⟨by simp [Supported, rule50.heads], fun E _ =>
    rule50_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule51_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule51.HoldsShapeF I P :=
  away_line K (fun _ _ => rfl) (.cos A) A.sin_ne_of_cos (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr, fr.second_order (C := I.cos) (evalF I P env (.fn "ff" (.args [.var "e",
      .var "f"])) ^ (2 * jm : ℤ)) (.tan A) (by field_simp) (fun _ h => A.tan_of _ h) (fun _ _ h h₁ =>
      ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_away (o₂ := .cos) (fun _ _ => rfl) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalF I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_tan _ hC0)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [one_zpow, mul_one]) (Down.quotient K hq1 (S.tan_quad K rfl)
      (.away (.mul hq1 (S.down_sin K hq2 hS hm (by decide)) (.pow K (S.down_fourth K rfl hq1 hq2 hS
      (S.var (by decide)) (S.var (by decide))) hp (S.off "p" (by decide))))) (.add (.add (.half K
      (S.int_var (m := "m") hm (by decide)) (jm) (by ring)) (.mul (.lit 2) (S.int_var (m := "p") hp
      (by decide)))) (.lit 1)) (by ring))

theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨by simp [Supported, rule51.heads], fun E _ =>
    rule51_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  ⟨by simp [Supported, rule51.heads], fun E _ =>
    rule51_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule52_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule52.HoldsShapeF I P :=
  away_line K (fun _ _ => rfl) (.cos A) A.sin_ne_of_cos (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr, fr.second_order (C := I.cos) (evalF I P env (.fn "ff" (.args [.var "e",
      .var "f"])) ^ (2 * jm : ℤ)) (.tan A) (by field_simp) (fun _ h => A.tan_of _ h) (fun _ _ h h₁ =>
      ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_away (o₂ := .cos) (fun _ _ => rfl) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalF I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_tan _ hC0)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [one_zpow, mul_one]) (Down.quotient K hq1 (S.tan_quad K rfl)
      (.away (.mul hq1 (S.down_sin K hq2 hS hm (by decide)) (.pow K (S.down_even K rfl hq1 hq2 hS hn
      (by decide) (S.var (by decide)) (S.var (by decide))) hp (S.off "p" (by decide))))) (.add (.add
      (.half K (S.int_var (m := "m") hm (by decide)) (jm) (by ring)) (.half K (.mul (S.int_var (m :=
      "n") hn (by decide)) (S.int_var (m := "p") hp (by decide))) (jn * jp) (by ring))) (.lit 1)) (by
      ring))

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads], fun E _ =>
    rule52_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  ⟨by simp [Supported, rule52.heads], fun E _ =>
    rule52_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule57_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule57.x rule57.conditions rule57.body rule57.result
      rule57.integrals rule57.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 5) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.first_order 1 (.sin A) (by field_simp) (fun _ h => h) fun v
      hF => ?_⟩
    have hc0 : I.cos _ ≠ 0 := fr.ne_of_pow K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hT : evalF I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hC : evalF I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hq := (FirstOrder.sin A).sq (env "e" + env "f" * v)
    rw [one_mul]
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (.app2 _ (S.var (by decide)) (.app2 _
      (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by decide))))
      (S.var (by decide)) (by decide)))

theorem rule57_v2fractional_real : CRule.HoldsFX rule57.heads rule57 .real :=
  ⟨by simp [Supported, rule57.heads], fun E _ =>
    rule57_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex :=
  ⟨by simp [Supported, rule57.heads], fun E _ =>
    rule57_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule58_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule58.x rule58.conditions rule58.body rule58.result
      rule58.integrals rule58.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_pow K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hC : evalF I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hS : evalF I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_tan _ hC0)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [one_zpow, one_mul]) (Down.quotient K hq1 (S.tan_quad K rfl)
      (.absorb hq1 (S.absorb_cos K hq2 hC hm) (.pow K (S.down_fourth K rfl hq1 hq2 hS (S.var (by
      decide)) (S.var (by decide))) hp (S.off "p" (by decide)))) (.add (.add (.half K (S.int_var (m
      := "m") hm (by decide)) (jm) (by ring)) (.mul (.lit 2) (S.int_var (m := "p") hp (by decide))))
      (.lit 1)) (by ring))

theorem rule58_v2fractional_real : CRule.HoldsFX rule58.heads rule58 .real :=
  ⟨by simp [Supported, rule58.heads], fun E _ =>
    rule58_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex :=
  ⟨by simp [Supported, rule58.heads], fun E _ =>
    rule58_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule59_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule59.x rule59.conditions rule59.body rule59.result
      rule59.integrals rule59.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_pow K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hC : evalF I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hS : evalF I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_tan _ hC0)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [one_zpow, one_mul]) (Down.quotient K hq1 (S.tan_quad K rfl)
      (.absorb hq1 (S.absorb_cos K hq2 hC hm) (.pow K (S.down_even' K rfl hq1 hq2 hS hn (by decide)
      (S.var (by decide)) (S.var (by decide))) hp (S.off "p" (by decide)))) (.add (.add (.half K
      (S.int_var (m := "m") hm (by decide)) (jm) (by ring)) (.half K (.mul (S.int_var (m := "n") hn
      (by decide)) (S.int_var (m := "p") hp (by decide))) (jn * jp) (by ring))) (.lit 1)) (by ring))

theorem rule59_v2fractional_real : CRule.HoldsFX rule59.heads rule59 .real :=
  ⟨by simp [Supported, rule59.heads], fun E _ =>
    rule59_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule59_v2fractional_complex : CRule.HoldsFX rule59.heads rule59 .complex :=
  ⟨by simp [Supported, rule59.heads], fun E _ =>
    rule59_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule65_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule65.x rule65.conditions rule65.body rule65.result
      rule65.integrals rule65.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.first_order (evalF I P env (.fn "ff" (.args [.var "e", .var
      "f"])) ^ (2 * jm + 1)) (.sin A) (by field_simp) (fun _ h => h) fun v hF => ?_⟩
    have hc0 := fr.ne_of_tan A (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hT : evalF I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hR : evalF I P _ (.app1 .tan _) = _ := (A.tan_eq _).trans (congrArg (fun u => I.sin u *
      (I.cos u)⁻¹) hφ)
    have hq := (FirstOrder.sin A).sq (env "e" + env "f" * v)
    exact (S.odd_ratio K hq hR hc0 hm (by decide) (.pow (.app2 _ (S.var (by decide)) (.app2 _
      (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by decide))))
      (S.var (by decide)) (by decide)))

theorem rule65_v2fractional_real : CRule.HoldsFX rule65.heads rule65 .real :=
  ⟨by simp [Supported, rule65.heads], fun E _ =>
    rule65_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule65_v2fractional_complex : CRule.HoldsFX rule65.heads rule65 .complex :=
  ⟨by simp [Supported, rule65.heads], fun E _ =>
    rule65_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule66_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule66.x rule66.conditions rule66.body rule66.result
      rule66.integrals rule66.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_tan A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalF I P _ (.app1 .tan _) = _ := congrArg (I.tan) hφ
    have hS : evalF I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_tan _ hC0)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [one_zpow, mul_one, one_mul]) (Down.quotient K hq1 (S.tan_quad
      K rfl) (.mul hq1 (Agree.down (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by
      decide))) (.pow K (S.down_fourth' K rfl hq1 hq2 hS (S.var (by decide)) (S.var (by decide))) hp
      (S.off "p" (by decide)))) (.add (.mul (.lit 2) (S.int_var (m := "p") hp (by decide))) (.lit 1))
      (by ring))

theorem rule66_v2fractional_real : CRule.HoldsFX rule66.heads rule66 .real :=
  ⟨by simp [Supported, rule66.heads], fun E _ =>
    rule66_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule66_v2fractional_complex : CRule.HoldsFX rule66.heads rule66 .complex :=
  ⟨by simp [Supported, rule66.heads], fun E _ =>
    rule66_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

/-! Substitutions whose integrand is a monomial in two functions -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule68_corrected_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule68_corrected.x rule68_corrected.conditions rule68_corrected.body rule68_corrected.result
      rule68_corrected.integrals rule68_corrected.substs :=
  antiderivSubstHoldsF_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.line K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_tan A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_of_pow K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨hcos, hcos, evalF I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, I.tan u, hδ,
      one_ne_zero, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ =>
      ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.spot_of v ((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.tan u)
      (I.tan u) (by field_simp)
    have hT : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have fd : evalF I P (Function.update env "x" ((evalF I P env (.fn "ff" (.args [.var "e", .var
      "f"])))⁻¹ * I.tan u)) (.fn "ff" (.args [.var "e", .var "f"])) = N.mon 1 0 0 0 := (s _ (.update
      _)).2.trans (by simp [Bases.mon, ha])
    have fx : Function.update env "x" ((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.tan u) "x" = N.mon (-1) 0 0 1 := (Function.update_self ..).trans (by simp [Bases.mon, ha, hb,
      ht, mul_comm])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.mon 0 0 (-2) 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalF I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_tan _ hcos]
          simp [Bases.mon, hc', ht, mul_comm])
    exact Mono.congr (.right (.mul (.of_agree (.pow (S.scaled hT (S.var (by decide))) (S.var (by
      decide)) (by decide))) (.pow (l := "p") K (.add_rev (.right (.of_agree (S.var (by decide)))
      (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.int_var (m := "n") hn (by
      decide)) (jn) (by ring)))) (.right (.right (.absorb_right (m := "n") K vsin hn (.of_agree
      (S.var (by decide)))) (.pow K ⟨(s _ (.update _)).1, fd⟩ (S.int_var (m := "n") hn (by decide))))
      (.pow K (.var fx) (S.int_var (m := "n") hn (by decide)))) (by ring) (by ring) (by ring) (by
      ring)) hp (S.off "p" (by decide)))) (.pow K (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩
      q1) (.add (.half K (.mul (S.int_var (m := "n") hn (by decide)) (S.int_var (m := "p") hp (by
      decide))) (jn * jp) (by ring)) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule68_corrected_v2fractional_real : CRule.HoldsFX rule68_corrected.heads rule68_corrected .real :=
  ⟨by simp [Supported, rule68_corrected.heads, rule68.heads], fun E _ =>
    rule68_corrected_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule68_corrected_v2fractional_complex : CRule.HoldsFX rule68_corrected.heads rule68_corrected .complex :=
  ⟨by simp [Supported, rule68_corrected.heads, rule68.heads], fun E _ =>
    rule68_corrected_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

end OSR.Rubi.S4_1_7
