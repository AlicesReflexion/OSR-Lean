module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_7.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.TanCarry
public import OSR.Toolkit.FreeFactor

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_7

/-! Substitutions by sin, cos, tan, and cot. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule13_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule13.HoldsShapeF I P :=
  away_line K (fun _ _ => rfl) (.cos A) A.sin_ne_of_cos (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr, fr.second_order (C := I.cos) 1 (.tan A) (by field_simp) (fun _ h =>
      A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_away (o₂ := .cos) (fun _ _ => rfl) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalF I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_tan _ hC0)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [one_mul]) (Down.reciprocal K hq1 (S.down_square K rfl hq1 hq2
      hS (S.var (by decide)) (S.var (by decide)))).away

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    rule13_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    rule13_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule18_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule18.x rule18.conditions rule18.body rule18.result
      rule18.integrals rule18.substs :=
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
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (S.other_sq K hq hC (S.var (by decide))
      (S.var (by decide))) (S.var (by decide)) (by decide)))

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ =>
    rule18_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun E _ =>
    rule18_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule19_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule19.HoldsShapeF I P :=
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
      (.away (.mul hq1 (S.down_sin K hq2 hS hm (by decide)) (.pow K (S.down_square K rfl hq1 hq2 hS
      (S.var (by decide)) (S.var (by decide))) hp (S.off "p" (by decide))))) (.add (.add (.half K
      (S.int_var (m := "m") hm (by decide)) (jm) (by ring)) (S.int_var (m := "p") hp (by decide)))
      (.lit 1)) (by ring))

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ =>
    rule19_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads], fun E _ =>
    rule19_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule22_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule22.x rule22.conditions rule22.body rule22.result
      rule22.integrals rule22.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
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
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (.app2 _ (S.var (by decide))
      (S.scaled_pow K hT (S.var (by decide)) 2)) (S.var (by decide)) (by decide)))

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ =>
    rule22_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads], fun E _ =>
    rule22_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule23_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule23.x rule23.conditions rule23.body rule23.result
      rule23.integrals rule23.substs :=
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
      (.absorb hq1 (S.absorb_cos K hq2 hC hm) (.pow K (S.down_square K rfl hq1 hq2 hS (S.var (by
      decide)) (S.var (by decide))) hp (S.off "p" (by decide)))) (.add (.add (.half K (S.int_var (m
      := "m") hm (by decide)) (jm) (by ring)) (S.int_var (m := "p") hp (by decide))) (.lit 1)) (by
      ring))

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun E _ =>
    rule23_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads], fun E _ =>
    rule23_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule27_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule27.x rule27.conditions rule27.body rule27.result
      rule27.integrals rule27.substs :=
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
      decide))) (.pow K (S.down_square K rfl hq1 hq2 hS (S.var (by decide)) (S.var (by decide))) hp
      (S.off "p" (by decide)))) (.add (S.int_var (m := "p") hp (by decide)) (.lit 1)) (by ring))

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ =>
    rule27_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ =>
    rule27_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule30_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule30.x rule30.conditions rule30.body rule30.result
      rule30.integrals rule30.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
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
    exact (.mul_right (.swap' (S.odd K hq hC hm (by decide)) (.pow (S.scaled hT (S.var (by
      decide))) (S.var (by decide)) (by decide))) (.pow (.app2 _ (S.var (by decide)) (S.scaled_pow K
      hT (S.var (by decide)) 2)) (S.var (by decide)) (by decide)))

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads], fun E _ =>
    rule30_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads], fun E _ =>
    rule30_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule32_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule32.x rule32.conditions rule32.body rule32.result
      rule32.integrals rule32.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hn) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) (evalF I P env (.fn "ff" (.args
      [.var "e", .var "f"])) ^ (2 * jn : ℤ)) (.tan A) (by field_simp) (fun _ h => A.tan_of _ h) (fun
      _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_pow K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hC : evalF I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hS : evalF I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_tan _ hC0)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [one_zpow, mul_one]) (Down.quotient K hq1 (S.tan_quad K rfl)
      (.mul hq1 (.absorb hq1 (S.absorb_cos K hq2 hC hm) (S.down_sin K hq2 hS hn (by decide))) (.pow K
      (S.down_square K rfl hq1 hq2 hS (S.var (by decide)) (S.var (by decide))) hp (S.off "p" (by
      decide)))) (.add (.add (.half K (.add (S.int_var (m := "m") hm (by decide)) (S.int_var (m :=
      "n") hn (by decide))) ((jm + jn)) (by ring)) (S.int_var (m := "p") hp (by decide))) (.lit 1))
      (by ring))

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    rule32_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    rule32_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule38_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule38.x rule38.conditions rule38.body rule38.result
      rule38.integrals rule38.substs :=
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
    exact (S.odd_ratio K hq hR hc0 hm (by decide) (.pow (.app2 _ (S.var (by decide)) (.pow
      (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by decide))) (S.var (by decide)) (by
      decide)))

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads], fun E _ =>
    rule38_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads], fun E _ =>
    rule38_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule42_holdsShapeF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : FunCalc I) : rule42.HoldsShapeF I P :=
  away_line K (fun _ _ => rfl) (.cos A) A.sin_ne_of_cos (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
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
      (.away (.pow K (S.down_fourth K rfl hq1 hq2 hS (S.var (by decide)) (S.var (by decide))) hp
      (S.off "p" (by decide)))) (.add (.mul (.lit 2) (S.int_var (m := "p") hp (by decide))) (.lit 1))
      (by ring))

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real :=
  ⟨by simp [Supported, rule42.heads], fun E _ =>
    rule42_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  ⟨by simp [Supported, rule42.heads], fun E _ =>
    rule42_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

/-! Substitutions with a free factor `ff[e, f]` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ =>
    away_abstract (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 1) rfl)
      (by simp [rule6, AbstractableCond, Abstractable, Expr.args]) (by simp [rule6, Abstractable])
      (by simp [rule6, Abstractable]) (by simp [rule6, Abstractable]) (by simp [rule6, Abstractable])
      (by simp [Abstractable]) (trig_away (a := "e") (b := "f") .cos (by decide) (by decide) (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := value_ne_zero (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
      have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
      have hp : ¬ ∃ k : ℤ, env "p" = k := RealRule.not_int (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
      refine ⟨hf₀, fun _ => env "z" * (env "f")⁻¹, fun v => Real.sin (env "e" + env "f" * v) *
        (Real.cos (env "e" + env "f" * v))⁻¹ * (env "z")⁻¹, fun v hc hF => ?_⟩
      dsimp only [rule6, abstractFn, TrigPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int,
        RealRule.def_bin, RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter,
        RealRule.def_root, RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF,
        RealRule.casts, RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := (RealRule.hasStrictDerivAt_tan_line hc).mul_const (env "z")⁻¹
      have hW : 0 < (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ := by positivity
      have hD₀ : (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ * env "f" * (env "z")⁻¹ ≠ 0 := mul_ne_zero
        (mul_ne_zero hW.ne' hf₀) (inv_ne_zero hz₀)
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" +
        env "f" * v))⁻¹ * (env "z")⁻¹) ^ 2 = q * (Real.sin (env "e" + env "f" * v) * (Real.cos (env
        "e" + env "f" * v))⁻¹) ^ 2 := fun q => by field_simp
      have z₃ : env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" *
        v))⁻¹ * (env "z")⁻¹) ^ 2 = (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f"
        * v))⁻¹) ^ 2 := by field_simp
      have z₄ : ∀ q : ℝ, q * env "z" ^ 4 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" +
        env "f" * v))⁻¹ * (env "z")⁻¹) ^ 4 = q * (Real.sin (env "e" + env "f" * v) * (Real.cos (env
        "e" + env "f" * v))⁻¹) ^ 4 := fun q => by field_simp
      have z₂ : 1 + (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" * v))⁻¹) ^ 2 =
        (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ := by
        field_simp
        linarith
      have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2 :=
        RealRule.pos_of_not_int hp (by
        (try casesm* _ ∧ _)
        assumption)
      have x₂ := Real.rpow_pos_of_pos x₁ (env "p")
      have k₁ := Real.rpow_pos_of_pos hW (env "p")
      rw [z₁, z₁, z₃, z₂, RealRule.tan_sum hc hsc, RealRule.tan_sum hc hsc]
      have x₃ := mul_pos x₁ hW
      refine ⟨⟨hc, hz₀⟩, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _, hD, hD₀,
                ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "a" (by decide) (by decide), hE "b" (by decide)
        (by decide), hE "p" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by
        decide) (by decide), inv_pow, RealRule.tan_sum hc hsc]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        rw [Real.mul_rpow x₁.le hW.le]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) ^ env "p" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ env "p" = K at *
        field_simp
      · rw [Real.mul_rpow x₁.le hW.le, Real.rpow_add hW, Real.rpow_two]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) ^ env "p" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ env "p" = K at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ = W at *
        field_simp)⟩

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ =>
    away_abstract (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 1) rfl)
      (by simp [rule17, AbstractableCond, Abstractable, Expr.args]) (by simp [rule17, Abstractable])
      (by simp [rule17, Abstractable]) (by simp [rule17, Abstractable]) (by simp [rule17, Abstractable])
      (by simp [Abstractable]) (trig_away (a := "e") (b := "f") .cos (by decide) (by decide) (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := value_ne_zero (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
      have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 4)
        rfl))
      refine ⟨hf₀, fun σ => env "z" * σ * (env "f")⁻¹, fun v => Real.sin (env "e" + env "f" * v) *
        (env "z")⁻¹, fun v hc hF => ?_⟩
      dsimp only [rule17, abstractFn, TrigPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int,
        RealRule.def_bin, RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter,
        RealRule.def_root, RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF,
        RealRule.casts, RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
      obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
      have hc' := abs_pos.2 hc
      have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (env "z")⁻¹) ^ 2 = q
        * Real.sin (env "e" + env "f" * v) ^ 2 := fun q => by field_simp
      have z₂ : 1 + -1 * Real.sin (env "e" + env "f" * v) ^ 2 = |Real.cos (env "e" + env "f" * v)| ^
        2 := by
        rw [sq_abs]
        linarith
      rw [s₀, z₁, z₁, z₂]
      refine ⟨hz₀, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _,
                hD.mul_const (env "z")⁻¹, mul_ne_zero hf₁ (inv_ne_zero hz₀), ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide)
        (by decide), Real.sqrt_sq_eq_abs]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        exact s₂.symm
      · rw [Real.sqrt_sq (abs_nonneg _)]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) ^ env "p" = T at *
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        first | linear_combination T * s₂ | linear_combination -T * s₂)⟩

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ =>
    away_abstract (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 2) rfl)
      (by simp [rule20, AbstractableCond, Abstractable, Expr.args]) (by simp [rule20, Abstractable])
      (by simp [rule20, Abstractable]) (by simp [rule20, Abstractable]) (by simp [rule20, Abstractable])
      (by simp [Abstractable]) (trig_away (a := "e") (b := "f") .cos (by decide) (by decide) (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := value_ne_zero (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 2)
        rfl))
      have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
      have hm : ∃ k : ℤ, env "m" * 2⁻¹ = k := by
        simpa [abstractFn, evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
      refine ⟨hf₀, fun σ => env "z" ^ (env "m" + 1) * σ * (env "f")⁻¹, fun v => Real.sin (env "e" +
        env "f" * v) * (env "z")⁻¹, fun v hc hF => ?_⟩
      dsimp only [rule20, abstractFn, TrigPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int,
        RealRule.def_bin, RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter,
        RealRule.def_root, RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF,
        RealRule.casts, RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
      obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
      have hc' := abs_pos.2 hc
      have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (env "z")⁻¹) ^ 2 = q
        * Real.sin (env "e" + env "f" * v) ^ 2 := fun q => by field_simp
      have z₂ : 1 + -1 * Real.sin (env "e" + env "f" * v) ^ 2 = |Real.cos (env "e" + env "f" * v)| ^
        2 := by
        rw [sq_abs]
        linarith
      rw [s₀, z₁, z₁, z₂]
      have hm₁ := RealRule.int_of_half hm
      have k₀ := (Real.rpow_pos_of_pos hc' (env "m")).ne'
      have hz := RealRule.rpow_ne (.inl hm₁) hz₀
      have hz₁ : 0 < env "z" ∨ env "z" ≠ 0 ∧ ∃ k : ℤ, env "m" + 1 = k := .inr ⟨hz₀, hm₁.imp' (· + 1)
        fun k h => by
        rw [h]
        push_cast
        rfl⟩
      have hs : Real.sin (env "e" + env "f" * v) ≠ 0 := hF.1.elim (fun h => h.ne') fun h => h.1
      have hx' : 0 < Real.sin (env "e" + env "f" * v) * (env "z")⁻¹ ∨ Real.sin (env "e" + env "f" *
        v) * (env "z")⁻¹ ≠ 0 ∧ ∃ k : ℤ, env "m" = k :=
        .inr ⟨mul_ne_zero hs (inv_ne_zero hz₀), hm₁⟩
      refine ⟨hz₀, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _,
                hD.mul_const (env "z")⁻¹, mul_ne_zero hf₁ (inv_ne_zero hz₀), ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide)
        (by decide), hE "m" (by decide) (by decide), Real.sqrt_sq_eq_abs]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        linear_combination -(env "z" ^ (env "m" + 1)) * s₂
      · rw [Real.sqrt_sq (abs_nonneg _), RealRule.div_int hm₁, Real.rpow_add_one hz₀]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) ^ env "p" = T at *
        generalize Real.sin (env "e" + env "f" * v) ^ env "m" = L at *
        generalize env "z" ^ env "m" = Z at *
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        first | linear_combination (L * T) * s₂ | linear_combination -(L * T) * s₂)⟩

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads], fun E _ =>
    antiderivSubstHoldsF_abstract (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 2) rfl)
      (by simp [rule24, AbstractableCond, Abstractable, Expr.args]) (by simp [rule24, Abstractable])
      (by simp [rule24, Abstractable]) (by simp [rule24, Abstractable]) (by simp [rule24, Abstractable])
      (trig_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := value_ne_zero (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 2)
        rfl))
      have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
      have hm : ∃ k : ℤ, env "m" * 2⁻¹ = k := by
        simpa [abstractFn, evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
      refine ⟨fun σ => env "z" * σ * (env "f")⁻¹, fun v => Real.sin (env "e" + env "f" * v) * (env
        "z")⁻¹, fun v hF => ?_⟩
      dsimp only [rule24, abstractFn, TrigPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int,
        RealRule.def_bin, RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter,
        RealRule.def_root, RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF,
        RealRule.casts, RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.elim (fun h => h.ne') fun h => h.1
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
      obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
      have hc' := abs_pos.2 hc
      have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (env "z")⁻¹) ^ 2 = q
        * Real.sin (env "e" + env "f" * v) ^ 2 := fun q => by field_simp
      have z₂ : 1 + -1 * Real.sin (env "e" + env "f" * v) ^ 2 = |Real.cos (env "e" + env "f" * v)| ^
        2 := by
        rw [sq_abs]
        linarith
      rw [s₀, z₁, z₁, z₂]
      have hm₁ := RealRule.int_of_half hm
      have k₀ := (Real.rpow_pos_of_pos hc' (env "m")).ne'
      refine ⟨hc, hz₀, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _,
                hD.mul_const (env "z")⁻¹, mul_ne_zero hf₁ (inv_ne_zero hz₀), ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide)
        (by decide), Real.sqrt_sq_eq_abs]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        exact s₂.symm
      · rw [RealRule.sq_rpow_sub hc', RealRule.rpow_even hm]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) ^ env "p" = T at *
        generalize |Real.cos (env "e" + env "f" * v)| ^ env "m" = K at *
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        first | linear_combination T * s₂ | linear_combination -T * s₂)⟩

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun E _ =>
    antiderivSubstHoldsF_abstract (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 2) rfl)
      (by simp [rule28, AbstractableCond, Abstractable, Expr.args]) (by simp [rule28, Abstractable])
      (by simp [rule28, Abstractable]) (by simp [rule28, Abstractable]) (by simp [rule28, Abstractable])
      (trig_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := value_ne_zero (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 2)
        rfl))
      have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
      have hm : ∃ k : ℤ, env "m" * 2⁻¹ = k := by
        simpa [abstractFn, evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
      refine ⟨fun σ => env "z" ^ (env "m" + 1) * σ * (env "f")⁻¹, fun v => Real.sin (env "e" + env
        "f" * v) * (env "z")⁻¹, fun v hF => ?_⟩
      dsimp only [rule28, abstractFn, TrigPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int,
        RealRule.def_bin, RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter,
        RealRule.def_root, RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF,
        RealRule.casts, RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := by
        (try casesm* _ ∧ _)
        assumption
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
      obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
      have hc' := abs_pos.2 hc
      have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (env "z")⁻¹) ^ 2 = q
        * Real.sin (env "e" + env "f" * v) ^ 2 := fun q => by field_simp
      have z₂ : 1 + -1 * Real.sin (env "e" + env "f" * v) ^ 2 = |Real.cos (env "e" + env "f" * v)| ^
        2 := by
        rw [sq_abs]
        linarith
      rw [s₀, z₁, z₁, z₂]
      have hm₁ := RealRule.int_of_half hm
      have k₀ := (Real.rpow_pos_of_pos hc' (env "m")).ne'
      have hz := RealRule.rpow_ne (.inl hm₁) hz₀
      have hz₁ : 0 < env "z" ∨ env "z" ≠ 0 ∧ ∃ k : ℤ, env "m" + 1 = k := .inr ⟨hz₀, hm₁.imp' (· + 1)
        fun k h => by
        rw [h]
        push_cast
        rfl⟩
      have hs : Real.sin (env "e" + env "f" * v) ≠ 0 := left_ne_zero_of_mul (hF.1.2.elim (fun h =>
        h.ne') fun h => h.1)
      have hx' : 0 < Real.sin (env "e" + env "f" * v) * (env "z")⁻¹ ∨ Real.sin (env "e" + env "f" *
        v) * (env "z")⁻¹ ≠ 0 ∧ ∃ k : ℤ, env "m" = k :=
        .inr ⟨mul_ne_zero hs (inv_ne_zero hz₀), hm₁⟩
      refine ⟨hc, hz₀, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _,
                hD.mul_const (env "z")⁻¹, mul_ne_zero hf₁ (inv_ne_zero hz₀), ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide)
        (by decide), hE "m" (by decide) (by decide), Real.sqrt_sq_eq_abs]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        linear_combination -(env "z" ^ (env "m" + 1)) * s₂
      · rw [RealRule.sq_rpow_add hc', RealRule.div_int hm₁, RealRule.div_int hm₁, Real.rpow_add_one
        hz₀, RealRule.rpow_even (u := Real.cos (env "e" + env "f" * v)) hm]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) ^ env "p" = T at *
        generalize |Real.cos (env "e" + env "f" * v)| ^ env "m" = K at *
        generalize Real.sin (env "e" + env "f" * v) ^ env "m" = L at *
        generalize env "z" ^ env "m" = Z at *
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        first | linear_combination (L * T) * s₂ | linear_combination -(L * T) * s₂)⟩

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun E _ =>
    antiderivSubstHoldsF_abstract (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 1) rfl)
      (by simp [rule33, AbstractableCond, Abstractable, Expr.args]) (by simp [rule33, Abstractable])
      (by simp [rule33, Abstractable]) (by simp [rule33, Abstractable]) (by simp [rule33, Abstractable])
      (trig_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := value_ne_zero (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
      have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 2)
        rfl))
      have hm : ∃ k : ℤ, env "m" * 2⁻¹ = k := by
        simpa [abstractFn, evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
      refine ⟨fun σ => env "z" * σ * (env "f")⁻¹, fun v => Real.sin (env "e" + env "f" * v) * (env
        "z")⁻¹, fun v hF => ?_⟩
      dsimp only [rule33, abstractFn, TrigPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int,
        RealRule.def_bin, RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter,
        RealRule.def_root, RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF,
        RealRule.casts, RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.1.elim (fun h => h.ne') fun h => h.1
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
      obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
      have hc' := abs_pos.2 hc
      have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (env "z")⁻¹) ^ 2 = q
        * Real.sin (env "e" + env "f" * v) ^ 2 := fun q => by field_simp
      have z₂ : 1 + -1 * Real.sin (env "e" + env "f" * v) ^ 2 = |Real.cos (env "e" + env "f" * v)| ^
        2 := by
        rw [sq_abs]
        linarith
      rw [s₀, z₁, z₁, z₂]
      have hm₁ := RealRule.int_of_half hm
      have k₀ := (Real.rpow_pos_of_pos hc' (env "m")).ne'
      have z₃ : env "d" * env "z" * (Real.sin (env "e" + env "f" * v) * (env "z")⁻¹) = env "d" *
        Real.sin (env "e" + env "f" * v) := by field_simp
      rw [z₃]
      refine ⟨hc, hz₀, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _,
                hD.mul_const (env "z")⁻¹, mul_ne_zero hf₁ (inv_ne_zero hz₀), ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide)
        (by decide), Real.sqrt_sq_eq_abs]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        exact s₂.symm
      · rw [RealRule.sq_rpow_sub hc', RealRule.rpow_even hm]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) ^ env "p" = T at *
        generalize |Real.cos (env "e" + env "f" * v)| ^ env "m" = K at *
        generalize (env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = L at *
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        first | linear_combination (L * T) * s₂ | linear_combination -(L * T) * s₂)⟩

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun E _ =>
    away_abstract (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 1) rfl)
      (by simp [rule43, AbstractableCond, Abstractable, Expr.args]) (by simp [rule43, Abstractable])
      (by simp [rule43, Abstractable]) (by simp [rule43, Abstractable]) (by simp [rule43, Abstractable])
      (by simp [Abstractable]) (trig_away (a := "e") (b := "f") .cos (by decide) (by decide) (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := value_ne_zero (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
      have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 4)
        rfl))
      have hp : ¬ ∃ k : ℤ, env "p" = k := RealRule.half_sub_not_int (by
        simpa [abstractFn, evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
          (List.mem_of_getElem? (i := 0) rfl)))
      refine ⟨hf₀, fun _ => env "z" * (env "f")⁻¹, fun v => Real.sin (env "e" + env "f" * v) *
        (Real.cos (env "e" + env "f" * v))⁻¹ * (env "z")⁻¹, fun v hc hF => ?_⟩
      dsimp only [rule43, abstractFn, TrigPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int,
        RealRule.def_bin, RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter,
        RealRule.def_root, RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF,
        RealRule.casts, RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have p₄ : ∀ u : ℝ, u ^ (4 : ℝ) = u ^ 4 := fun u => by exact_mod_cast Real.rpow_natCast u 4
      simp only [p₄] at hF ⊢
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := (RealRule.hasStrictDerivAt_tan_line hc).mul_const (env "z")⁻¹
      have hW : 0 < (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ := by positivity
      have hD₀ : (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ * env "f" * (env "z")⁻¹ ≠ 0 := mul_ne_zero
        (mul_ne_zero hW.ne' hf₀) (inv_ne_zero hz₀)
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" +
        env "f" * v))⁻¹ * (env "z")⁻¹) ^ 2 = q * (Real.sin (env "e" + env "f" * v) * (Real.cos (env
        "e" + env "f" * v))⁻¹) ^ 2 := fun q => by field_simp
      have z₃ : env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" *
        v))⁻¹ * (env "z")⁻¹) ^ 2 = (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f"
        * v))⁻¹) ^ 2 := by field_simp
      have z₄ : ∀ q : ℝ, q * env "z" ^ 4 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" +
        env "f" * v))⁻¹ * (env "z")⁻¹) ^ 4 = q * (Real.sin (env "e" + env "f" * v) * (Real.cos (env
        "e" + env "f" * v))⁻¹) ^ 4 := fun q => by field_simp
      have z₂ : 1 + (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" * v))⁻¹) ^ 2 =
        (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ := by
        field_simp
        linarith
      have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 4 :=
        RealRule.pos_of_not_int hp (by
        (try casesm* _ ∧ _)
        assumption)
      have x₂ := Real.rpow_pos_of_pos x₁ (env "p")
      have hW₂ : 0 < (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ 2 := by positivity
      have k₁ := Real.rpow_pos_of_pos hW (2 * env "p")
      rw [z₁, z₄, z₃, z₂, RealRule.tan_sum₄ hc hsc]
      have x₃ := mul_pos x₁ hW₂
      refine ⟨⟨hc, hz₀⟩, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _, hD, hD₀,
                ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "a" (by decide) (by decide), hE "b" (by decide)
        (by decide), hE "p" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by
        decide) (by decide), inv_pow, RealRule.tan_sum₄ hc hsc]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        rw [Real.mul_rpow x₁.le hW₂.le, RealRule.sq_rpow hW.le]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 4) ^ env "p" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ (2 * env "p") = K at *
        field_simp
      · rw [Real.mul_rpow x₁.le hW₂.le, RealRule.sq_rpow hW.le, Real.rpow_add hW, Real.rpow_one]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 4) ^ env "p" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ (2 * env "p") = K at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ = W at *
        field_simp)⟩

end

end OSR.Rubi.S4_1_7
