module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_3_4_2.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.TanCarry

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_4_2

/-! Substitutions by sin, cos, tan, and cot. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule24_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule24.x rule24.conditions rule24.body rule24.result
      rule24.integrals rule24.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_tan A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalF I P _ (.app1 .tan _) = _ := congrArg (I.tan) hφ
    exact Carry.congr (by simp only [one_mul]) (Down.quotient_one K hq1 (S.tan_quad K rfl)
      (Agree.down (.app2 _ (.app2 _ (.pow (.app2 _ (S.var (by decide)) (S.scaled hT (S.var (by
      decide)))) (S.var (by decide)) (by decide)) (.pow (.app2 _ (S.var (by decide)) (S.scaled hT
      (S.var (by decide)))) (S.var (by decide)) (by decide))) (.app2 _ (.app2 _ (S.var (by decide))
      (S.scaled hT (S.var (by decide)))) (S.scaled_pow K hT (S.var (by decide)) 2)))) (by simp))

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads], fun E _ =>
    rule24_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads], fun E _ =>
    rule24_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule25_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule25.x rule25.conditions rule25.body rule25.result
      rule25.integrals rule25.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_tan A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalF I P _ (.app1 .tan _) = _ := congrArg (I.tan) hφ
    exact Carry.congr (by simp only [one_mul]) (Down.quotient_one K hq1 (S.tan_quad K rfl)
      (Agree.down (.app2 _ (.app2 _ (.pow (.app2 _ (S.var (by decide)) (S.scaled hT (S.var (by
      decide)))) (S.var (by decide)) (by decide)) (.pow (.app2 _ (S.var (by decide)) (S.scaled hT
      (S.var (by decide)))) (S.var (by decide)) (by decide))) (.app2 _ (S.var (by decide))
      (S.scaled_pow K hT (S.var (by decide)) 2)))) (by simp))

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ =>
    rule25_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads], fun E _ =>
    rule25_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

end OSR.Rubi.S4_3_4_2
