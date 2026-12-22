module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_8.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.TanCarry

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_8

/-! Substitutions by sin, cos, tan, and cot. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule3_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule3.x rule3.conditions rule3.body rule3.result
      rule3.integrals rule3.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 3) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jp, hp⟩ := even_param K (n := "p") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jq, hq⟩ := even_param K (n := "q") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "e" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 6) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) s) (.inv K (.var (m := "e") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.sin) 1 (.cot A) (by
          push_cast
          field_simp)
      (fun _ h => A.cot_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.sin _ ≠ 0 := fr.ne_of_pow K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hC : evalF I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hS : evalF I P _ (.app1 .cos _) = _ := (congrArg I.cos hφ).trans (A.cos_cot _ hC0)
    have hq2 := A.sin_sq_cot _ hC0
    exact Carry.congr (by simp only [one_zpow, one_mul]) (Down.quotient K hq1 (S.tan_quad K rfl)
      (.absorb hq1 (S.absorb_cos K hq2 hC hm) (.pow K (.add (.add (.lift K hq1 (S.tan_quad K rfl)
      (Agree.down (S.var (by decide))) (.half K (S.int_var (m := "p") hp (by decide)) (jp) (by
      ring))) (S.coefficient K (S.var (by decide)) hp (by decide) (S.down_sin K hq2 hS hp (by
      decide))) (by ring)) (.lift K hq1 (S.tan_quad K rfl) (.absorb_right hq1 (S.absorb_cos K hq2 hC
      hq) (Agree.down (S.var (by decide)))) (.add (.half K (S.int_var (m := "p") hp (by decide)) (jp)
      (by ring)) (.half K (.mul (.lit (-1)) (S.int_var (m := "q") hq (by decide))) ((-1) * jq) (by
      ring)))) (by ring)) hn (S.off "n" (by decide)))) (.add (.add (.half K (S.int_var (m := "m") hm
      (by decide)) (jm) (by ring)) (.half K (.mul (S.int_var (m := "n") hn (by decide)) (S.int_var (m
      := "p") hp (by decide))) (jn * jp) (by ring))) (.lit 1)) (by ring))

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ =>
    rule3_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads], fun E _ =>
    rule3_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule4_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule4.x rule4.conditions rule4.body rule4.result
      rule4.integrals rule4.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 3) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jp, hp⟩ := even_param K (n := "p") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jq, hq⟩ := even_param K (n := "q") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "e" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 6) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "e") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_pow K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hC : evalF I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hS : evalF I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_tan _ hC0)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [one_zpow, one_mul]) (Down.quotient K hq1 (S.tan_quad K rfl)
      (.absorb hq1 (S.absorb_cos K hq2 hC hm) (.pow K (.add (.add (.lift K hq1 (S.tan_quad K rfl)
      (Agree.down (S.var (by decide))) (.half K (S.int_var (m := "p") hp (by decide)) (jp) (by
      ring))) (S.coefficient K (S.var (by decide)) hp (by decide) (S.down_sin K hq2 hS hp (by
      decide))) (by ring)) (.lift K hq1 (S.tan_quad K rfl) (.absorb_right hq1 (S.absorb_cos K hq2 hC
      hq) (Agree.down (S.var (by decide)))) (.add (.half K (S.int_var (m := "p") hp (by decide)) (jp)
      (by ring)) (.half K (.mul (.lit (-1)) (S.int_var (m := "q") hq (by decide))) ((-1) * jq) (by
      ring)))) (by ring)) hn (S.off "n" (by decide)))) (.add (.add (.half K (S.int_var (m := "m") hm
      (by decide)) (jm) (by ring)) (.half K (.mul (S.int_var (m := "n") hn (by decide)) (S.int_var (m
      := "p") hp (by decide))) (jn * jp) (by ring))) (.lit 1)) (by ring))

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ =>
    rule4_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ =>
    rule4_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

end OSR.Rubi.S4_1_8
