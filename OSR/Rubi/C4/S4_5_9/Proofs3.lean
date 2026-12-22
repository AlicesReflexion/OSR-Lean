module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_5_9.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.TanCarry

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_9

/-! Substitutions by sin, cos, tan, and cot. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule9_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule9.x rule9.conditions rule9.body rule9.result
      rule9.integrals rule9.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hn2 := double_param (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn
    have hb0 : env "e" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "e") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) (evalF I P env (.fn "f" (.args
      [.var "d", .var "e"])) ^ (2 * jm : ℤ)) (.tan A) (by field_simp) (fun _ h => A.tan_of _ h) (fun
      _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_sec A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalF I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_tan _ hC0)
    have hE : evalF I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [mul_one]) (Down.quotient K hq1 (S.tan_quad K rfl) (.mul hq1
      (S.down_sin K hq2 hS hm (by decide)) (Agree.down (.pow (.app2 _ (.app2 _ (S.var (by decide))
      (.app2 _ (S.var (by decide)) (S.sec_even K rfl hq1 hq2 hE hn (.half K (S.int_var (m := "n") hn
      (by decide)) (jn) (by ring)) (by ring)))) (.app2 _ (S.var (by decide)) (S.sec_even K rfl hq1
      hq2 hE hn2 (S.int_var (m := "n") hn (by decide)) (by ring)))) (S.var (by decide)) (by
      decide)))) (.add (.half K (S.int_var (m := "m") hm (by decide)) (jm) (by ring)) (.lit 1)) (by
      ring))

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule10_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule10.x rule10.conditions rule10.body rule10.result
      rule10.integrals rule10.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hn2 := double_param (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn
    have hb0 : env "e" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) (.pow_succ K s hδ (by decide) (by decide) hm)) (.inv K (.var (m := "e") (by
      decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.sin) (evalF I P env (.fn "f" (.args
      [.var "d", .var "e"])) ^ (2 * jm : ℤ)) (.cot A) (by
          push_cast
          field_simp)
      (fun _ h => A.cot_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.sin _ ≠ 0 := fr.ne_of_csc A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalF I P _ (.app1 .cos _) = _ := (congrArg I.cos hφ).trans (A.cos_cot _ hC0)
    have hE : evalF I P _ (.app1 .csc _) = _ := (congrArg (I.fn .csc) hφ).trans (A.csc_eq _)
    have hq2 := A.sin_sq_cot _ hC0
    exact Carry.congr (by simp only [mul_one]) (Down.quotient K hq1 (S.tan_quad K rfl) (.mul hq1
      (S.down_sin K hq2 hS hm (by decide)) (Agree.down (.pow (.app2 _ (.app2 _ (S.var (by decide))
      (.app2 _ (S.var (by decide)) (S.sec_even K rfl hq1 hq2 hE hn (.half K (S.int_var (m := "n") hn
      (by decide)) (jn) (by ring)) (by ring)))) (.app2 _ (S.var (by decide)) (S.sec_even K rfl hq1
      hq2 hE hn2 (S.int_var (m := "n") hn (by decide)) (by ring)))) (S.var (by decide)) (by
      decide)))) (.add (.half K (S.int_var (m := "m") hm (by decide)) (jm) (by ring)) (.lit 1)) (by
      ring))

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ =>
    rule10_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads], fun E _ =>
    rule10_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

end OSR.Rubi.S4_5_9
