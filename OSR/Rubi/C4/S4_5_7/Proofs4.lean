module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_5_7.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TanCarry
public import OSR.Toolkit.MonomialCarry

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule10_holdsF (K : PowerCalc I P) (A : FunCalc I) (T : TrigStrict I) :
    AntiderivSubstHoldsF I P "x" rule10.conditions rule10.body
      rule10.result rule10.integrals rule10.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF =>
    ⟨I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹,
      env "f" * (1 + I.tan (env "e" + env "f" * t) ^ 2) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  simp [rule10, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF,
    substAtF, K.pow_neg_one, K.pow_ofNat] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f,
    env "p" = p at *
  generalize I.ext.fn "ff" [e, f] = c at *
  obtain ⟨-, ⟨hd, hc⟩, -, -, hf, -⟩ := hcs
  obtain ⟨hs, hp⟩ := hF
  have ht : ∀ᶠ v in 𝓝 t, I.tanDefined (e + f * v) := hs.mono fun v => A.sec_defined_iff_tan.1
  have h1 : ∀ v, 1 + c ^ 2 * (I.tan (e + f * v) * c⁻¹) ^ 2 = 1 + I.tan (e + f * v) ^ 2 :=
    fun v => by field_simp
  have h2 : ∀ v, I.tanDefined (e + f * v) →
      a + b + 2 * b * c ^ 2 * (I.tan (e + f * v) * c⁻¹) ^ 2 +
        b * c ^ 4 * (I.tan (e + f * v) * c⁻¹) ^ 4 = a + b * I.fn .sec (e + f * v) ^ 4 := by
    intro v hv
    rw [show I.fn .sec (e + f * v) ^ 4 = (I.fn .sec (e + f * v) ^ 2) ^ 2 by ring,
      ← A.one_add_tan_sq hv]
    field_simp
    ring
  have h3 := A.one_add_tan_sq_ne ht.self_of_nhds
  refine ⟨⟨ht, hd, .inl hc⟩, (T.tan A ht.self_of_nhds).mul_const _, ⟨⟨hf, h3⟩, hc⟩,
    ⟨⟨hd, ?_⟩, hd, ?_⟩, ?_, hd, .inl hf⟩
  · filter_upwards [ht, hp] with v h4 h5
    rwa [h2 v h4]
  · filter_upwards [ht] with v h4
    rw [h1]
    exact .inl (A.one_add_tan_sq_ne h4)
  · rw [h1, h2 t ht.self_of_nhds]
    field_simp

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (TrigStrict.realWith E)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (TrigStrict.complexWith E)⟩

end

/-! Substitutions by sin, cos, tan, and cot. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule3_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule3.x rule3.conditions rule3.body rule3.result
      rule3.integrals rule3.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.var (m := "b") (by decide) (by decide)) s) (.inv K (.var (m := "f") (by decide) (by
      decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) (env "b") (.tan A) (by
      field_simp) (fun _ h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_sec A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hE : evalF I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_tan _ hC0
    exact (S.sec_square_pow K rfl hq2 hE (by decide) (by decide))

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ =>
    rule3_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads], fun E _ =>
    rule3_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule9_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule9.x rule9.conditions rule9.body rule9.result
      rule9.integrals rule9.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_sec A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hE : evalF I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [one_mul]) (Down.quotient_one K hq1 (S.tan_quad K rfl)
      (Agree.down (.pow (S.sec_square K rfl hq2 hE (S.var (by decide)) (S.var (by decide))) (S.var
      (by decide)) (by decide))) (by simp))

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule11_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule11.x rule11.conditions rule11.body rule11.result
      rule11.integrals rule11.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_sec A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hE : evalF I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [one_mul]) (Down.quotient_one K hq1 (S.tan_quad K rfl)
      (Agree.down (.pow (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (S.sec_even K rfl
      hq1 hq2 hE hn (.half K (S.int_var (m := "n") hn (by decide)) (jn) (by ring)) (by ring))))
      (S.var (by decide)) (by decide))) (by simp))

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun E _ =>
    rule11_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun E _ =>
    rule11_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule13_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule13.x rule13.conditions rule13.body rule13.result
      rule13.integrals rule13.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) (evalF I P env (.fn "ff" (.args
      [.var "e", .var "f"])) ^ (2 * jm : ℤ)) (.tan A) (by field_simp) (fun _ h => A.tan_of _ h) (fun
      _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_sec A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalF I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_tan _ hC0)
    have hE : evalF I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [mul_one]) (Down.quotient K hq1 (S.tan_quad K rfl) (.mul hq1
      (S.down_sin K hq2 hS hm (by decide)) (Agree.down (.pow (.app2 _ (S.var (by decide)) (.app2 _
      (S.var (by decide)) (S.sec_even K rfl hq1 hq2 hE hn (.half K (S.int_var (m := "n") hn (by
      decide)) (jn) (by ring)) (by ring)))) (S.var (by decide)) (by decide)))) (.add (.half K
      (S.int_var (m := "m") hm (by decide)) (jm) (by ring)) (.lit 1)) (by ring))

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    rule13_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    rule13_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule21_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule21.x rule21.conditions rule21.body rule21.result
      rule21.integrals rule21.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.var (m := "b") (by decide) (by decide)) s) (.inv K (.var (m := "f") (by decide) (by
      decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) (env "b") (.tan A) (by
      field_simp) (fun _ h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_tan A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalF I P _ (.app1 .tan _) = _ := congrArg (I.tan) hφ
    have hE : evalF I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_tan _ hC0
    exact (.mul_left (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by decide))
      (S.sec_square_pow K rfl hq2 hE (by decide) (by decide)))

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ =>
    rule21_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads], fun E _ =>
    rule21_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule22_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule22.x rule22.conditions rule22.body rule22.result
      rule22.integrals rule22.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_tan A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalF I P _ (.app1 .tan _) = _ := congrArg (I.tan) hφ
    have hE : evalF I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [one_mul]) (Down.quotient_one K hq1 (S.tan_quad K rfl)
      (Agree.down (.app2 _ (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by decide))
      (.pow (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (S.sec_even K rfl hq1 hq2 hE hn
      (.half K (S.int_var (m := "n") hn (by decide)) (jn) (by ring)) (by ring)))) (S.var (by decide))
      (by decide)))) (by simp))

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ =>
    rule22_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads], fun E _ =>
    rule22_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule27_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule27.x rule27.conditions rule27.body rule27.result
      rule27.integrals rule27.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.second_order (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_of_sec A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hE : evalF I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_tan _ hC0
    exact Carry.congr (by simp only [one_mul]) (Down.product K hq1 (S.tan_quad K rfl) (.absorb hq1
      (S.absorb_sec K hq2 hE hm) (Agree.down (.pow (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by
      decide)) (S.sec_even K rfl hq1 hq2 hE hn (.half K (S.int_var (m := "n") hn (by decide)) (jn)
      (by ring)) (by ring)))) (S.var (by decide)) (by decide)))) (.add (.half K (S.int_var (m := "m")
      hm (by decide)) (jm) (by ring)) (.mul (.lit (-1)) (.lit 1))) (by ring))

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ =>
    rule27_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ =>
    rule27_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule14_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule14.x rule14.conditions rule14.body rule14.result
      rule14.integrals rule14.substs :=
  antiderivSubstHoldsF_pair (by decide) (.cos A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.mul (.int (-1)) s) (.inv K (.var (m := "f") (by decide) (by decide))
      h0f))
    refine ⟨_, _, _, _, fr.line K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_sec A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_of_pow K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨trivial, hsin, evalF I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, I.cos u, hδ,
      one_ne_zero, hcos, rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.spot_of v ((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.cos u)
      (I.cos u) (by field_simp)
    have fs : I.cos u = N.mon 0 0 0 1 := by simp [Bases.mon, hb, ht]
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.cos u ^ 2 = N.mon 0 0 2 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalF I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [Bases.mon,
      hc', mul_comm])
    have vsec : evalF I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 0 (-1) := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [Bases.mon, hc', ht])
    exact Mono.congr (.right (.left (.absorb (m := "m") K vsin hm (.pow (l := "p") K (.add_rev
      (.right (.of_agree (S.var (by decide))) (.pow K (.scaled S fs) (S.int_var (m := "n") hn (by
      decide)))) (.absorb_right (m := "n") K vsec hn (.of_agree (S.var (by decide)))) (by ring) (by
      ring) (by ring) (by ring)) hp (S.off "p" (by decide)))) (.pow K (.sub_square S K ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (S.int_var (m := "m") hm (by decide)) (.mul (.lit (-1)) (.lit
      1))) (jm) (by ring)))) (.pow K (.pow K (.scaled S fs) (.mul (S.int_var (m := "n") hn (by
      decide)) (S.int_var (m := "p") hp (by decide)))) (.lit (-1)))) (by ring) (by ring) (by ring)
      (by ring)

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ =>
    rule14_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads], fun E _ =>
    rule14_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule15_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule15.x rule15.conditions rule15.body rule15.result
      rule15.integrals rule15.substs :=
  antiderivSubstHoldsF_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0m : env "m" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "f") (by decide) (by decide))
      (.pow_int (z := 2 * jm + 1) K s hδ (.var (m := "m") (by decide) (by decide)) hm)) (mul_ne_zero
      h0f (zpow_ne_zero _ hδ))))
    refine ⟨_, _, _, _, fr.line K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_sec A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_of_pow K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), evalF I P env (.fn "ff"
      (.args [.var "e", .var "f"])), 1, (I.fn .sec) u, hδ, one_ne_zero, (A.sec_eq u ▸ inv_ne_zero
      hcos), rfl, fun N ha hb hc' ht hφ => ⟨-2 * jm - 2, 0, ?_, ?_⟩⟩
    · rw [show N.a ^ (-2 * jm - 2 : ℤ) = (evalF I P env (.fn "ff" (.args [.var "e", .var "f"])) ^
      (2 * jm + 1 : ℤ))⁻¹ * evalF I P env (.fn "ff" (.args [.var "e", .var "f"])) ^ (-1 : ℤ) from (by
          rw [ha, ← zpow_neg, ← zpow_add₀ hδ]
          congr 1
          ring)
      , hb]; push_cast; field_simp
    have S := fr.spot_of v ((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * (I.fn .sec)
      u) ((I.fn .sec) u) (by field_simp)
    have hT : evalF I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = (I.fn .sec) u := congrArg ((I.fn .sec)) hφ
    have fx : Function.update env "x" ((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      (I.fn .sec) u) "x" = N.mon (-1) 0 0 1 := (Function.update_self ..).trans (by simp [Bases.mon,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (I.fn .sec) u ^ 2 = N.mon 0 0 2 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalF I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 1 (-1) := (congrArg I.sin hφ).trans (by
          rw [A.sin_tan _ hcos]
          simp [Bases.mon, hc', ht, A.sec_eq, mul_comm])
    exact Mono.congr (.right (.left (.absorb (m := "m") K vsin hm (.of_agree (.pow (.app2 _ (S.var
      (by decide)) (.app2 _ (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by
      decide)) (by decide)))) (S.var (by decide)) (by decide)))) (.pow K (.add_square S K ⟨trivial,
      by simp only [evalF, Int.cast_neg, Int.cast_one]⟩ q1) (.half K (.add (S.int_var (m := "m") hm
      (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.pow K (.var fx) (.add
      (S.int_var (m := "m") hm (by decide)) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring)
      (by ring)

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    rule15_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    rule15_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule19_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule19.x rule19.conditions rule19.body rule19.result
      rule19.integrals rule19.substs :=
  antiderivSubstHoldsF_pair (by decide) (.cos A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have h0m : env "m" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have h0n : env "n" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 8) rfl))
    have h0p : env "p" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 9) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.int (-1)) (.inv K (.mul (.var (m := "f") (by decide) (by decide))
      (.pow_int (z := jn * jp + 2 * jm) K s hδ (.add (.add (.var (m := "m") (by decide) (by decide))
      (.mul (.var (m := "n") (by decide) (by decide)) (.var (m := "p") (by decide) (by decide))))
      (.mul (.int (-1)) (.int 1))) (by
          rw [hm, hn, hp]
          push_cast
          ring)))
      (mul_ne_zero h0f (zpow_ne_zero _ hδ))))
    refine ⟨_, _, _, _, fr.line K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_sec A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_of_pow K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "m" (by decide) hF)
    refine ⟨trivial, hsin, evalF I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, I.cos u, hδ,
      one_ne_zero, hcos, rfl, fun N ha hb hc' ht hφ => ⟨-jn * jp - 2 * jm - 1, 0, ?_, ?_⟩⟩
    · rw [show N.a ^ (-jn * jp - 2 * jm - 1 : ℤ) = (evalF I P env (.fn "ff" (.args [.var "e", .var
      "f"])) ^ (jn * jp + 2 * jm : ℤ))⁻¹ * evalF I P env (.fn "ff" (.args [.var "e", .var "f"])) ^
      (-1 : ℤ) from (by
          rw [ha, ← zpow_neg, ← zpow_add₀ hδ]
          congr 1
          ring)
      , hb]; push_cast; field_simp
    have S := fr.spot_of v ((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.cos u)
      (I.cos u) (by field_simp)
    have fs : I.cos u = N.mon 0 0 0 1 := by simp [Bases.mon, hb, ht]
    have fx : Function.update env "x" ((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.cos u) "x" = N.mon (-1) 0 0 1 := (Function.update_self ..).trans (by simp [Bases.mon, ha, hb,
      ht, mul_comm])
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.cos u ^ 2 = N.mon 0 0 2 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 1 (-1) := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [Bases.mon, hc', ht])
    have vsec : evalF I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 0 (-1) := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [Bases.mon, hc', ht])
    exact Mono.congr (.right (.left (.absorb (m := "m") K vtan hm (.pow (l := "p") K (.add_rev
      (.right (.of_agree (S.var (by decide))) (.pow K (.scaled S fs) (S.int_var (m := "n") hn (by
      decide)))) (.absorb_right (m := "n") K vsec hn (.of_agree (S.var (by decide)))) (by ring) (by
      ring) (by ring) (by ring)) hp (S.off "p" (by decide)))) (.pow K (.sub_square S K ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (S.int_var (m := "m") hm (by decide)) (.mul (.lit (-1)) (.lit
      1))) (jm) (by ring)))) (.pow K (.pow K (.var fx) (.add (S.int_var (m := "m") hm (by decide))
      (.mul (S.int_var (m := "n") hn (by decide)) (S.int_var (m := "p") hp (by decide))))) (.lit
      (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ =>
    rule19_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads], fun E _ =>
    rule19_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule20_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule20.x rule20.conditions rule20.body rule20.result
      rule20.integrals rule20.substs :=
  antiderivSubstHoldsF_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 5) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.int 1) (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.line K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_sec A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_of_pow K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "m" (by decide) hF)
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), evalF I P env (.fn "ff"
      (.args [.var "e", .var "f"])), 1, (I.fn .sec) u, hδ, one_ne_zero, (A.sec_eq u ▸ inv_ne_zero
      hcos), rfl, fun N ha hb hc' ht hφ => ⟨-1, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.spot_of v ((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * (I.fn .sec)
      u) ((I.fn .sec) u) (by field_simp)
    have hT : evalF I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = (I.fn .sec) u := congrArg ((I.fn .sec)) hφ
    have fx : Function.update env "x" ((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      (I.fn .sec) u) "x" = N.mon (-1) 0 0 1 := (Function.update_self ..).trans (by simp [Bases.mon,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (I.fn .sec) u ^ 2 = N.mon 0 0 2 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 1 0 := (congrArg I.tan hφ).trans (by simp [Bases.mon,
      hc', mul_comm])
    exact Mono.congr (.right (.left (.absorb (m := "m") K vtan hm (.of_agree (.pow (.app2 _ (S.var
      (by decide)) (.app2 _ (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by
      decide)) (by decide)))) (S.var (by decide)) (by decide)))) (.pow K (.add_square S K ⟨trivial,
      by simp only [evalF, Int.cast_neg, Int.cast_one]⟩ q1) (.half K (.add (S.int_var (m := "m") hm
      (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.var fx) (.lit (-1)))) (by
      ring) (by ring) (by ring) (by ring)

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ =>
    rule20_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads], fun E _ =>
    rule20_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule28_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule28.x rule28.conditions rule28.body rule28.result
      rule28.integrals rule28.substs :=
  antiderivSubstHoldsF_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.line K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_sec A (by decide) hF
    refine ⟨trivial, hcos, evalF I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, 1, hδ,
      one_ne_zero, one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.spot_of v ((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.sin u)
      (I.sin u) (by field_simp)
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.sin u ^ 2 = N.mon 0 0 2 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalF I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [Bases.mon, hc', mul_comm])
    exact Mono.congr (.right (.absorb (m := "m") K vsec hm (.pow (l := "p") K (.add_rev (.right
      (.of_agree (S.var (by decide))) (.pow K (.sub_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K
      (S.int_var (m := "n") hn (by decide)) (jn) (by ring)))) (.absorb_right (m := "n") K vsec hn
      (.of_agree (S.var (by decide)))) (by ring) (by ring) (by ring) (by ring)) hp (S.off "p" (by
      decide)))) (.pow K (.pow K (.sub_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (.add
      (S.int_var (m := "m") hm (by decide)) (.mul (S.int_var (m := "n") hn (by decide)) (S.int_var (m
      := "p") hp (by decide)))) (.lit 1)) (jn * jp + jm + 1) (by ring))) (.lit (-1)))) (by ring) (by
      ring) (by ring) (by ring)

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun E _ =>
    rule28_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads], fun E _ =>
    rule28_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule29_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule29.x rule29.conditions rule29.body rule29.result
      rule29.integrals rule29.substs :=
  antiderivSubstHoldsF_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.line K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_sec A (by decide) hF
    refine ⟨trivial, hcos, evalF I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, 1, hδ,
      one_ne_zero, one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.spot_of v ((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.sin u)
      (I.sin u) (by field_simp)
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.sin u ^ 2 = N.mon 0 0 2 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalF I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [Bases.mon, hc', mul_comm])
    exact Mono.congr (.right (.absorb (m := "m") K vsec hm (.of_agree (.pow (Mono.agree (.add
      (.of_agree (S.var (by decide))) (.right (.absorb_right (m := "n") K vsec hn (.of_agree (S.var
      (by decide)))) (.pow K (.pow K (.sub_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.int_var
      (m := "n") hn (by decide)) (jn) (by ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by
      ring)) (by ring) (by ring) (by ring) (by ring)) (S.var (by decide)) (by decide)))) (.pow K
      (.pow K (.sub_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (S.int_var (m := "m") hm
      (by decide)) (.lit 1)) (jm + 1) (by ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by
      ring)

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads], fun E _ =>
    rule29_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads], fun E _ =>
    rule29_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

end OSR.Rubi.S4_5_7
