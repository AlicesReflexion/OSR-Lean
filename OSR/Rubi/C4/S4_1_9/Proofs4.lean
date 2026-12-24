module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_9.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.TanCarry
public import OSR.Toolkit.PositiveFactor
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_9

/-! Substitutions by sin, cos, tan, and cot. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule15_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule15.x rule15.conditions rule15.body rule15.result
      rule15.integrals rule15.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "e" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "e") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.first_order 1 (.sin A) (by field_simp) (fun _ h => h) fun v
      hF => ?_⟩
    have hc0 : I.cos _ ≠ 0 := fr.ne_of_pow K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hT : evalF I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hC : evalF I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hq := (FirstOrder.sin A).sq (env "d" + env "e" * v)
    rw [one_mul]
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (.app2 _ (.app2 _ (S.var (by decide))
      (.app2 _ (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by
      decide)))) (.app2 _ (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (.of_eq (hc _
      (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp [DefinedF]) (by simp [evalF]))
      (by decide)))) (S.var (by decide)) (by decide)))

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    rule15_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    rule15_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule16_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule16.x rule16.conditions rule16.body rule16.result
      rule16.integrals rule16.substs :=
  antiderivSubstHoldsF_line (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "e" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) s) (.inv K (.var (m := "e") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.line K _, fr.first_order 1 (.cos A) (by
          push_cast
          field_simp)
      (fun _ h => h) fun v hF => ?_⟩
    have hc0 : I.sin _ ≠ 0 := fr.ne_of_pow K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hT : evalF I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hC : evalF I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hq := (FirstOrder.cos A).sq (env "d" + env "e" * v)
    rw [one_mul]
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (.app2 _ (.app2 _ (S.var (by decide))
      (.app2 _ (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by
      decide)))) (.app2 _ (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (.of_eq (hc _
      (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp [DefinedF]) (by simp [evalF]))
      (by decide)))) (S.var (by decide)) (by decide)))

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads], fun E _ =>
    rule16_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads], fun E _ =>
    rule16_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

/-! Substitutions whose integrand is a monomial in two functions -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule31_corrected_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) (G : PowerAlg I P) (Z : PositiveFactor I P) :
    AntiderivSubstHoldsF I P rule31_corrected.x rule31_corrected.conditions rule31_corrected.body rule31_corrected.result
      rule31_corrected.integrals rule31_corrected.substs :=
  antiderivSubstHoldsF_pair (by decide) (.tan A) fun env hc => by
    have h0e : env "e" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 4) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hn2 := double_param (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 5) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have hz := factor_cond (hc _ (List.mem_of_getElem? (i := 12) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (Z.fixed K hz hδ s (by decide) (by decide)) (.inv K (.var (m := "e") (by
      decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.line K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_tan A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_of_pow K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨hcos, hcos, evalF I P env (.fn "f" (.args [.var "d", .var "e"])), (P.pow (evalF I P env
      (.fn "f" (.args [.var "d", .var "e"]))) (env "m")), I.tan u, hδ, (Z.pow_ne K G hz hδ),
      (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.spot_of v ((evalF I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ * I.tan u)
      (I.tan u) (by field_simp)
    have hT : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have fs : I.tan u = N.mon 0 0 0 1 := by simp [Bases.mon, hb, ht]
    have fx : Function.update env "x" ((evalF I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ *
      I.tan u) "x" = N.mon (-1) 0 0 1 := (Function.update_self ..).trans (by simp [Bases.mon, ha, hb,
      ht, mul_comm])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.mon 0 0 (-2) 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.mon 0 0 0 1 := (congrArg I.tan hφ).trans (by simp [Bases.mon,
      hc', ht])
    have vsin : evalF I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.mon 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_tan _ hcos]
          simp [Bases.mon, hc', ht, mul_comm])
    exact Mono.congr (.right (.mul (PositiveFactor.mono Z K G hz S hT (by decide) hb) (.pow (l :=
      "p") K (.add_swap (.right (.of_agree (S.var (by decide))) (.pow K (.add_square S K ⟨trivial,
      Int.cast_one⟩ q1) (S.int_var (m := "n") hn (by decide)))) (.right (.right (.absorb_right (m :=
      "n") K vsin hn (.of_agree (S.var (by decide)))) (.pow K (.scaled S fs) (S.int_var (m := "n") hn
      (by decide)))) (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.int_var (m :=
      "n") hn (by decide)) (jn) (by ring)))) (.right (.absorb_right (m := "n2") K vsin hn2 (.of_agree
      (S.var (by decide)))) (.pow K (.scaled S fs) (.mul (.lit 2) (S.int_var (m := "n") hn (by
      decide))))) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)) hp
      (S.off "p" (by decide)))) (.pow K (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1) (.add
      (.mul (S.int_var (m := "n") hn (by decide)) (S.int_var (m := "p") hp (by decide))) (.lit 1)))
      (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule31_corrected_v2fractional_real : CRule.HoldsFX rule31_corrected.heads rule31_corrected .real :=
  ⟨by simp [Supported, rule31_corrected.heads, rule31.heads], fun E _ =>
    rule31_corrected_substF (PowerCalc.realWith E) (FunCalc.realWith E)
      (Toolkit.PowerAlg.realWith E) (PositiveFactor.realWith E)⟩

theorem rule31_corrected_v2fractional_complex : CRule.HoldsFX rule31_corrected.heads rule31_corrected .complex :=
  ⟨by simp [Supported, rule31_corrected.heads, rule31.heads], fun E _ =>
    rule31_corrected_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)
      (Toolkit.PowerAlg.complexWith E) (PositiveFactor.complexWith E)⟩

theorem rule32_corrected_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) (G : PowerAlg I P) (Z : PositiveFactor I P) :
    AntiderivSubstHoldsF I P rule32_corrected.x rule32_corrected.conditions rule32_corrected.body rule32_corrected.result
      rule32_corrected.integrals rule32_corrected.substs :=
  antiderivSubstHoldsF_pair (by decide) (.cot A) fun env hc => by
    have h0e : env "e" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 4) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hn2 := double_param (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 5) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have hz := factor_cond (hc _ (List.mem_of_getElem? (i := 12) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (.mul (.int (-1)) (Z.fixed K hz hδ s (by decide) (by decide))) (.inv K
      (.var (m := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.line K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_pow K (o₂ := .cos) (fun _ _ => rfl) "n" (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_of_cot A (by decide) hF
    refine ⟨hsin, hsin, evalF I P env (.fn "f" (.args [.var "d", .var "e"])), (P.pow (evalF I P env
      (.fn "f" (.args [.var "d", .var "e"]))) (env "m")), (I.fn .cot) u, hδ, (Z.pow_ne K G hz hδ),
      (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_,
      ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.spot_of v ((evalF I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ * (I.fn .cot)
      u) ((I.fn .cot) u) (by field_simp)
    have hT : evalF I P (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.var "x")))) = (I.fn .cot) u := congrArg ((I.fn .cot)) hφ
    have fs : (I.fn .cot) u = N.mon 0 0 0 1 := by simp [Bases.mon, hb, ht]
    have fx : Function.update env "x" ((evalF I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ *
      (I.fn .cot) u) "x" = N.mon (-1) 0 0 1 := (Function.update_self ..).trans (by simp [Bases.mon,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : 1 + (I.fn .cot) u ^ 2 = N.mon 0 0 (-2) 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vcot : evalF I P (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.mon 0 0 0 1 := (congrArg (I.fn .cot) hφ).trans (by simp
      [Bases.mon, hc', ht])
    have vcos : evalF I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.mon 0 0 1 1 := (congrArg I.cos hφ).trans (by
          rw [A.cos_cot _ hsin]
          simp [Bases.mon, hc', ht, mul_comm])
    exact Mono.congr (.right (.mul (PositiveFactor.mono Z K G hz S hT (by decide) hb) (.pow (l :=
      "p") K (.add_swap (.right (.of_agree (S.var (by decide))) (.pow K (.add_square S K ⟨trivial,
      Int.cast_one⟩ q1) (S.int_var (m := "n") hn (by decide)))) (.right (.right (.absorb_right (m :=
      "n") K vcos hn (.of_agree (S.var (by decide)))) (.pow K (.scaled S fs) (S.int_var (m := "n") hn
      (by decide)))) (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.int_var (m :=
      "n") hn (by decide)) (jn) (by ring)))) (.right (.absorb_right (m := "n2") K vcos hn2 (.of_agree
      (S.var (by decide)))) (.pow K (.scaled S fs) (.mul (.lit 2) (S.int_var (m := "n") hn (by
      decide))))) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)) hp
      (S.off "p" (by decide)))) (.pow K (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1) (.add
      (.mul (S.int_var (m := "n") hn (by decide)) (S.int_var (m := "p") hp (by decide))) (.lit 1)))
      (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule32_corrected_v2fractional_real : CRule.HoldsFX rule32_corrected.heads rule32_corrected .real :=
  ⟨by simp [Supported, rule32_corrected.heads, rule32.heads], fun E _ =>
    rule32_corrected_substF (PowerCalc.realWith E) (FunCalc.realWith E)
      (Toolkit.PowerAlg.realWith E) (PositiveFactor.realWith E)⟩

theorem rule32_corrected_v2fractional_complex : CRule.HoldsFX rule32_corrected.heads rule32_corrected .complex :=
  ⟨by simp [Supported, rule32_corrected.heads, rule32.heads], fun E _ =>
    rule32_corrected_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)
      (Toolkit.PowerAlg.complexWith E) (PositiveFactor.complexWith E)⟩

theorem rule41_nondegenerate_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) (G : PowerAlg I P) (Z : PositiveFactor I P) :
    AntiderivSubstHoldsF I P rule41_nondegenerate.x rule41_nondegenerate.conditions rule41_nondegenerate.body rule41_nondegenerate.result
      rule41_nondegenerate.integrals rule41_nondegenerate.substs :=
  antiderivSubstHoldsF_pair (by decide) (.cot A) fun env hc => by
    have h0e : env "e" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hn2 := double_param (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have hz := factor_cond (hc _ (List.mem_of_getElem? (i := 11) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (.mul (.int (-1)) (Z.fixed K hz hδ s (by decide) (by decide))) (.inv K
      (.var (m := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.line K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := left_ne_zero_of_mul (A.cot_eq _ ▸ fr.ne_of_pow K (o₂ := .cot) (G :=
      I.fn .cot) (fun _ _ => rfl) "m" (by decide) hF)
    have hsin : I.sin u ≠ 0 := fr.ne_of_pow K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨hsin, hsin, evalF I P env (.fn "f" (.args [.var "d", .var "e"])), (P.pow (evalF I P env
      (.fn "f" (.args [.var "d", .var "e"]))) (env "m")), (I.fn .cot) u, hδ, (Z.pow_ne K G hz hδ),
      (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_,
      ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.spot_of v ((evalF I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ * (I.fn .cot)
      u) ((I.fn .cot) u) (by field_simp)
    have hT : evalF I P (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.var "x")))) = (I.fn .cot) u := congrArg ((I.fn .cot)) hφ
    have fx : Function.update env "x" ((evalF I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ *
      (I.fn .cot) u) "x" = N.mon (-1) 0 0 1 := (Function.update_self ..).trans (by simp [Bases.mon,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : 1 + (I.fn .cot) u ^ 2 = N.mon 0 0 (-2) 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vcot : evalF I P (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.mon 0 0 0 1 := (congrArg (I.fn .cot) hφ).trans (by simp
      [Bases.mon, hc', ht])
    have vsin : evalF I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.mon 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [Bases.mon,
      hc', mul_comm])
    exact Mono.congr (.right (.mul (PositiveFactor.mono Z K G hz S hT (by decide) hb) (.pow (l :=
      "p") K (.add_swap (.right (.of_agree (S.var (by decide))) (.pow K (.add_square S K ⟨trivial,
      Int.cast_one⟩ q1) (S.int_var (m := "n") hn (by decide)))) (.right (.absorb_right (m := "n") K
      vsin hn (.of_agree (S.var (by decide)))) (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1)
      (.half K (S.int_var (m := "n") hn (by decide)) (jn) (by ring)))) (.absorb_right (m := "n2") K
      vsin hn2 (.of_agree (S.var (by decide)))) (by ring) (by ring) (by ring) (by ring) (by ring) (by
      ring) (by ring) (by ring)) hp (S.off "p" (by decide)))) (.pow K (.pow K (.add_square S K
      ⟨trivial, Int.cast_one⟩ q1) (.add (.mul (S.int_var (m := "n") hn (by decide)) (S.int_var (m :=
      "p") hp (by decide))) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule41_nondegenerate_v2fractional_real : CRule.HoldsFX rule41_nondegenerate.heads rule41_nondegenerate .real :=
  ⟨by simp [Supported, rule41_nondegenerate.heads, rule41.heads], fun E _ =>
    rule41_nondegenerate_substF (PowerCalc.realWith E) (FunCalc.realWith E)
      (Toolkit.PowerAlg.realWith E) (PositiveFactor.realWith E)⟩

theorem rule41_nondegenerate_v2fractional_complex : CRule.HoldsFX rule41_nondegenerate.heads rule41_nondegenerate .complex :=
  ⟨by simp [Supported, rule41_nondegenerate.heads, rule41.heads], fun E _ =>
    rule41_nondegenerate_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)
      (Toolkit.PowerAlg.complexWith E) (PositiveFactor.complexWith E)⟩

theorem rule42_nondegenerate_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) (G : PowerAlg I P) (Z : PositiveFactor I P) :
    AntiderivSubstHoldsF I P rule42_nondegenerate.x rule42_nondegenerate.conditions rule42_nondegenerate.body rule42_nondegenerate.result
      rule42_nondegenerate.integrals rule42_nondegenerate.substs :=
  antiderivSubstHoldsF_pair (by decide) (.tan A) fun env hc => by
    have h0e : env "e" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hn2 := double_param (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have hz := factor_cond (hc _ (List.mem_of_getElem? (i := 11) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (Z.fixed K hz hδ s (by decide) (by decide)) (.inv K (.var (m := "e") (by
      decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.line K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_pow K (o₂ := .cos) (fun _ _ => rfl) "n" (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_of_pow K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "m" (by decide) hF)
    refine ⟨hcos, hcos, evalF I P env (.fn "f" (.args [.var "d", .var "e"])), (P.pow (evalF I P env
      (.fn "f" (.args [.var "d", .var "e"]))) (env "m")), I.tan u, hδ, (Z.pow_ne K G hz hδ),
      (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.spot_of v ((evalF I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ * I.tan u)
      (I.tan u) (by field_simp)
    have hT : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have fx : Function.update env "x" ((evalF I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ *
      I.tan u) "x" = N.mon (-1) 0 0 1 := (Function.update_self ..).trans (by simp [Bases.mon, ha, hb,
      ht, mul_comm])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.mon 0 0 (-2) 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.mon 0 0 0 1 := (congrArg I.tan hφ).trans (by simp [Bases.mon,
      hc', ht])
    have vcos : evalF I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.mon 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [Bases.mon,
      hc', mul_comm])
    exact Mono.congr (.right (.mul (PositiveFactor.mono Z K G hz S hT (by decide) hb) (.pow (l :=
      "p") K (.add_swap (.right (.of_agree (S.var (by decide))) (.pow K (.add_square S K ⟨trivial,
      Int.cast_one⟩ q1) (S.int_var (m := "n") hn (by decide)))) (.right (.absorb_right (m := "n") K
      vcos hn (.of_agree (S.var (by decide)))) (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1)
      (.half K (S.int_var (m := "n") hn (by decide)) (jn) (by ring)))) (.absorb_right (m := "n2") K
      vcos hn2 (.of_agree (S.var (by decide)))) (by ring) (by ring) (by ring) (by ring) (by ring) (by
      ring) (by ring) (by ring)) hp (S.off "p" (by decide)))) (.pow K (.pow K (.add_square S K
      ⟨trivial, Int.cast_one⟩ q1) (.add (.mul (S.int_var (m := "n") hn (by decide)) (S.int_var (m :=
      "p") hp (by decide))) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule42_nondegenerate_v2fractional_real : CRule.HoldsFX rule42_nondegenerate.heads rule42_nondegenerate .real :=
  ⟨by simp [Supported, rule42_nondegenerate.heads, rule42.heads], fun E _ =>
    rule42_nondegenerate_substF (PowerCalc.realWith E) (FunCalc.realWith E)
      (Toolkit.PowerAlg.realWith E) (PositiveFactor.realWith E)⟩

theorem rule42_nondegenerate_v2fractional_complex : CRule.HoldsFX rule42_nondegenerate.heads rule42_nondegenerate .complex :=
  ⟨by simp [Supported, rule42_nondegenerate.heads, rule42.heads], fun E _ =>
    rule42_nondegenerate_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)
      (Toolkit.PowerAlg.complexWith E) (PositiveFactor.complexWith E)⟩

end

end OSR.Rubi.S4_1_9
