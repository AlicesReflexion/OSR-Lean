module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_3_7.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.MonomialCarry
public import OSR.Toolkit.FreeFactor

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_holdsF (K : PowerCalc I P) (A : FunCalc I) (T : TrigStrict I) :
    AntiderivSubstHoldsF I P "x" rule5.conditions rule5.body
      rule5.result rule5.integrals rule5.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF =>
    ⟨env "c" * I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹,
      env "c" * (env "f" * (1 + I.tan (env "e" + env "f" * t) ^ 2)) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  obtain ⟨hd, hc, h, hf⟩ : (I.ext.fnDefined "ff" [env "e", env "f"] ∧ I.ext.fn "ff" [env "e", env "f"] ≠ 0 ∧ env "c" ≠ 0 ∧
      env "f" ≠ 0) := by
    have h1 := hcs (.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)) (by simp [rule5])
    have h2 := hcs (.ne (.var "c") (.int 0)) (by simp [rule5])
    have h3 := hcs (.ne (.var "f") (.int 0)) (by simp [rule5])
    simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at h1 h2 h3
    exact ⟨h1.1, h1.2, h2, h3⟩
  clear hcs
  simp [rule5, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF,
    substAtF, K.pow_neg_one, K.pow_ofNat] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f,
    env "p" = p, env "c" = c, env "n" = n at *
  generalize I.ext.fn "ff" [e, f] = d at *
  obtain ⟨⟨ht, hn⟩, hp⟩ := hF
  have h1 : ∀ v, d * (c * I.tan (e + f * v) * d⁻¹) = c * I.tan (e + f * v) :=
    fun v => by field_simp
  have h2 : ∀ v, c ^ 2 + d ^ 2 * (c * I.tan (e + f * v) * d⁻¹) ^ 2 =
      c ^ 2 * (1 + I.tan (e + f * v) ^ 2) := fun v => by field_simp
  have h3 := A.one_add_tan_sq_ne ht.self_of_nhds
  simp only [h1, h2]
  refine ⟨⟨ht, hd, .inl hc⟩, ((T.tan A ht.self_of_nhds).const_mul c).mul_const _,
    ⟨⟨h, hf, h3⟩, hc⟩, ⟨⟨⟨hd, hn⟩, hp⟩, hd, ?_⟩, ?_, hd, .inl hf⟩
  · filter_upwards [ht] with v h4
    exact .inl (mul_ne_zero (pow_ne_zero 2 h) (A.one_add_tan_sq_ne h4))
  · field_simp

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (TrigStrict.realWith E)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (TrigStrict.complexWith E)⟩

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule7_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule7.x rule7.conditions rule7.body rule7.result
      rule7.integrals rule7.substs :=
  antiderivSubstHoldsF_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0c : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0m : env "m" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.mul (.var (m := "c") (by decide) (by decide)) (.pow_int (z := 2 * jm +
      1) K s hδ (.add (.var (m := "m") (by decide) (by decide)) (.int 1)) (by
          rw [hm]
          push_cast
          ring)))
      (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.line_mul K (.var (m := "c") (by decide) (by decide)) h0c _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_tan A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_of_pow K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, hcos, evalF I P env (.fn "ff" (.args [.var "e", .var "f"])), env "c", I.tan u,
      hδ, h0c, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨2 *
      jm, 2, ?_, ?_⟩⟩
    · rw [show N.a ^ (2 * jm : ℤ) = (evalF I P env (.fn "ff" (.args [.var "e", .var "f"])) ^ (2 *
      jm + 1 : ℤ)) * evalF I P env (.fn "ff" (.args [.var "e", .var "f"])) ^ (-1 : ℤ) from (by
          rw [ha, ← zpow_add₀ hδ]
          congr 1
          ring)
      , hb]; field_simp
    have S := fr.spot_of v (env "c" * (evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.tan u) (env "c" * I.tan u) (by field_simp)
    have hT : evalF I P (Function.update env "x" v) (.app2 .mul (.var "c") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "c" * I.tan u := congrArg (fun w => env
      "c" * I.tan w) hφ
    have fx : Function.update env "x" (env "c" * (evalF I P env (.fn "ff" (.args [.var "e", .var
      "f"])))⁻¹ * I.tan u) "x" = N.mon (-1) 1 0 1 := (Function.update_self ..).trans (by simp
      [Bases.mon, ha, hb, ht, mul_comm])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "c" ^ 2 + (env "c" * I.tan u) ^ 2 = N.mon 0 2 (-2) 0 := N.mon_of (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalF I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_tan _ hcos]
          simp [Bases.mon, hc', ht, mul_comm])
    exact Mono.congr (.right (.left (.absorb (m := "m") K vsin hm (.of_agree (.pow (.app2 _ (S.var
      (by decide)) (.app2 _ (S.var (by decide)) (.pow (S.self hT) (S.var (by decide)) (by decide))))
      (S.var (by decide)) (by decide)))) (.pow K (.var fx) (S.int_var (m := "m") hm (by decide))))
      (.pow K (.pow K (.add_square S K (S.square (m := "c") K (by decide)) q1) (.add (.half K
      (S.int_var (m := "m") hm (by decide)) (jm) (by ring)) (.lit 1))) (.lit (-1)))) (by ring) (by
      ring) (by ring) (by ring)

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ =>
    rule7_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ =>
    rule7_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule8_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule8.x rule8.conditions rule8.body rule8.result
      rule8.integrals rule8.substs :=
  antiderivSubstHoldsF_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0m : env "m" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "f") (by decide) (by decide))
      (.pow_int (z := 2 * jm + 1) K s hδ (.var (m := "m") (by decide) (by decide)) hm)) (mul_ne_zero
      h0f (zpow_ne_zero _ hδ))))
    refine ⟨_, _, _, _, fr.line K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_tan A (by decide) hF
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
    have fx : Function.update env "x" ((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      (I.fn .sec) u) "x" = N.mon (-1) 0 0 1 := (Function.update_self ..).trans (by simp [Bases.mon,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (I.fn .sec) u ^ 2 = N.mon 0 0 2 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have hq2 := ((TrigPair.sec (P := P) A).square u hcos).trans (zpow_ofNat _ 2)
    have vsin : evalF I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 1 (-1) := (congrArg I.sin hφ).trans (by
          rw [A.sin_tan _ hcos]
          simp [Bases.mon, hc', ht, A.sec_eq, mul_comm])
    exact Mono.congr (.right (.left (.absorb (m := "m") K vsin hm (.of_agree (.pow (.of_value
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨⟨trivial, (square_defined (s _ (.update _)).1)⟩,
      (square_defined trivial)⟩⟩ (.trans (show ((env "a" + (((-1 : ℤ) : 𝕜) * env "b")) + ((env "b" *
      P.pow (evalF I P (Function.update env "x" ((evalF I P env (.fn "ff" (.args [.var "e", .var
      "f"])))⁻¹ * (I.fn .sec) u)) (.fn "ff" (.args [.var "e", .var "f"]))) ((2 : ℤ) : 𝕜)) * P.pow
      (((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * (I.fn .sec) u)) ((2 : ℤ) : 𝕜))) =
      (env "a" + (env "b" * P.pow (I.tan u) ((2 : ℤ) : 𝕜))) from (by
          rw [S.scale.2]
          push_cast
          rw [K.pow_two, K.pow_two, K.pow_two, mul_pow, inv_pow, mul_assoc, mul_inv_cancel_left₀
            (pow_ne_zero 2 hδ)]
          linear_combination env "b" * hq2))
      (congrArg (fun w => (env "a" + (env "b" * P.pow (I.tan w) ((2 : ℤ) : 𝕜)))) hφ).symm)) (S.var
      (by decide)) (by decide)))) (.pow K (.add_square S K ⟨trivial, by simp only [evalF,
      Int.cast_neg, Int.cast_one]⟩ q1) (.half K (.add (S.int_var (m := "m") hm (by decide)) (.mul
      (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.pow K (.var fx) (.add (S.int_var (m := "m")
      hm (by decide)) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ =>
    rule8_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads], fun E _ =>
    rule8_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule9_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule9.x rule9.conditions rule9.body rule9.result
      rule9.integrals rule9.substs :=
  antiderivSubstHoldsF_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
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
    have hcos : I.cos u ≠ 0 := fr.ne_of_tan A (by decide) hF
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
    have vsin : evalF I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 1 (-1) := (congrArg I.sin hφ).trans (by
          rw [A.sin_tan _ hcos]
          simp [Bases.mon, hc', ht, A.sec_eq, mul_comm])
    exact Mono.congr (.right (.left (.absorb (m := "m") K vsin hm (.of_agree (.pow (Mono.agree
      (.add (.of_agree (S.var (by decide))) (.right (.absorb_right (m := "n") K vtan hn (.of_agree
      (S.var (by decide)))) (.pow K (.add_square S K ⟨trivial, by simp only [evalF, Int.cast_neg,
      Int.cast_one]⟩ q1) (.half K (S.int_var (m := "n") hn (by decide)) (jn) (by ring)))) (by ring)
      (by ring) (by ring) (by ring)) (by ring) (by ring) (by ring) (by ring)) (S.var (by decide)) (by
      decide)))) (.pow K (.add_square S K ⟨trivial, by simp only [evalF, Int.cast_neg, Int.cast_one]⟩
      q1) (.half K (.add (S.int_var (m := "m") hm (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by
      ring)))) (.pow K (.pow K (.var fx) (.add (S.int_var (m := "m") hm (by decide)) (.lit 1))) (.lit
      (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule14_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule14.x rule14.conditions rule14.body rule14.result
      rule14.integrals rule14.substs :=
  antiderivSubstHoldsF_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have h0c : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 10) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 4) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.mul (.var (m := "c") (by decide) (by decide)) s) (.inv K (.var (m :=
      "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.line_mul K (.var (m := "c") (by decide) (by decide)) h0c _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_tan A (by decide) hF
    refine ⟨hcos, hcos, evalF I P env (.fn "ff" (.args [.var "e", .var "f"])), env "c", 1, hδ, h0c,
      one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.spot_of v (env "c" * (evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.tan u) (env "c" * I.tan u) (by field_simp)
    have hT : evalF I P (Function.update env "x" v) (.app2 .mul (.var "c") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "c" * I.tan u := congrArg (fun w => env
      "c" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "c" ^ 2 + (env "c" * I.tan u) ^ 2 = N.mon 0 2 (-2) 0 := N.mon_of (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    exact Mono.congr (.right (.of_agree (.app2 _ (.pow (.of_value ⟨⟨⟨trivial, (s _ (.update _)).1⟩,
      trivial⟩, ((Fixed.inv K (.var (m := "c") (by decide) (by decide)) h0c) _ (.update (x := "x") (N
      := "I1") _)).1⟩ (.trans (show (((env "d" * evalF I P (Function.update env "x" (env "c" * (evalF
      I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.tan u)) (.fn "ff" (.args [.var "e", .var
      "f"]))) * (env "c" * (evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.tan u)) *
      P.pow (env "c") ((-1 : ℤ) : 𝕜)) = (env "d" * I.tan u) from (by
          rw [S.scale.2]
          push_cast
          rw [K.pow_neg_one]
          field_simp))
      (congrArg (fun w => (env "d" * I.tan w)) hφ).symm)) (S.var (by decide)) (by decide)) (.pow
      (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.pow (S.self hT) (S.var (by decide))
      (by decide)))) (S.var (by decide)) (by decide)))) (.pow K (.add_square S K (S.square (m := "c")
      K (by decide)) q1) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ =>
    rule14_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads], fun E _ =>
    rule14_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule19_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule19.x rule19.conditions rule19.body rule19.result
      rule19.integrals rule19.substs :=
  antiderivSubstHoldsF_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 10) rfl))
    have h0c : env "c" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 14) rfl))
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0m : env "m" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 11) rfl))
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 9) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 9) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.mul (.pow_int (z := 2 * jm - 1) K (.var (m := "c") (by
      decide) (by decide)) h0c (.add (.var (m := "m") (by decide) (by decide)) (.mul (.int (-1))
      (.int 1))) (by
          rw [hm]
          push_cast
          ring))
      (.var (m := "f") (by decide) (by decide))) (mul_ne_zero (zpow_ne_zero _ h0c) h0f)))
    refine ⟨_, _, _, _, fr.line_mul K (.var (m := "c") (by decide) (by decide)) h0c _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_sec A (by decide) hF
    refine ⟨hcos, hcos, evalF I P env (.fn "ff" (.args [.var "e", .var "f"])), env "c", 1, hδ, h0c,
      one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, -2 * jm + 2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jm + 2 : ℤ) = (env "c" ^ (2 * jm - 1 : ℤ))⁻¹ * env "c" ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0c]
          congr 1
          ring)
      ]; field_simp
    have S := fr.spot_of v (env "c" * (evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.tan u) (env "c" * I.tan u) (by field_simp)
    have hT : evalF I P (Function.update env "x" v) (.app2 .mul (.var "c") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "c" * I.tan u := congrArg (fun w => env
      "c" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "c" ^ 2 + (env "c" * I.tan u) ^ 2 = N.mon 0 2 (-2) 0 := N.mon_of (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalF I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [Bases.mon, hc', mul_comm])
    exact Mono.congr (.left (.absorb (m := "m") K vsec hm (.of_agree (.pow (.app2 _ (S.var (by
      decide)) (.app2 _ (S.var (by decide)) (.pow (S.self hT) (S.var (by decide)) (by decide))))
      (S.var (by decide)) (by decide)))) (.pow K (.add_square S K (S.square (m := "c") K (by decide))
      q1) (.add (.half K (S.int_var (m := "m") hm (by decide)) (jm) (by ring)) (.mul (.lit (-1))
      (.lit 1))))) (by ring) (by ring) (by ring) (by ring)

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
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_of_pow K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "n" (by decide) hF)
    refine ⟨trivial, hcos, evalF I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, I.sin u, hδ,
      one_ne_zero, hsin, rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.spot_of v ((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.sin u)
      (I.sin u) (by field_simp)
    have fs : I.sin u = N.mon 0 0 0 1 := by simp [Bases.mon, hb, ht]
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.sin u ^ 2 = N.mon 0 0 2 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 (-1) 1 := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [Bases.mon, hc', ht, mul_comm])
    have vsec : evalF I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [Bases.mon, hc', mul_comm])
    exact Mono.congr (.right (.absorb (m := "m") K vsec hm (.pow (l := "p") K (.add_rev (.right
      (.of_agree (S.var (by decide))) (.pow K (.sub_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K
      (S.int_var (m := "n") hn (by decide)) (jn) (by ring)))) (.right (.absorb_right (m := "n") K
      vtan hn (.of_agree (S.var (by decide)))) (.pow K (.scaled S fs) (S.int_var (m := "n") hn (by
      decide)))) (by ring) (by ring) (by ring) (by ring)) hp (S.off "p" (by decide)))) (.pow K (.pow
      K (.sub_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (.add (S.int_var (m := "m") hm
      (by decide)) (.mul (S.int_var (m := "n") hn (by decide)) (S.int_var (m := "p") hp (by
      decide)))) (.lit 1)) (jn * jp + jm + 1) (by ring))) (.lit (-1)))) (by ring) (by ring) (by ring)
      (by ring)

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ =>
    rule20_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads], fun E _ =>
    rule20_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

theorem rule21_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule21.x rule21.conditions rule21.body rule21.result
      rule21.integrals rule21.substs :=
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
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_of_pow K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "n" (by decide) hF)
    refine ⟨trivial, hcos, evalF I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, I.sin u, hδ,
      one_ne_zero, hsin, rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.spot_of v ((evalF I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.sin u)
      (I.sin u) (by field_simp)
    have fs : I.sin u = N.mon 0 0 0 1 := by simp [Bases.mon, hb, ht]
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.sin u ^ 2 = N.mon 0 0 2 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 (-1) 1 := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [Bases.mon, hc', ht, mul_comm])
    have vsec : evalF I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [Bases.mon, hc', mul_comm])
    exact Mono.congr (.left (.absorb (m := "m") K vsec hm (.of_agree (.pow (Mono.agree (.right
      (.add_rev (.right (.of_agree (S.var (by decide))) (.pow K (.sub_square S K ⟨trivial,
      Int.cast_one⟩ q1) (.half K (S.int_var (m := "n") hn (by decide)) (jn) (by ring)))) (.right
      (.absorb_right (m := "n") K vtan hn (.of_agree (S.var (by decide)))) (.pow K (.scaled S fs)
      (S.int_var (m := "n") hn (by decide)))) (by ring) (by ring) (by ring) (by ring)) (.pow K (.pow
      K (.sub_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.int_var (m := "n") hn (by decide))
      (jn) (by ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)) (S.var (by decide)) (by
      decide)))) (.mul .one (.pow K (.pow K (.sub_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K
      (.add (S.int_var (m := "m") hm (by decide)) (.lit 1)) (jm + 1) (by ring))) (.lit (-1))))) (by
      ring) (by ring) (by ring) (by ring)

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ =>
    rule21_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads], fun E _ =>
    rule21_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

/-! Substitutions with a free factor `ff[e, f]` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun E _ =>
    antiderivSubstHoldsF_abstract (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 1) rfl)
      (by simp [rule23, AbstractableCond, Abstractable, Expr.args]) (by simp [rule23, Abstractable])
      (by simp [rule23, Abstractable]) (by simp [rule23, Abstractable]) (by simp [rule23, Abstractable])
      (trig_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := value_ne_zero (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
      have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
      have hd₀ : env "d" ≠ 0 := value_ne_zero (e := .var "d") (H₀ _ (List.mem_of_getElem? (i := 2)
        rfl))
      refine ⟨fun σ => env "z" * (env "d" * σ) ^ env "m" * (env "f")⁻¹, fun v => Real.sin (env "e" +
        env "f" * v) * (Real.cos (env "e" + env "f" * v))⁻¹ * (env "z")⁻¹, fun v hF => ?_⟩
      dsimp only [rule23, abstractFn, TrigPoint] at hF ⊢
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
      obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
      have hd : 0 < env "d" * (Real.cos (env "e" + env "f" * v))⁻¹ ∨ env "d" * (Real.cos (env "e" +
        env "f" * v))⁻¹ ≠ 0 ∧ ∃ k : ℤ, env "m" = k := by
        casesm* _ ∧ _
        assumption
      have hd₁ := RealRule.mul_inv_rpow hd₀ hc s₁ s₂ s₃ hd
      have k₂ := Real.rpow_pos_of_pos hW (env "m" * 2⁻¹)
      rw [s₀, z₁, z₃, z₂]
      refine ⟨hc, ⟨hc, hz₀⟩, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _, hD, hD₀,
                ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "d" (by decide) (by decide), hE "e" (by decide)
        (by decide), hE "f" (by decide) (by decide), hE "m" (by decide) (by decide), inv_pow, hd₁]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        generalize (env "d" * σ) ^ env "m" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ (env "m" * 2⁻¹) = K at *
        field_simp
      · rw [hd₁, Real.rpow_add hW, Real.rpow_neg_one]
        generalize (env "d" * σ) ^ env "m" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ (env "m" * 2⁻¹) = K at *
        generalize (env "a" + env "b" * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env
          "f" * v))⁻¹) ^ 2) ^ env "p" = T at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ = W at *
        field_simp)⟩

end

end OSR.Rubi.S4_3_7
