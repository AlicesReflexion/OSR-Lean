module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_3_9.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PositiveFactor

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_9

/-! Substitutions whose integrand is a monomial in two functions -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule9_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule9.x rule9.conditions rule9.body rule9.result
      rule9.integrals rule9.substs :=
  antiderivSubstHoldsF_pair (by decide) (.cos A) fun env hc => by
    have h0e : env "e" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jn, hn⟩ := even_param K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 3) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hn2 := double_param (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn
    have hδ := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have s := Fixed.fn_two (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 4) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := Frame.affine (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (.mul (.int (-1)) s) (.inv K (.var (m := "e") (by decide) (by decide))
      h0e))
    refine ⟨_, _, _, _, fr.line K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_tan A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_of_pow K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨trivial, hsin, evalF I P env (.fn "g" (.args [.var "d", .var "e"])), 1, I.cos u, hδ,
      one_ne_zero, hcos, rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.spot_of v ((evalF I P env (.fn "g" (.args [.var "d", .var "e"])))⁻¹ * I.cos u)
      (I.cos u) (by field_simp)
    have fs : I.cos u = N.mon 0 0 0 1 := by simp [Bases.mon, hb, ht]
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.cos u ^ 2 = N.mon 0 0 2 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalF I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.mon 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [Bases.mon,
      hc', mul_comm])
    have vtan : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.mon 0 0 1 (-1) := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [Bases.mon, hc', ht])
    exact Mono.congr (.right (.left (.absorb (m := "m") K vsin hm (.pow (l := "p") K (.add (.add
      (.right (.of_agree (S.var (by decide))) (.pow K (.scaled S fs) (.mul (.lit 2) (S.int_var (m :=
      "n") hn (by decide))))) (.right (.right (.absorb_right (m := "n") K vtan hn (.of_agree (S.var
      (by decide)))) (.pow K (.scaled S fs) (S.int_var (m := "n") hn (by decide)))) (.pow K
      (.sub_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.int_var (m := "n") hn (by decide))
      (jn) (by ring)))) (by ring) (by ring) (by ring) (by ring)) (.right (.absorb_right (m := "n2") K
      vtan hn2 (.of_agree (S.var (by decide)))) (.pow K (.sub_square S K ⟨trivial, Int.cast_one⟩ q1)
      (S.int_var (m := "n") hn (by decide)))) (by ring) (by ring) (by ring) (by ring)) hp (S.off "p"
      (by decide)))) (.pow K (.sub_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (S.int_var
      (m := "m") hm (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.pow K
      (.scaled S fs) (.mul (.mul (.lit 2) (S.int_var (m := "n") hn (by decide))) (S.int_var (m :=
      "p") hp (by decide)))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_substF (PowerCalc.realWith E) (FunCalc.realWith E)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_substF (PowerCalc.complexWith E) (FunCalc.complexWith E)⟩

end

end OSR.Rubi.S4_3_9
