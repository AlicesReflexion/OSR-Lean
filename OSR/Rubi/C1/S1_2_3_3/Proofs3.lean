module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.FractionalPower.TrinomialToolkit
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.Lp48AlgebraKernels
public import OSR.Handoff.Lp49AlgebraKernels
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_3.Lemmas
public import OSR.Rubi.C1.S1_2_3_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec118
public import OSR.Toolkit.IntegrationRec29
public import OSR.Toolkit.IntegrationRec52
public import OSR.Toolkit.IntegrationRec99
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_3

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1233c64_weighted [CharZero K] (I : Interp K) :
    WeightedStep I rule64.conditions rule64.body rule64.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rule64.conditions[1] (by exact List.getElem_mem ..)
  project [rule64,weightedEnv,Defined,eval,im,i2,Cond.Holds] at half
  have rel := gs rule64.conditions[2] (by exact List.getElem_mem ..)
  project [rule64,weightedEnv,Defined,eval,im,i2,Cond.Holds] at rel
  have doubled := gs rule64.conditions[0] (by exact List.getElem_mem ..)
  project [rule64,weightedEnv,Defined,eval,im,i2,Cond.Holds] at doubled
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule64,weightedEnv,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rule64,weightedEnv,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rule64,weightedEnv,Defined,eval,im,i2,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [rule64,weightedEnv,Defined,eval,im,i2,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [rule64,weightedEnv,Defined,eval,im,i2,hp,hq,hn,hnon2,dbln,dn2] at source ⊢
  have factor : (env "d1"+env "e1"*z^jnon2)*(env "d2"+env "e2"*z^jnon2)=env "d1"*env "d2"+env "e1"*env "e2"*z^jn := by
    rw [de,twice]
    exact conjugates _ _ _ _ _ rel
  have power := mul_zpow (env "d1"+env "e1"*z^jnon2) (env "d2"+env "e2"*z^jnon2) jq
  rw [factor] at power
  have nonzero : jq<0 → env "d1"*env "d2"+env "e1"*env "e2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind

theorem rule64_real : rule64.Holds .real := single (r1233c64_weighted _)

theorem rule64_complex : rule64.Holds .complex := single (r1233c64_weighted _)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_3_3_r11 with non-degeneracy conditions (numerically checked) -/
def listRule11_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_3_r11_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "q", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 5300
  description := "RUBI 1.2.3.3 #11"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:11" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#11"

/-- integration.rubi_1_2_3_3_r51 with non-degeneracy conditions (numerically checked) -/
def rule61_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_3_r51_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n")))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n")))) (.var "r"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "f", "g", "n", "q", "r", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 5360
  description := "RUBI 1.2.3.3 #51"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:51" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#51"

/-- rubi_1_2_3_3_r12 with NeQ[d, 0]; NeQ[e, 0] (numerically checked) -/
def listRule12_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_3_r12_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "n", "q", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9050
  description := "rubi_1_2_3_3_r12 with NeQ[d, 0]; NeQ[e, 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi1233r47_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule57.conditions rule57.body rule57.result rule57.integrals := by
  intro env hc t hF
  have hmn : env "mn" = -1 * env "n" := by
    have h := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))) (by simp [rule57]); simpa [Cond.Holds, Defined, eval] using h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule57, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule57, Defined, eval, hk_n, hk_p] at h
  rcases hk_q : I.toInt? (env "q") with _ | l
  · exfalso; have h := hF.self_of_nhds; simp [rule57, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have emn : I.toInt? (env "mn") = some (-j) := (I.toInt?_eq _ _).2 (by rw [hmn, h_n]; push_cast; ring)
  have e2n : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have esn0 : I.toInt? (-1 * env "n" * env "p") = some (-(1 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn1 : I.toInt? (-(env "n" * env "p")) = some (-(1 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have e0 : I.toInt? (0 : 𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule57.body →
      (j ≠ 0 → w ≠ 0) ∧ (l < 0 → env "d" + env "e" * w ^ j ≠ 0) ∧ (k < 0 → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * w ^ j ≠ 0) := by
    intro w h
    simp [rule57, Defined, eval, hk_n, hk_p, hk_q, emn, e2n, esn0, esn1, e0, Toolkit.integrationRec118_toInt?_two] at h
    refine ⟨fun hj => ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hj with hj' | hj' <;> simp_all
    all_goals simp_all
  have hPQ : ∀ w : 𝕜, (j ≠ 0 → w ≠ 0) → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * w ^ j = (w ^ j)⁻¹ * (env "b" + env "a" * w ^ j + env "c" * w ^ (2 * j)) := by
    intro w hw
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp; ring
    · have hw0 := hw hj
      have hy : w ^ j ≠ 0 := zpow_ne_zero _ hw0
      rw [show w ^ (2 * j) = (w ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
      generalize w ^ j = y at hy ⊢
      field_simp
      ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule57, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    have hQ : k < 0 → env "b" + env "a" * w ^ j + env "c" * w ^ (2 * j) ≠ 0 := by
      intro hk h0; apply h3 hk; rw [hPQ w h1, h0, mul_zero]
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp [Defined, eval, hk_n, hk_p, hk_q, emn, e2n, esn0, esn1, e0, Toolkit.integrationRec118_toInt?_two, h_n, h_p, Interp.toInt?_cast] at hQ h2 ⊢
      first | done | simp (config := {contextual := true}) [hQ, h2] | (trace_state; sorry)
    · have hw0 := h1 hj
      simp (config := {contextual := true}) [Defined, eval, hk_n, hk_p, hk_q, emn, e2n, esn0, esn1, e0, Toolkit.integrationRec118_toInt?_two, hw0, hQ, h2]
      first | done | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule57, Defined, eval, recEnv]
  · simp only [rule57, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, -, -⟩ := hBody t hF.self_of_nhds
    have hfun : (fun w => eval I (recEnv env (rule57.integrals.map (·.1)) Φ "x" w) rule57.result) = Φ "I1" := by
      funext w; simp [rule57, eval, recEnv]
    have heq : eval I (Function.update env "x" t) rule57.body =
        eval I (Function.update env "x" t) (rule57.integrals.head!).2 := by
      simp [rule57, eval, hk_n, hk_p, hk_q, emn, e2n, esn0, esn1, e0, Toolkit.integrationRec118_toInt?_two]
      rw [hPQ t h1, mul_zpow, inv_zpow, ← zpow_mul]
      rcases eq_or_ne j 0 with hj | hj
      · subst hj; simp [h_n, h_p, e0]
      · have ht0 := h1 hj
        first | ring1 | (rw [zpow_add₀ ht0, zpow_neg]; ring1) | (rw [zpow_sub₀ ht0]; ring1) | (simp [zpow_sub₀ ht0]; ring1) | (trace_state; sorry)
    rw [hfun, heq]
    simpa [rule57] using hΦ

theorem rule57_real : rule57.Holds .real := rubi1233r47_holds Interp.real

theorem rule57_complex : rule57.Holds .complex := rubi1233r47_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule61_nondegenerate_real : rule61_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule61_nondegenerate.conditions rule61_nondegenerate.body
    rule61_nondegenerate.result rule61_nondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule61_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rule61_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rule61_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, S1_2_3.iv2R, sub_eq_add_neg] using h
  have hn2e : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule61_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule61_nondegenerate, Defined, eval, Interp.real, hkkn] at h
  rcases hkkn2 : intValue? (env "n2") with _ | kn2
  · exfalso
    have h := hF.self_of_nhds
    simp [rule61_nondegenerate, Defined, eval, Interp.real, hkkn, hkkn2] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule61_nondegenerate, Defined, eval, Interp.real, hkkn, hkkn2, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rule61_nondegenerate, Defined, eval, Interp.real, hkkn, hkkn2, hkkp, hkkq] at h
  rcases hkkr : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rule61_nondegenerate, Defined, eval, Interp.real, hkkn, hkkn2, hkkp, hkkq, hkkr] at h
  have epq : intValue? (env "p" + env "q") = some (kp + kq) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkkq,
        (intValue?_eq _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule61_nondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kn2 < 0 → w ≠ 0) ∧ (kq < 0 → env "d" + env "e" * w ^ kn ≠ 0) ∧
          (kr < 0 → env "f" + env "g" * w ^ kn ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ kn2 ≠ 0) :=
          by
    intro w h
    simp [rule61_nondegenerate, Defined, eval, Interp.real, hkkn, hkkn2, hkkp, hkkq, hkkr] at h ⊢
    tauto
  have hn2 : kn2 = kn * 2 := by
    have h := hn2e
    rw [(intValue?_eq _ _).1 hkkn2, (intValue?_eq _ _).1 hkkn] at h
    have h' : ((kn2 : ℤ) : ℝ) = ((kn * 2 : ℤ) : ℝ) := by push_cast; rw [h]; ring
    exact_mod_cast h'
  have hX2 : ∀ w : ℝ, w ^ kn2 = (w ^ kn) ^ 2 := by
    intro w
    rw [hn2, zpow_mul]
    norm_num
  have hfac : ∀ w, env "a" + env "c" * w ^ kn2 = (env "d" + env "e" * w ^ kn) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn) := by
    intro w
    rw [hX2 w]
    generalize w ^ kn = Y
    field_simp
    first
    | linear_combination Y * hrel
    | linear_combination (-Y) * hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule61_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hw2, hL, hG, hQ⟩ := hD w hw
    have hQLM : env "a" + env "c" * w ^ kn2 ≠ 0 → env "d" + env "e" * w ^ kn ≠ 0 ∧ env "a" *
        (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : kq + kp < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => by
      by_cases hm : kq < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f1' : kp + kq < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => f1 (by omega)
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, Interp.real, hkkn, hkkp, hkkr, epq, S1_2_3.ivm1R] at hw0 hw2 hL hG hQ f1 f1' f2 ⊢
    clear hfac hX2 hD hF hc hw hQLM
    repeat' constructor
    all_goals assumption
  · filter_upwards with w
    simp [rule61_nondegenerate, Defined, recEnv]
  · simp only [rule61_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ kn) ^ (kp + kq) *
        (env "f" + env "g" * t ^ kn) ^ kr *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn) ^ kp) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkkn, hkkp, hkkr, epq, S1_2_3.ivm1R]
    have hfun : (fun w => eval Interp.real (recEnv env (rule61_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule61_nondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rule61_nondegenerate, eval, recEnv]
    have hEF : eval Interp.real (Function.update env "x" t) rule61_nondegenerate.body =
        (env "d" + env "e" * t ^ kn) ^ kq * (env "f" + env "g" * t ^ kn) ^ kr *
        (env "a" + env "c" * t ^ kn2) ^ kp := by
      simp [rule61_nondegenerate, eval, Interp.real, hkkn, hkkn2, hkkp, hkkq, hkkr]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨-, -, hL, -, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ kn2 ≠ 0 → env "d" + env "e" * t ^ kn ≠ 0 ∧ env "a" *
        (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t ^ kn) ^ kq * (env "d" + env "e" * t ^ kn) ^ kp =
        (env "d" + env "e" * t ^ kn) ^ (kp + kq) := by
      rw [show kp + kq = kq + kp by ring]
      apply S1_2_3.zmerge
      by_cases hL0 : env "d" + env "e" * t ^ kn = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow (env "d" + env "e" * t ^ kn), ← hmerge]
    ring

theorem rule61_nondegenerate_complex : rule61_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule61_nondegenerate.conditions rule61_nondegenerate.body
    rule61_nondegenerate.result rule61_nondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule61_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rule61_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rule61_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, S1_2_3.iv2C, sub_eq_add_neg] using h
  have hn2e : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule61_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule61_nondegenerate, Defined, eval, Interp.complex, hkkn] at h
  rcases hkkn2 : intValue? (env "n2") with _ | kn2
  · exfalso
    have h := hF.self_of_nhds
    simp [rule61_nondegenerate, Defined, eval, Interp.complex, hkkn, hkkn2] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule61_nondegenerate, Defined, eval, Interp.complex, hkkn, hkkn2, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rule61_nondegenerate, Defined, eval, Interp.complex, hkkn, hkkn2, hkkp, hkkq] at h
  rcases hkkr : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rule61_nondegenerate, Defined, eval, Interp.complex, hkkn, hkkn2, hkkp, hkkq, hkkr] at h
  have epq : intValue? (env "p" + env "q") = some (kp + kq) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkkq,
        (intValue?_eq _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule61_nondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kn2 < 0 → w ≠ 0) ∧ (kq < 0 → env "d" + env "e" * w ^ kn ≠ 0) ∧
          (kr < 0 → env "f" + env "g" * w ^ kn ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ kn2 ≠ 0) :=
          by
    intro w h
    simp [rule61_nondegenerate, Defined, eval, Interp.complex, hkkn, hkkn2, hkkp, hkkq, hkkr] at h ⊢
    tauto
  have hn2 : kn2 = kn * 2 := by
    have h := hn2e
    rw [(intValue?_eq _ _).1 hkkn2, (intValue?_eq _ _).1 hkkn] at h
    have h' : ((kn2 : ℤ) : ℂ) = ((kn * 2 : ℤ) : ℂ) := by push_cast; rw [h]; ring
    exact_mod_cast h'
  have hX2 : ∀ w : ℂ, w ^ kn2 = (w ^ kn) ^ 2 := by
    intro w
    rw [hn2, zpow_mul]
    norm_num
  have hfac : ∀ w, env "a" + env "c" * w ^ kn2 = (env "d" + env "e" * w ^ kn) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn) := by
    intro w
    rw [hX2 w]
    generalize w ^ kn = Y
    field_simp
    first
    | linear_combination Y * hrel
    | linear_combination (-Y) * hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule61_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hw2, hL, hG, hQ⟩ := hD w hw
    have hQLM : env "a" + env "c" * w ^ kn2 ≠ 0 → env "d" + env "e" * w ^ kn ≠ 0 ∧ env "a" *
        (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : kq + kp < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => by
      by_cases hm : kq < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f1' : kp + kq < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => f1 (by omega)
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, Interp.complex, hkkn, hkkp, hkkr, epq,
        S1_2_3.ivm1C] at hw0 hw2 hL hG hQ f1 f1' f2 ⊢
    clear hfac hX2 hD hF hc hw hQLM
    repeat' constructor
    all_goals assumption
  · filter_upwards with w
    simp [rule61_nondegenerate, Defined, recEnv]
  · simp only [rule61_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ kn) ^ (kp + kq) *
        (env "f" + env "g" * t ^ kn) ^ kr *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn) ^ kp) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkkn, hkkp, hkkr, epq, S1_2_3.ivm1C]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule61_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule61_nondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rule61_nondegenerate, eval, recEnv]
    have hEF : eval Interp.complex (Function.update env "x" t) rule61_nondegenerate.body =
        (env "d" + env "e" * t ^ kn) ^ kq * (env "f" + env "g" * t ^ kn) ^ kr *
        (env "a" + env "c" * t ^ kn2) ^ kp := by
      simp [rule61_nondegenerate, eval, Interp.complex, hkkn, hkkn2, hkkp, hkkq, hkkr]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨-, -, hL, -, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ kn2 ≠ 0 → env "d" + env "e" * t ^ kn ≠ 0 ∧ env "a" *
        (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t ^ kn) ^ kq * (env "d" + env "e" * t ^ kn) ^ kp =
        (env "d" + env "e" * t ^ kn) ^ (kp + kq) := by
      rw [show kp + kq = kq + kp by ring]
      apply S1_2_3.zmerge
      by_cases hL0 : env "d" + env "e" * t ^ kn = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow (env "d" + env "e" * t ^ kn), ← hmerge]
    ring

theorem listRule11_nondegenerate_real : listRule11_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" listRule11_nondegenerate.conditions listRule11_nondegenerate.body
    listRule11_nondegenerate.result listRule11_nondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [listRule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [listRule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, S1_2_3.iv2R, sub_eq_add_neg] using h
  have hn2e : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [listRule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule11_nondegenerate, Defined, eval, Interp.real, hkkn] at h
  rcases hkkn2 : intValue? (env "n2") with _ | kn2
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule11_nondegenerate, Defined, eval, Interp.real, hkkn, hkkn2] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule11_nondegenerate, Defined, eval, Interp.real, hkkn, hkkn2, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule11_nondegenerate, Defined, eval, Interp.real, hkkn, hkkn2, hkkp, hkkq] at h
  have epq : intValue? (env "p" + env "q") = some (kp + kq) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkkq,
        (intValue?_eq _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) listRule11_nondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kn2 < 0 → w ≠ 0) ∧ (kq < 0 → env "d" + env "e" * w ^ kn ≠ 0) ∧
          (kp < 0 → env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 ≠ 0) := by
    intro w h
    simp [listRule11_nondegenerate, Defined, eval, Interp.real, hkkn, hkkn2, hkkp, hkkq] at h ⊢
    tauto
  have hn2 : kn2 = kn * 2 := by
    have h := hn2e
    rw [(intValue?_eq _ _).1 hkkn2, (intValue?_eq _ _).1 hkkn] at h
    have h' : ((kn2 : ℤ) : ℝ) = ((kn * 2 : ℤ) : ℝ) := by push_cast; rw [h]; ring
    exact_mod_cast h'
  have hX2 : ∀ w : ℝ, w ^ kn2 = (w ^ kn) ^ 2 := by
    intro w
    rw [hn2, zpow_mul]
    norm_num
  have hfac : ∀ w, env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 = (env "d" + env "e" * w ^ kn) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn) := by
    intro w
    rw [hX2 w]
    generalize w ^ kn = Y
    field_simp
    first
    | linear_combination Y * hrel
    | linear_combination (-Y) * hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule11_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hw2, hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 ≠ 0 → env "d" + env "e" *
        w ^ kn ≠ 0 ∧ env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : kq + kp < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => by
      by_cases hm : kq < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f1' : kp + kq < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => f1 (by omega)
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, Interp.real, hkkn, hkkp, epq, S1_2_3.ivm1R] at hw0 hw2 hL hQ f1 f1' f2 ⊢
    clear hfac hX2 hD hF hc hw hQLM
    repeat' constructor
    all_goals assumption
  · filter_upwards with w
    simp [listRule11_nondegenerate, Defined, recEnv]
  · simp only [listRule11_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ kn) ^ (kp + kq) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn) ^ kp) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkkn, hkkp, epq, S1_2_3.ivm1R]
    have hfun : (fun w => eval Interp.real (recEnv env (listRule11_nondegenerate.integrals.map (·.1)) Φ
        "x" w) listRule11_nondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [listRule11_nondegenerate, eval, recEnv]
    have hEF : eval Interp.real (Function.update env "x" t) listRule11_nondegenerate.body =
        (env "d" + env "e" * t ^ kn) ^ kq *
        (env "a" + env "b" * t ^ kn + env "c" * t ^ kn2) ^ kp := by
      simp [listRule11_nondegenerate, eval, Interp.real, hkkn, hkkn2, hkkp, hkkq]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨-, -, hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "b" * t ^ kn + env "c" * t ^ kn2 ≠ 0 → env "d" + env "e" *
        t ^ kn ≠ 0 ∧ env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t ^ kn) ^ kq * (env "d" + env "e" * t ^ kn) ^ kp =
        (env "d" + env "e" * t ^ kn) ^ (kp + kq) := by
      rw [show kp + kq = kq + kp by ring]
      apply S1_2_3.zmerge
      by_cases hL0 : env "d" + env "e" * t ^ kn = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow (env "d" + env "e" * t ^ kn), ← hmerge]
    ring

theorem listRule11_nondegenerate_complex : listRule11_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" listRule11_nondegenerate.conditions listRule11_nondegenerate.body
    listRule11_nondegenerate.result listRule11_nondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [listRule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [listRule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, S1_2_3.iv2C, sub_eq_add_neg] using h
  have hn2e : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [listRule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule11_nondegenerate, Defined, eval, Interp.complex, hkkn] at h
  rcases hkkn2 : intValue? (env "n2") with _ | kn2
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule11_nondegenerate, Defined, eval, Interp.complex, hkkn, hkkn2] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule11_nondegenerate, Defined, eval, Interp.complex, hkkn, hkkn2, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule11_nondegenerate, Defined, eval, Interp.complex, hkkn, hkkn2, hkkp, hkkq] at h
  have epq : intValue? (env "p" + env "q") = some (kp + kq) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkkq,
        (intValue?_eq _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) listRule11_nondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kn2 < 0 → w ≠ 0) ∧ (kq < 0 → env "d" + env "e" * w ^ kn ≠ 0) ∧
          (kp < 0 → env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 ≠ 0) := by
    intro w h
    simp [listRule11_nondegenerate, Defined, eval, Interp.complex, hkkn, hkkn2, hkkp, hkkq] at h ⊢
    tauto
  have hn2 : kn2 = kn * 2 := by
    have h := hn2e
    rw [(intValue?_eq _ _).1 hkkn2, (intValue?_eq _ _).1 hkkn] at h
    have h' : ((kn2 : ℤ) : ℂ) = ((kn * 2 : ℤ) : ℂ) := by push_cast; rw [h]; ring
    exact_mod_cast h'
  have hX2 : ∀ w : ℂ, w ^ kn2 = (w ^ kn) ^ 2 := by
    intro w
    rw [hn2, zpow_mul]
    norm_num
  have hfac : ∀ w, env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 = (env "d" + env "e" * w ^ kn) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn) := by
    intro w
    rw [hX2 w]
    generalize w ^ kn = Y
    field_simp
    first
    | linear_combination Y * hrel
    | linear_combination (-Y) * hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule11_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hw2, hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 ≠ 0 → env "d" + env "e" *
        w ^ kn ≠ 0 ∧ env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : kq + kp < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => by
      by_cases hm : kq < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f1' : kp + kq < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => f1 (by omega)
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, Interp.complex, hkkn, hkkp, epq, S1_2_3.ivm1C] at hw0 hw2 hL hQ f1 f1' f2 ⊢
    clear hfac hX2 hD hF hc hw hQLM
    repeat' constructor
    all_goals assumption
  · filter_upwards with w
    simp [listRule11_nondegenerate, Defined, recEnv]
  · simp only [listRule11_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ kn) ^ (kp + kq) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn) ^ kp) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkkn, hkkp, epq, S1_2_3.ivm1C]
    have hfun : (fun w => eval Interp.complex (recEnv env (listRule11_nondegenerate.integrals.map (·.1)) Φ
        "x" w) listRule11_nondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [listRule11_nondegenerate, eval, recEnv]
    have hEF : eval Interp.complex (Function.update env "x" t) listRule11_nondegenerate.body =
        (env "d" + env "e" * t ^ kn) ^ kq *
        (env "a" + env "b" * t ^ kn + env "c" * t ^ kn2) ^ kp := by
      simp [listRule11_nondegenerate, eval, Interp.complex, hkkn, hkkn2, hkkp, hkkq]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨-, -, hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "b" * t ^ kn + env "c" * t ^ kn2 ≠ 0 → env "d" + env "e" *
        t ^ kn ≠ 0 ∧ env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t ^ kn) ^ kq * (env "d" + env "e" * t ^ kn) ^ kp =
        (env "d" + env "e" * t ^ kn) ^ (kp + kq) := by
      rw [show kp + kq = kq + kp by ring]
      apply S1_2_3.zmerge
      by_cases hL0 : env "d" + env "e" * t ^ kn = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow (env "d" + env "e" * t ^ kn), ← hmerge]
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 1, e = 1, n = 1, n2 = 2, p = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1233r11_counterexample_real and rubi1233r11_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule11_counterexample_real : ¬ listRule11.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule11.conditions listRule11.body listRule11.result listRule11.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "b" ∨ s = "e" ∨ s = "n" ∨ s = "p" ∨ s = "q" then 1 else if s = "n2" then 2 else 0) (1 : ℝ) (by simp [listRule11, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule11, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num) ⟨listRule11.integrals[0]!, by simp [listRule11], ?_⟩
  intro h
  simp [listRule11, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at b = 1, e = 1, n = 1, n2 = 2, p = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1233r11_counterexample_real and rubi1233r11_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule11_counterexample_complex : ¬ listRule11.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule11.conditions listRule11.body listRule11.result listRule11.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "b" ∨ s = "e" ∨ s = "n" ∨ s = "p" ∨ s = "q" then 1 else if s = "n2" then 2 else 0) (1 : ℂ) (by simp [listRule11, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule11, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num) ⟨listRule11.integrals[0]!, by simp [listRule11], ?_⟩
  intro h
  simp [listRule11, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at e = 1, n = 1, n2 = 2, p = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1233r12_counterexample_real and rubi1233r12_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule12_counterexample_real : ¬ listRule12.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule12.conditions listRule12.body listRule12.result listRule12.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "e" ∨ s = "n" ∨ s = "p" ∨ s = "q" then 1 else if s = "n2" then 2 else 0) (1 : ℝ) (by simp [listRule12, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule12, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num) ⟨listRule12.integrals[0]!, by simp [listRule12], ?_⟩
  intro h
  simp [listRule12, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at e = 1, n = 1, n2 = 2, p = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1233r12_counterexample_real and rubi1233r12_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule12_counterexample_complex : ¬ listRule12.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule12.conditions listRule12.body listRule12.result listRule12.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "e" ∨ s = "n" ∨ s = "p" ∨ s = "q" then 1 else if s = "n2" then 2 else 0) (1 : ℂ) (by simp [listRule12, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule12, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num) ⟨listRule12.integrals[0]!, by simp [listRule12], ?_⟩
  intro h
  simp [listRule12, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at b = 1, e = 1, f = 1, g = 1, n = 1, n2 = 2, p = 1, q = 1, r = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1233r50_counterexample_real and rubi1233r50_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule60_counterexample_real : ¬ rule60.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule60.conditions rule60.body rule60.result rule60.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "b" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "n" ∨ s = "p" ∨ s = "q" ∨ s = "r" then 1 else if s = "n2" then 2 else 0) (1 : ℝ) (by simp [rule60, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule60, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num) ⟨rule60.integrals[0]!, by simp [rule60], ?_⟩
  intro h
  simp [rule60, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at b = 1, e = 1, f = 1, g = 1, n = 1, n2 = 2, p = 1, q = 1, r = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1233r50_counterexample_real and rubi1233r50_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule60_counterexample_complex : ¬ rule60.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule60.conditions rule60.body rule60.result rule60.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "b" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "n" ∨ s = "p" ∨ s = "q" ∨ s = "r" then 1 else if s = "n2" then 2 else 0) (1 : ℂ) (by simp [rule60, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule60, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num) ⟨rule60.integrals[0]!, by simp [rule60], ?_⟩
  intro h
  simp [rule60, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at e = 1, f = 1, g = 1, n = 1, n2 = 2, p = 1, q = 1, r = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1233r51_counterexample_real and rubi1233r51_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule61_counterexample_real : ¬ rule61.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule61.conditions rule61.body rule61.result rule61.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "n" ∨ s = "p" ∨ s = "q" ∨ s = "r" then 1 else if s = "n2" then 2 else 0) (1 : ℝ) (by simp [rule61, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule61, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num) ⟨rule61.integrals[0]!, by simp [rule61], ?_⟩
  intro h
  simp [rule61, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at e = 1, f = 1, g = 1, n = 1, n2 = 2, p = 1, q = 1, r = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1233r51_counterexample_real and rubi1233r51_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule61_counterexample_complex : ¬ rule61.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule61.conditions rule61.body rule61.result rule61.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "n" ∨ s = "p" ∨ s = "q" ∨ s = "r" then 1 else if s = "n2" then 2 else 0) (1 : ℂ) (by simp [rule61, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule61, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num) ⟨rule61.integrals[0]!, by simp [rule61], ?_⟩
  intro h
  simp [rule61, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem linTrinomSplit_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule66.conditions rule66.body rule66.result rule66.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule66])
  have hn2 : env "n2" = 2 * env "n" := by simpa [Cond.Holds, Defined, eval] using heq.2.2
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rule66, Defined, eval, hn2, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule66, Defined, eval, hn2, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule66, Defined, eval, hn2, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rule66, Defined, eval, hn2, hkq] at h
  have k2 : I.toInt? (2 * env "n") = some (2 * kn) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule66, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    simp [rule66, Defined, eval, hn2, hkm, hkn, hkp, hkq, k2] at hw
    rcases hi with rfl | rfl <;> simp [Defined, eval, hn2, hkm, hkn, hkp, hkq, k2]
    · exact ⟨⟨hw.1.2.1, hw.1.2.2⟩, hw.2⟩
    · exact hw
  · exact Eventually.of_forall fun _ => by simp [rule66, Defined]
  · simp only [rule66, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule66.integrals.map (·.1)) Φ "x" w)
        rule66.result) = fun w => env "A" * Φ "I1" w + env "B" * Φ "I2" w := by
      funext w
      simp [rule66, eval, recEnv]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    simp [rule66, eval, hn2, hkm, hkn, hkp, hkq, k2]
    ring

theorem rule66_real : rule66.Holds .real := linTrinomSplit_holds Interp.real

theorem rule66_complex : rule66.Holds .complex := linTrinomSplit_holds Interp.complex

theorem linBinomSplit_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule67.conditions rule67.body rule67.result rule67.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule67])
  have hn2 : env "n2" = 2 * env "n" := by simpa [Cond.Holds, Defined, eval] using heq.2.2
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rule67, Defined, eval, hn2, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule67, Defined, eval, hn2, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule67, Defined, eval, hn2, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rule67, Defined, eval, hn2, hkq] at h
  have k2 : I.toInt? (2 * env "n") = some (2 * kn) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule67, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    simp [rule67, Defined, eval, hn2, hkm, hkn, hkp, hkq, k2] at hw
    rcases hi with rfl | rfl <;> simp [Defined, eval, hn2, hkm, hkn, hkp, hkq, k2]
    · exact ⟨⟨hw.1.2.1, hw.1.2.2⟩, hw.2⟩
    · exact hw
  · exact Eventually.of_forall fun _ => by simp [rule67, Defined]
  · simp only [rule67, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule67.integrals.map (·.1)) Φ "x" w)
        rule67.result) = fun w => env "A" * Φ "I1" w + env "B" * Φ "I2" w := by
      funext w
      simp [rule67, eval, recEnv]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    simp [rule67, eval, hn2, hkm, hkn, hkp, hkq, k2]
    ring

theorem rule67_real : rule67.Holds .real := linBinomSplit_holds Interp.real

theorem rule67_complex : rule67.Holds .complex := linBinomSplit_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.3.3 #12** with `d ≠ 0` and `e ≠ 0`: `a + c x²ⁿ = (d + e xⁿ) (a/d + c xⁿ/e)`. -/
theorem rubi1233r12Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule12_nondegenerate.conditions listRule12_nondegenerate.body listRule12_nondegenerate.result listRule12_nondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [listRule12_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [listRule12_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [listRule12_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule12_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec52_toInt?_two] using h
  have hdi : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule12_nondegenerate, Defined, eval, hkn] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hkn2 : I.toInt? (env "n2") = some (2 * j) :=
    (I.toInt?_eq _ _).2 (by rw [hn2, hn]; push_cast; ring)
  have hQ : ∀ w : 𝕜, (env "a" + env "c" * w ^ (2 * j)) = (env "d" + env "e" * w ^ j) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ j) := fun w => by
    rw [show w ^ (2 * j) = (w ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
    linear_combination (-(w ^ j) * (env "d")⁻¹ * (env "e")⁻¹) * h1 +
      (env "c" * env "d" * (env "e")⁻¹ * w ^ j) * hdi +
      (env "a" * env "e" * (env "d")⁻¹ * w ^ j) * hei - env "a" * hdi - env "c" * (w ^ j) ^ 2 * hei
  rcases hkm : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule12_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule12_nondegenerate, Defined, eval, hkp] at h
  have hm : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "p" + env "q") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule12_nondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (k < 0 → (env "d" + env "e" * w ^ j) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ (2 * j)) ≠ 0) := by
    intro w h
    simp [listRule12_nondegenerate, Defined, eval, hkn, hkn2, hkm, hkp] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h0', h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkn, hkmp, hkp, Toolkit.integrationRec52_toInt?_neg_one, hd, he]
    refine ⟨⟨h0', fun hkq => ?_⟩, h0', fun hq h0 => h2' hq (by rw [hQ w, h0, mul_zero])⟩
    by_cases hq : q < 0
    · intro h0
      exact h2' hq (by rw [hQ w, h0, zero_mul])
    · exact h1' (by omega)
  · exact Eventually.of_forall fun w => by simp [listRule12_nondegenerate, Defined, eval, recEnv]
  · simp only [listRule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule12_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule12_nondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [listRule12_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [listRule12_nondegenerate, eval, hkn, hkn2, hkm, hkp, hkmp, Toolkit.integrationRec52_toInt?_neg_one]
    have hz : (env "d" + env "e" * t ^ j) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hD0 : (env "d" + env "e" * t ^ j) = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.2.1 (by omega) hD0
        have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.2 (by omega) (by rw [hQ t, hD0, zero_mul])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hD0
    rw [hQ t, mul_zpow (env "d" + env "e" * t ^ j) _ q, zpow_add' hz]
    ring

theorem listRule12_nondegenerate_real : listRule12_nondegenerate.Holds .real :=
  rubi1233r12Nondeg_holds Interp.real

theorem listRule12_nondegenerate_complex : listRule12_nondegenerate.Holds .complex :=
  rubi1233r12Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi_1_2_3_3_r50 with NeQ[d, 0]; NeQ[e, 0] -/
def rule60_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_3_r50_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n")))) (.var "r"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n")))) (.var "r"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "q", "r", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9172
  description := "rubi_1_2_3_3_r50 with NeQ[d, 0]; NeQ[e, 0]"
  provenance := S1_2.Helpers.migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:50" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#50"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi1233r50Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule60_nondegenerate.conditions rule60_nondegenerate.body rule60_nondegenerate.result rule60_nondegenerate.integrals := by
  intro env hc t hF
  have heq : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rule60_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.integrationRec99_toInt?_two] at h
    linear_combination h
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule60_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule60_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rule60_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  rcases hk_q : I.toInt? (env "q") with _ | kq
  · exfalso; have h := hF.self_of_nhds; simp [rule60_nondegenerate, Defined, eval, hk_q] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule60_nondegenerate, Defined, eval, hk_q, hk_n] at h
  rcases hk_r : I.toInt? (env "r") with _ | kr
  · exfalso; have h := hF.self_of_nhds; simp [rule60_nondegenerate, Defined, eval, hk_q, hk_n, hk_r] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule60_nondegenerate, Defined, eval, hk_q, hk_n, hk_r, hk_p] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have h_q : env "q" = (kq : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have epq : I.toInt? (env "p" + env "q") = some (k + kq) := (I.toInt?_eq _ _).2 (by rw [h_p, h_q]; push_cast; ring)
  have hQ : ∀ w : 𝕜, (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2) = (env "d" + env "e" * w ^ j) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ j) := by
    intro w
    field_simp
    first | linear_combination (-(w ^ j)) * heq | linear_combination (w ^ j) * heq | linear_combination (-(w ^ j) * env "d" * env "e") * heq | linear_combination (w ^ j * env "d" * env "e") * heq
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule60_nondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (kq < 0 → (env "d" + env "e" * w ^ j) ≠ 0) ∧ (kr < 0 → (env "f" + env "g" * w ^ j) ≠ 0) ∧ (k < 0 → (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2) ≠ 0) := by
    intro w h
    simp [rule60_nondegenerate, Defined, eval, hk_q, hk_n, hk_r, hk_p, e2, hsq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2.2, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule60_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    have hD : k + kq < 0 → (env "d" + env "e" * w ^ j) ≠ 0 := by
      intro h
      by_cases hq : kq < 0
      · exact h2 hq
      · have := h4 (by omega); rw [hQ w] at this; exact left_ne_zero_of_mul this
    have hE : k < 0 → (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ j) ≠ 0 := by
      intro h; have := h4 h; rw [hQ w] at this; exact right_ne_zero_of_mul this
    simp [Defined, eval, hk_n, hk_r, hk_p, epq, Toolkit.integrationRec99_toInt?_neg_one, hd, he]
    exact ⟨⟨⟨h1, hD⟩, h1, h3⟩, h1, hE⟩
  · exact Eventually.of_forall fun w => by simp [rule60_nondegenerate, Defined]
  · simp only [rule60_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule60_nondegenerate.integrals.map (·.1)) Φ "x" w) rule60_nondegenerate.result) = Φ "I1" := by
      funext w; simp [rule60_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨h1, h2, h3, h4⟩ := hBody t hF.self_of_nhds
    have hadd : (env "d" + env "e" * t ^ j) ^ (k + kq) = (env "d" + env "e" * t ^ j) ^ k * (env "d" + env "e" * t ^ j) ^ kq := by
      by_cases hD0 : (env "d" + env "e" * t ^ j) = 0
      · have hkq : 0 ≤ kq := by by_contra h; exact h2 (by omega) hD0
        have hk' : 0 ≤ k := by
          by_contra h
          have := h4 (by omega); rw [hQ t, hD0, zero_mul] at this; exact this rfl
        rcases em (k + kq = 0) with h0 | h0
        · have : k = 0 := by omega
          have : kq = 0 := by omega
          subst_vars; simp
        · exact zpow_add' (Or.inr (Or.inl h0))
      · exact zpow_add₀ hD0 _ _
    have key : (env "d" + env "e" * t ^ j) ^ (k + kq) * (env "f" + env "g" * t ^ j) ^ kr * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ j) ^ k = (env "d" + env "e" * t ^ j) ^ kq * (env "f" + env "g" * t ^ j) ^ kr * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ k := by
      rw [hQ t, mul_zpow, hadd]
      ring
    simpa [rule60_nondegenerate, eval, hk_q, hk_n, hk_r, hk_p, e2, epq, hsq, Toolkit.integrationRec99_toInt?_neg_one] using key

theorem rule60_nondegenerate_real : rule60_nondegenerate.Holds .real := rubi1233r50Nondeg_holds Interp.real

theorem rule60_nondegenerate_complex : rule60_nondegenerate.Holds .complex := rubi1233r50Nondeg_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #11: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`. -/
theorem rubi1233r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" listRule11_nondegenerate.conditions
      listRule11_nondegenerate.body
      listRule11_nondegenerate.result listRule11_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule11_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, h0, ⟨k, hk⟩, he, hd⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x n + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(powers K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem listRule11_nondegenerate_fractional_real : listRule11_nondegenerate.HoldsF .real :=
  rubi1233r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem listRule11_nondegenerate_fractional_complex : listRule11_nondegenerate.HoldsF .complex :=
  rubi1233r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #12: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`, `b = 0`. -/
theorem rubi1233r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" listRule12_nondegenerate.conditions
      listRule12_nondegenerate.body
      listRule12_nondegenerate.result listRule12_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule12_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, h0, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(powers K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem listRule12_nondegenerate_fractional_real : listRule12_nondegenerate.HoldsF .real :=
  rubi1233r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem listRule12_nondegenerate_fractional_complex : listRule12_nondegenerate.HoldsF .complex :=
  rubi1233r12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #50: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`, with a third factor. -/
theorem rubi1233r50Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" rule60_nondegenerate.conditions
      rule60_nondegenerate.body
      rule60_nondegenerate.result rule60_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule60_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "p" = p, env "q" = q, env "r" = r, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, h0, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hG⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x n + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(powers K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rule60_nondegenerate_fractional_real : rule60_nondegenerate.HoldsF .real :=
  rubi1233r50Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rule60_nondegenerate_fractional_complex : rule60_nondegenerate.HoldsF .complex :=
  rubi1233r50Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #51: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`, `b = 0`, with a third factor.
  -/
theorem rubi1233r51Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" rule61_nondegenerate.conditions
      rule61_nondegenerate.body
      rule61_nondegenerate.result rule61_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule61_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "p" = p, env "q" = q, env "r" = r, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, h0, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hG⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(powers K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rule61_nondegenerate_fractional_real : rule61_nondegenerate.HoldsF .real :=
  rubi1233r51Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rule61_nondegenerate_fractional_complex : rule61_nondegenerate.HoldsF .complex :=
  rubi1233r51Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #47: `a + b x^(-n) + c x^n = x^(-n) (b + a x^n + c x^(2 n))`. -/
theorem rubi1233r47_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" rule57.conditions
      rule57.body
      rule57.result rule57.integrals := by
  intro env hcs t hF
  simp [rule57, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "n" = n, env "mn" = mn at *
  obtain ⟨rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x (-n) + c * P.pow x n =
      P.pow x n ^ (-1 : ℤ) * (b + a * P.pow x n + c * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := powers K combine h
    simp only [h1, h2, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : -(n * k) = ((0 : ℤ) : 𝕜) + n * ((-1 * k : ℤ) : 𝕜) := by push_cast; ring
  have hzero (x : 𝕜) (h : P.powDefined x n) := K.int_defined x 0 (K.ne_zero _ _ h)
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (-(n * k)) := by
    rw [hexp]
    filter_upwards [hN] with x h using (combine x _ n _ (hzero x h) h).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (powers K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (b + a * P.pow x n + c * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t _ n _ (hzero t hn) hn).2, K.pow_int, K.pow_int, K.pow_int, factor t hn,
    mul_zpow, ← zpow_mul, zpow_zero]
  ring

theorem rule57_fractional_real : rule57.HoldsF .real :=
  rubi1233r47_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rule57_fractional_complex : rule57.HoldsF .complex :=
  rubi1233r47_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

/-- Release #64: `(d1 + e1 x^(n/2)) (d2 + e2 x^(n/2)) = d1 d2 + e1 e2 x^n`. -/
theorem r1233c64_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (conjugate : ∀ d e f g m z : 𝕜, I.lt 0 d → I.lt 0 f → e * f + d * g = 0 →
      (¬∃ j : ℤ, m = j) → P.powDefined (d + e * z) m → P.powDefined (f + g * z) m →
      P.powDefined ((d + e * z) * (f + g * z)) m ∧
      P.pow ((d + e * z) * (f + g * z)) m = P.pow (d + e * z) m * P.pow (f + g * z) m) :
    AntiderivRecHoldsF I P "x" rule64.conditions rule64.body
      rule64.result rule64.integrals := by
  intro env hcs t hF
  simp [rule64, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1, env "d2" = d2,
    env "e2" = e2, env "p" = p, env "q" = q, env "n" = n, env "n2" = n2, env "non2" = non2 at *
  obtain ⟨rfl, rfl, h0, hd1, hd2⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hY, hU⟩, -, hV⟩, ⟨hN, hN2⟩, hQ⟩ := hF
  have step (x : 𝕜) (hy : P.powDefined x (n * 2⁻¹)) (hu : P.powDefined
    (d1 + e1 * P.pow x (n * 2⁻¹)) q)
      (hv : P.powDefined (d2 + e2 * P.pow x (n * 2⁻¹)) q) :
      P.powDefined (d1 * d2 + e1 * e2 * P.pow x n) q ∧ P.pow (d1 * d2 + e1 * e2 * P.pow x n) q =
        P.pow (d1 + e1 * P.pow x (n * 2⁻¹)) q * P.pow (d2 + e2 * P.pow x (n * 2⁻¹)) q := by
    have h := (powers K combine hy).2.2.1
    rw [show 2 * (n * 2⁻¹) = n by field_simp] at h
    rw [h, show d1 * d2 + e1 * e2 * P.pow x (n * 2⁻¹) ^ 2 =
      (d1 + e1 * P.pow x (n * 2⁻¹)) * (d2 + e2 * P.pow x (n * 2⁻¹)) by
        linear_combination -P.pow x (n * 2⁻¹) * h0]
    by_cases hi : ∃ j : ℤ, q = j
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨K.int_defined _ j (mul_ne_zero (K.ne_zero _ _ hu) (K.ne_zero _ _ hv)),
        by simp only [K.pow_int, mul_zpow]⟩
    · have hi' : ¬∃ j, I.toInt? q = some j := fun ⟨j, hj⟩ => hi ⟨j, (I.toInt?_eq _ _).1 hj⟩
      exact conjugate d1 e1 d2 e2 q _ (hd1.resolve_left hi') (hd2.resolve_left hi')
        (by linear_combination h0) hi hu hv
  have hW : ∀ᶠ x in 𝓝 t, P.powDefined (d1 * d2 + e1 * e2 * P.pow x n) q := by
    filter_upwards [hY, hU, hV] with x h₁ h₂ h₃ using (step x h₁ h₂ h₃).1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [(step t hY.self_of_nhds hU.self_of_nhds hV.self_of_nhds).2]

theorem rule64_fractional_real : rule64.HoldsF .real :=
  r1233c64_holdsF Interp.real PowerExt.real PowerCalc.real real_combine
    S1_2.real_conjugate

theorem rule64_fractional_complex : rule64.HoldsF .complex :=
  r1233c64_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine
    S1_2.complex_conjugate

end

end OSR.Rubi.S1_2_3_3
