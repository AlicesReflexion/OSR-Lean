module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Rubi.C1.S1_2_1_2.Proofs5
public import OSR.Rubi.C1.S1_2_1_2.Proofs6
public import OSR.Rubi.C1.S1_2_1_3.Proofs1
public import OSR.Rubi.C1.S1_2_1_3.Proofs2
public import OSR.Rubi.C1.S1_2_1_3List.Proofs2
public import OSR.Rubi.C1.S1_2_1_4.Proofs1
public import OSR.Rubi.C1.S1_2_1_4List.Proofs3
public import OSR.Rubi.C1.S1_2_1_4List.Proofs4
public import OSR.Rubi.C1.S1_2_1_5.Proofs1
public import OSR.Rubi.C1.S1_2_1_7List.Proofs2
public import OSR.Rubi.C1.S1_2_2_1.Proofs1
public import OSR.Rubi.C1.S1_2_2_3.Proofs3
public import OSR.Rubi.C1.S1_2_2_4.Proofs4
public import OSR.Rubi.C1.S1_2_3_3.Stated
public import OSR.Rubi.C1.S1_2_3_4.Stated
public import OSR.Rubi.C1.S1_2_3_5.Proofs
public import OSR.Toolkit.Witnesses.Algebraic
public import OSR.Toolkit.Witnesses.General

@[expose] public section
noncomputable section

/-! Checks of rules (trinomial products): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- rubi_1_2_1_2_r40 with the non-degeneracy conditions of its result -/
def rubi1212r40Nondeg : CRule where
  id := "integration.rubi_1_2_1_2_r40_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .gt (.int (-1)) (.var "p"), .gt (.var "m") (.int 0), .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9190
  description := "rubi_1_2_1_2_r40 with the non-degeneracy conditions of its result"
  provenance := Helpers.integrationRec101_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:40" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#40"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi1212r40Nondeg_holds [CharZero 𝕜] (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rubi1212r40Nondeg.conditions rubi1212r40Nondeg.body rubi1212r40Nondeg.result rubi1212r40Nondeg.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi1212r40Nondeg, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi1212r40Nondeg, Defined, eval, hk_m, hk_p, toInt_two] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have em1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em3 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi1212r40Nondeg.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi1212r40Nondeg, Defined, eval, hk_m, hk_p, toInt_two] at h
    first | exact h | exact ⟨h.1, h.2⟩ | tauto
  have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have hQd : HasDerivAt (fun w => (env "a" + env "c" * w ^ 2)) (env "c" * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (env "c")).const_add (env "a")
    convert this using 1
    norm_num
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi1212r40Nondeg])
  simp [Cond.Holds, Defined, eval, toInt_two] at heq
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi1212r40Nondeg])
  simp [Cond.Holds, Defined, eval] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi1212r40Nondeg])
  simp [Cond.Holds, Defined, eval] at hA1
  have ha0 : env "a" ≠ 0 := by intro h; simp [h] at hA0
  have he0 : env "e" ≠ 0 := by intro h; simp [h] at hA0
  have hp0 : env "p" + 1 ≠ 0 := by intro h; simp [h] at hA0
  have hc0 : env "c" ≠ 0 := by intro h; simp [h, ha0, he0] at heq
  have hd0 : env "d" ≠ 0 := by intro h; simp [h, ha0, he0] at heq
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi1212r40Nondeg])
  have gm := hc (.gt (.var "m") (.int 0)) (by simp [rubi1212r40Nondeg])
  have hq : q < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by simpa using gp)
  have hk : 0 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi1212r40Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨-, hQ⟩ := hBody w hw
    simp [Defined, eval, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, toInt_neg_one, toInt_two, hk1]
    first | exact fun _ => hQ (by omega) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨-, hQ⟩ := hBody w hw
    simp [rubi1212r40Nondeg, Defined, eval, recEnv, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, toInt_neg_one, toInt_two, hk0, hA0, hA1]
    first | exact fun _ => hQ (by omega) | (trace_state; sorry)
  · simp only [rubi1212r40Nondeg, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hQ0 : (env "a" + env "c" * t ^ 2) ≠ 0 := (hBody t hF.self_of_nhds).2 (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 1) * (env "a" + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, toInt_neg_one, toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi1212r40Nondeg.body = (env "d" + env "e" * t) ^ k * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [rubi1212r40Nondeg, eval, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, toInt_neg_one, toInt_two]
    have hfun : (fun w => eval I (recEnv env (rubi1212r40Nondeg.integrals.map (·.1)) Φ "x" w) rubi1212r40Nondeg.result) =
        fun w => -1 * env "d" * (env "d" + env "e" * w) ^ k * (env "a" + env "c" * w ^ 2) ^ (q + 1) * (2 * env "a" * env "e" * (env "p" + 1))⁻¹ +
          env "d" * (env "m" + 2 * env "p" + 2) * (2 * env "a" * (env "p" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi1212r40Nondeg, eval, recEnv, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, toInt_neg_one, toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hDp := HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hDd
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ (Or.inl hQ0)) hQd
    refine ((((hDp.const_mul (-1 * env "d")).mul hQp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [show (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) by rw [← zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel],
      zpow_add_one₀ hQ0]
    generalize (env "d" + env "e" * t) ^ (k - 1) = Dk
    generalize (env "a" + env "c" * t ^ 2) ^ q = Qp
    have ha : env "a" = -(env "c" * env "d" ^ 2) / env "e" ^ 2 := by
      field_simp; linear_combination heq
    rw [h_m, h_p] at *
    rw [ha]
    rw [h_p] at hp0
    field_simp
    push_cast
    ring

theorem rubi1212r40Nondeg_real : rubi1212r40Nondeg.Holds .real := rubi1212r40Nondeg_holds Interp.real Interp.real_lt_rat

theorem rubi1212r40Nondeg_complex : rubi1212r40Nondeg.Holds .complex := rubi1212r40Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus
variable {K : Type} [NontriviallyNormedField K]

theorem r1221c3_necessary (I : Interp K) (env : String → K) :
    Defined I env Rubi.S1_2_2_1.rule3.result → env "c" ≠ 0 ∨ env "p" = 0 := pole I env

end

section
open OSR OSR.Calculus Filter Topology

theorem rubi1212r39_counterexample_real : ¬ Rubi.S1_2_1_2.listRule39_superseded.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_2.listRule39_superseded.conditions Rubi.S1_2_1_2.listRule39_superseded.body Rubi.S1_2_1_2.listRule39_superseded.result Rubi.S1_2_1_2.listRule39_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "b" ∨ s = "d" ∨ s = "m" then 1 else 0) (1 : ℝ) (by simp [Rubi.S1_2_1_2.listRule39_superseded, Cond.Holds, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [Rubi.S1_2_1_2.listRule39_superseded, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat, intValue_neg_six, hw] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (fun h w => w * (((Rubi.S1_2_1_2.listRule39_superseded.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then -3 else if s = "b" ∨ s = "d" ∨ s = "m" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_2_1_2.listRule39_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_2_1_2.listRule39_superseded, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat, intValue_neg_six, recEnv] at h <;> norm_num at h

theorem rubi1212r39_counterexample_complex : ¬ Rubi.S1_2_1_2.listRule39_superseded.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" Rubi.S1_2_1_2.listRule39_superseded.conditions Rubi.S1_2_1_2.listRule39_superseded.body Rubi.S1_2_1_2.listRule39_superseded.result Rubi.S1_2_1_2.listRule39_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "b" ∨ s = "d" ∨ s = "m" then 1 else 0) (1 : ℂ) (by simp [Rubi.S1_2_1_2.listRule39_superseded, Cond.Holds, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [Rubi.S1_2_1_2.listRule39_superseded, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat, intValue_neg_six, hw] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (fun h w => w * (((Rubi.S1_2_1_2.listRule39_superseded.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "p" then -3 else if s = "b" ∨ s = "d" ∨ s = "m" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_2_1_2.listRule39_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_2_1_2.listRule39_superseded, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat, intValue_neg_six, recEnv] at h <;> norm_num at h

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1224c90_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_2_2_4.rule90.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_2_2_4.rule90,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1224c89_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_2_2_4.rule89.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_2_2_4.rule89,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1224c96_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_2_2_4.rule96.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_2_2_4.rule96,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1212c46_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_2_1_2.rule46.result) :
    env "c" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_2_1_2.rule46,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
local macro "verifyPoint" "(" tac:tactic ")" : tactic =>
  `(tactic| ($tac <;> first | assumption | positivity | (repeat' apply And.intro <;> first | assumption | positivity)))

theorem rubi1212r62Nondeg_real_admissible : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S1_2_1_2.listRule62_nondegenerate env 0 := by
  let env : String → ℝ := fun s => if s="a" ∨ s="b" then 2 else if s="m" ∨ s="p" then -1 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [Rubi.S1_2_1_2.listRule62_nondegenerate,Cond.Holds,Defined,eval,Interp.real,env,i2,i3,im,io])
  · have ha : ∀ᶠ v in 𝓝 (0:ℝ), 1+v ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℝ) ≠ 0)
    have hq : ∀ᶠ v in 𝓝 (0:ℝ), 2+2*v+v^2 ≠ 0 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually_ne (by norm_num : 2+2*(0:ℝ)+0^2≠0)
    have aa : ∀ᶠ v in 𝓝 (0:ℝ), 0<1+v := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    have qq : ∀ᶠ v in 𝓝 (0:ℝ), 0<2+2*v+v^2 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<2+2*0+0^2))
    filter_upwards [aa,qq] with v hv hqv
    norm_num [Rubi.S1_2_1_2.listRule62_nondegenerate,Defined,eval,Interp.real,env,i2,i3,im,io]
    exact ⟨⟨hv.le,hqv.le⟩,(Real.sqrt_pos.mpr hv).ne',(Real.sqrt_pos.mpr hqv).ne'⟩

theorem rubi1212r63Nondeg_real_admissible : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S1_2_1_2.listRule63_nondegenerate env 0 := by
  let env : String → ℝ := fun s => if s="a" ∨ s="b" then 2 else if s="m" ∨ s="p" then -1 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [Rubi.S1_2_1_2.listRule63_nondegenerate,Cond.Holds,Defined,eval,Interp.real,env,i2,i3,im,io])
  · have ha : ∀ᶠ v in 𝓝 (0:ℝ), 1+v ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℝ) ≠ 0)
    have hq : ∀ᶠ v in 𝓝 (0:ℝ), 2+2*v+v^2 ≠ 0 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually_ne (by norm_num : 2+2*(0:ℝ)+0^2≠0)
    have aa : ∀ᶠ v in 𝓝 (0:ℝ), 0<1+v := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    have qq : ∀ᶠ v in 𝓝 (0:ℝ), 0<2+2*v+v^2 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<2+2*0+0^2))
    filter_upwards [aa,qq] with v hv hqv
    norm_num [Rubi.S1_2_1_2.listRule63_nondegenerate,Defined,eval,Interp.real,env,i2,i3,im,io]
    exact ⟨hv.le,hqv.le,(Real.sqrt_pos.mpr hqv).ne'⟩

theorem rubi1212r67Nondeg_real_admissible : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S1_2_1_2.listRule67_nondegenerate env 0 := by
  let env : String → ℝ := fun s => if s="a" ∨ s="b" then 2 else if s="m" ∨ s="p" then -1 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [Rubi.S1_2_1_2.listRule67_nondegenerate,Cond.Holds,Defined,eval,Interp.real,env,i2,i3,im,io])
  · have ha : ∀ᶠ v in 𝓝 (0:ℝ), 1+v ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℝ) ≠ 0)
    have hq : ∀ᶠ v in 𝓝 (0:ℝ), 2+2*v+v^2 ≠ 0 := (show Continuous (fun v : ℝ => 2+2*v+v^2) by fun_prop).continuousAt.eventually_ne (by norm_num : 2+2*(0:ℝ)+0^2≠0)
    filter_upwards [ha,hq] with v hv hqv
    verifyPoint (norm_num [Rubi.S1_2_1_2.listRule67_nondegenerate,Defined,eval,Interp.real,env,i2,i3,im,io])

theorem rubi1212r67Nondeg_complex_admissible : ∃ env : String → ℂ, finalAlgWitness_Admits Interp.complex Rubi.S1_2_1_2.listRule67_nondegenerate env 0 := by
  let env : String → ℂ := fun s => if s="a" ∨ s="b" then 2 else if s="m" ∨ s="p" then -1 else 1
  have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℂ) = some 3 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [Rubi.S1_2_1_2.listRule67_nondegenerate,Cond.Holds,Defined,eval,Interp.complex,env,i2,i3,im,io])
  · have ha : ∀ᶠ v in 𝓝 (0:ℂ), 1+v ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℂ) ≠ 0)
    have hq : ∀ᶠ v in 𝓝 (0:ℂ), 2+2*v+v^2 ≠ 0 := (show Continuous (fun v : ℂ => 2+2*v+v^2) by fun_prop).continuousAt.eventually_ne (by norm_num : 2+2*(0:ℂ)+0^2≠0)
    filter_upwards [ha,hq] with v hv hqv
    verifyPoint (norm_num [Rubi.S1_2_1_2.listRule67_nondegenerate,Defined,eval,Interp.complex,env,i2,i3,im,io])

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.2 #39** with `e (p + 1) (b² - 4 a c) ≠ 0`, `m > 0` and `p < -1`: the derivative identity is `2 (b + 2 c x) (p + 1)` times the converted condition. -/
theorem rubi1212r39Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" Rubi.S1_2_1_2.listRule39_nondegenerate_superseded.conditions Rubi.S1_2_1_2.listRule39_nondegenerate_superseded.body Rubi.S1_2_1_2.listRule39_nondegenerate_superseded.result Rubi.S1_2_1_2.listRule39_nondegenerate_superseded.integrals := by
  intro env hc t hF
  have hW1 : (env "e" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [Rubi.S1_2_1_2.listRule39_nondegenerate_superseded])
    simpa [Cond.Holds, Defined, eval, toInt_two] using h
  have hW2 : ((env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [Rubi.S1_2_1_2.listRule39_nondegenerate_superseded])
    simpa [Cond.Holds, Defined, eval, toInt_two] using h
  have hcnd : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Rubi.S1_2_1_2.listRule39_nondegenerate_superseded])
    simp [Cond.Holds, Defined, eval, toInt_two] at h
    linear_combination h
  have hg_m := hc (.gt (.var "m") (.int 0)) (by simp [Rubi.S1_2_1_2.listRule39_nondegenerate_superseded])
  have hg_p := hc (.gt (.int (-1)) (.var "p")) (by simp [Rubi.S1_2_1_2.listRule39_nondegenerate_superseded])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [Rubi.S1_2_1_2.listRule39_nondegenerate_superseded, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [Rubi.S1_2_1_2.listRule39_nondegenerate_superseded, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hgt_m : 0 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg_m
    rw [hm] at hg_m
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_m
    exact_mod_cast (hlt _ _).1 h'
  have hgt_p : q < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg_p
    rw [hp] at hg_p
    have h' : I.lt ((q : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_p
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) Rubi.S1_2_1_2.listRule39_nondegenerate_superseded.body → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0 := by
    intro w h
    simp [Rubi.S1_2_1_2.listRule39_nondegenerate_superseded, Defined, eval, hkm, hkp, toInt_two] at h
    exact h.2 (by omega)
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [Rubi.S1_2_1_2.listRule39_nondegenerate_superseded, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2, toInt_two]
    first | exact ⟨fun h' => absurd h' (by omega), fun _ => h⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
    simp [Rubi.S1_2_1_2.listRule39_nondegenerate_superseded, Defined, eval, recEnv, hkm, e2, toInt_two, toInt_neg_one]
    exact ⟨⟨⟨fun h' => absurd h' (by omega), fun _ => h⟩, hW1'.1, by simpa using hW1'.2⟩, hW2'.1, by simpa using hW2'.2⟩
  · simp only [Rubi.S1_2_1_2.listRule39_nondegenerate_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 1) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2, toInt_two]
    have hEF : eval I (Function.update env "x" t) Rubi.S1_2_1_2.listRule39_nondegenerate_superseded.body = (env "d" + env "e" * t) ^ k * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [Rubi.S1_2_1_2.listRule39_nondegenerate_superseded, eval, hkm, hkp, toInt_two]
    set u1 := (env "e" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹ with hu1_def
    set u2 := ((env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹ with hu2_def
    have hU1 : (env "e" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : ((env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (recEnv env (Rubi.S1_2_1_2.listRule39_nondegenerate_superseded.integrals.map (·.1)) Φ "x" w) Rubi.S1_2_1_2.listRule39_nondegenerate_superseded.result) =
        fun w => (2 * env "c" * env "d" + -1 * env "b" * env "e") * (env "d" + env "e" * w) ^ k * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * u1 + -1 * (2 * env "c" * env "d" + -1 * env "b" * env "e") * (env "m" + 2 * env "p" + 2) * u2 * Φ "I1" w := by
      funext w
      simp [Rubi.S1_2_1_2.listRule39_nondegenerate_superseded, eval, recEnv, hkm, e2, toInt_two, toInt_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hA1 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := Or.inl ht
    have hA0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := Or.inl ht
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring) | ring | (funext w; simp only [id]) | (funext w; ring)
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    refine ((((((HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hlin).const_mul (2 * env "c" * env "d" + -1 * env "b" * env "e")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hin)).mul_const u1)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hZ1 : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) := by
      rw [← zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hZ1, zpow_add_one_of _ _ hA0]
    generalize (env "d" + env "e" * t) ^ (k - 1) = Z
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Y
    clear_value u1 u2
    simp only [hm, hp] at hU1 hU2 ⊢
    push_cast
    linear_combination (Z * Y) * ((u1 * 2 * (env "b" + 2 * env "c" * t) * ((q : 𝕜) + 1)) * hcnd +
      ((env "d" + env "e" * t) - (-1 * (2 * env "c" * env "d" + -1 * env "b" * env "e") * ((k : 𝕜) + 2 * (q : 𝕜) + 2)) * (env "a" + env "b" * t + env "c" * t ^ 2) * u2) * hU1 + ((-1 * (2 * env "c" * env "d" + -1 * env "b" * env "e") * ((k : 𝕜) + 2 * (q : 𝕜) + 2)) * (env "a" + env "b" * t + env "c" * t ^ 2) * u1 * env "e") * hU2)

theorem rubi1212r39Nondeg_real : Rubi.S1_2_1_2.listRule39_nondegenerate_superseded.Holds .real :=
  rubi1212r39Nondeg_holds Interp.real Interp.real_lt_rat

theorem rubi1212r39Nondeg_complex : Rubi.S1_2_1_2.listRule39_nondegenerate_superseded.Holds .complex :=
  rubi1212r39Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable [CharZero 𝕜]

theorem rubi1235r3Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" Rubi.S1_2_3_5.rule3_nondegenerate.conditions Rubi.S1_2_3_5.rule3_nondegenerate.body Rubi.S1_2_3_5.rule3_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.S1_2_3_5.rule3_nondegenerate.conditions[0]!) (by simp [Rubi.S1_2_3_5.rule3_nondegenerate])
  simp [Rubi.S1_2_3_5.rule3_nondegenerate, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule3_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule3_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have coef1 := hcs (Rubi.S1_2_3_5.rule3_nondegenerate.conditions[1]!) (by simp [Rubi.S1_2_3_5.rule3_nondegenerate])
  simp [Rubi.S1_2_3_5.rule3_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.S1_2_3_5.rule3_nondegenerate.conditions[2]!) (by simp [Rubi.S1_2_3_5.rule3_nondegenerate])
  simp [Rubi.S1_2_3_5.rule3_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.S1_2_3_5.rule3_nondegenerate.conditions[3]!) (by simp [Rubi.S1_2_3_5.rule3_nondegenerate])
  simp [Rubi.S1_2_3_5.rule3_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "d"
  let B := 0
  let D := env "a"
  let T := fun y : 𝕜 => env "d"+(0)*y+(env "f")*y^2+(0)*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.S1_2_3_5.rule3_nondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_sq] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.S1_2_3_5.rule3_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (env "d" * (env "b"*y + 2*env "c"*y^2))*coef1 - y^2*coef2)
    norm_num [Rubi.S1_2_3_5.rule3_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_sq]
    simp [A,B,D,T] at hp'
    convert hp' using 1
    funext w
    ring

theorem rubi1235r6Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" Rubi.S1_2_3_5.rule5_nondegenerate.conditions Rubi.S1_2_3_5.rule5_nondegenerate.body Rubi.S1_2_3_5.rule5_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.S1_2_3_5.rule5_nondegenerate.conditions[0]!) (by simp [Rubi.S1_2_3_5.rule5_nondegenerate])
  simp [Rubi.S1_2_3_5.rule5_nondegenerate, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.S1_2_3_5.rule5_nondegenerate.conditions[1]!) (by simp [Rubi.S1_2_3_5.rule5_nondegenerate])
  simp [Rubi.S1_2_3_5.rule5_nondegenerate, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule5_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule5_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (Rubi.S1_2_3_5.rule5_nondegenerate.conditions[3]!) (by simp [Rubi.S1_2_3_5.rule5_nondegenerate])
  simp [Rubi.S1_2_3_5.rule5_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.S1_2_3_5.rule5_nondegenerate.conditions[4]!) (by simp [Rubi.S1_2_3_5.rule5_nondegenerate])
  simp [Rubi.S1_2_3_5.rule5_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.S1_2_3_5.rule5_nondegenerate.conditions[5]!) (by simp [Rubi.S1_2_3_5.rule5_nondegenerate])
  simp [Rubi.S1_2_3_5.rule5_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(env "e")-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(env "e")*y+(env "f")*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.S1_2_3_5.rule5_nondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_sq, hn3, h3n, zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.S1_2_3_5.rule5_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 - y^2*coef2)
    norm_num [Rubi.S1_2_3_5.rule5_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_sq, hn3, h3n, zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi1235r7Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" Rubi.S1_2_3_5.rule6_nondegenerate.conditions Rubi.S1_2_3_5.rule6_nondegenerate.body Rubi.S1_2_3_5.rule6_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.S1_2_3_5.rule6_nondegenerate.conditions[0]!) (by simp [Rubi.S1_2_3_5.rule6_nondegenerate])
  simp [Rubi.S1_2_3_5.rule6_nondegenerate, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.S1_2_3_5.rule6_nondegenerate.conditions[1]!) (by simp [Rubi.S1_2_3_5.rule6_nondegenerate])
  simp [Rubi.S1_2_3_5.rule6_nondegenerate, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule6_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule6_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (Rubi.S1_2_3_5.rule6_nondegenerate.conditions[3]!) (by simp [Rubi.S1_2_3_5.rule6_nondegenerate])
  simp [Rubi.S1_2_3_5.rule6_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.S1_2_3_5.rule6_nondegenerate.conditions[4]!) (by simp [Rubi.S1_2_3_5.rule6_nondegenerate])
  simp [Rubi.S1_2_3_5.rule6_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.S1_2_3_5.rule6_nondegenerate.conditions[5]!) (by simp [Rubi.S1_2_3_5.rule6_nondegenerate])
  simp [Rubi.S1_2_3_5.rule6_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(0)-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(0)*y+(env "f")*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.S1_2_3_5.rule6_nondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_sq, hn3, h3n, zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.S1_2_3_5.rule6_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 - y^2*coef2)
    norm_num [Rubi.S1_2_3_5.rule6_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_sq, hn3, h3n, zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi1235r8Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" Rubi.S1_2_3_5.rule7_nondegenerate.conditions Rubi.S1_2_3_5.rule7_nondegenerate.body Rubi.S1_2_3_5.rule7_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.S1_2_3_5.rule7_nondegenerate.conditions[0]!) (by simp [Rubi.S1_2_3_5.rule7_nondegenerate])
  simp [Rubi.S1_2_3_5.rule7_nondegenerate, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.S1_2_3_5.rule7_nondegenerate.conditions[1]!) (by simp [Rubi.S1_2_3_5.rule7_nondegenerate])
  simp [Rubi.S1_2_3_5.rule7_nondegenerate, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule7_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule7_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (Rubi.S1_2_3_5.rule7_nondegenerate.conditions[3]!) (by simp [Rubi.S1_2_3_5.rule7_nondegenerate])
  simp [Rubi.S1_2_3_5.rule7_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.S1_2_3_5.rule7_nondegenerate.conditions[4]!) (by simp [Rubi.S1_2_3_5.rule7_nondegenerate])
  simp [Rubi.S1_2_3_5.rule7_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.S1_2_3_5.rule7_nondegenerate.conditions[5]!) (by simp [Rubi.S1_2_3_5.rule7_nondegenerate])
  simp [Rubi.S1_2_3_5.rule7_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(env "e")-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(env "e")*y+(0)*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.S1_2_3_5.rule7_nondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_sq, hn3, h3n, zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.S1_2_3_5.rule7_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 + y^2*coef2)
    norm_num [Rubi.S1_2_3_5.rule7_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_sq, hn3, h3n, zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi1235r9Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" Rubi.S1_2_3_5.rule8_nondegenerate.conditions Rubi.S1_2_3_5.rule8_nondegenerate.body Rubi.S1_2_3_5.rule8_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.S1_2_3_5.rule8_nondegenerate.conditions[0]!) (by simp [Rubi.S1_2_3_5.rule8_nondegenerate])
  simp [Rubi.S1_2_3_5.rule8_nondegenerate, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.S1_2_3_5.rule8_nondegenerate.conditions[1]!) (by simp [Rubi.S1_2_3_5.rule8_nondegenerate])
  simp [Rubi.S1_2_3_5.rule8_nondegenerate, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule8_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.S1_2_3_5.rule8_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (Rubi.S1_2_3_5.rule8_nondegenerate.conditions[3]!) (by simp [Rubi.S1_2_3_5.rule8_nondegenerate])
  simp [Rubi.S1_2_3_5.rule8_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.S1_2_3_5.rule8_nondegenerate.conditions[4]!) (by simp [Rubi.S1_2_3_5.rule8_nondegenerate])
  simp [Rubi.S1_2_3_5.rule8_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.S1_2_3_5.rule8_nondegenerate.conditions[5]!) (by simp [Rubi.S1_2_3_5.rule8_nondegenerate])
  simp [Rubi.S1_2_3_5.rule8_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(0)-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(0)*y+(0)*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.S1_2_3_5.rule8_nondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_sq, hn3, h3n, zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.S1_2_3_5.rule8_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 + y^2*coef2)
    norm_num [Rubi.S1_2_3_5.rule8_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_sq, hn3, h3n, zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi1235r3Nondeg_real : Rubi.S1_2_3_5.rule3_nondegenerate.Holds .real := rubi1235r3Nondeg_holds .real

theorem rubi1235r3Nondeg_complex : Rubi.S1_2_3_5.rule3_nondegenerate.Holds .complex := rubi1235r3Nondeg_holds .complex

theorem rubi1235r6Nondeg_real : Rubi.S1_2_3_5.rule5_nondegenerate.Holds .real := rubi1235r6Nondeg_holds .real

theorem rubi1235r6Nondeg_complex : Rubi.S1_2_3_5.rule5_nondegenerate.Holds .complex := rubi1235r6Nondeg_holds .complex

theorem rubi1235r7Nondeg_real : Rubi.S1_2_3_5.rule6_nondegenerate.Holds .real := rubi1235r7Nondeg_holds .real

theorem rubi1235r7Nondeg_complex : Rubi.S1_2_3_5.rule6_nondegenerate.Holds .complex := rubi1235r7Nondeg_holds .complex

theorem rubi1235r8Nondeg_real : Rubi.S1_2_3_5.rule7_nondegenerate.Holds .real := rubi1235r8Nondeg_holds .real

theorem rubi1235r8Nondeg_complex : Rubi.S1_2_3_5.rule7_nondegenerate.Holds .complex := rubi1235r8Nondeg_holds .complex

theorem rubi1235r9Nondeg_real : Rubi.S1_2_3_5.rule8_nondegenerate.Holds .real := rubi1235r9Nondeg_holds .real

theorem rubi1235r9Nondeg_complex : Rubi.S1_2_3_5.rule8_nondegenerate.Holds .complex := rubi1235r9Nondeg_holds .complex

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one

theorem rubi1214r74Nondeg_real : Rubi.S1_2_1_4List.listRule74_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_4List.listRule74_nondegenerate.conditions Rubi.S1_2_1_4List.listRule74_nondegenerate.body Rubi.S1_2_1_4List.listRule74_nondegenerate.result Rubi.S1_2_1_4List.listRule74_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((Rubi.S1_2_1_4List.listRule74_nondegenerate.integrals[0]!).2) ((Rubi.S1_2_1_4List.listRule74_nondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule74_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule74_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule74_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc2
  have hc3 := hcs (.ne (.pow (.var "e") (.int 2)) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule74_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc3
  have h0 := hF.self_of_nhds
  simp [Rubi.S1_2_1_4List.listRule74_nondegenerate, Defined, eval, Interp.real] at h0
  have hp : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by
    apply quadratic_radicand_pos (by convert hc1 using 1; ring)
    filter_upwards [hF] with x hx
    simp [Rubi.S1_2_1_4List.listRule74_nondegenerate, Defined, eval, Interp.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  have hp2 : 0 < env "f" + env "g" * t := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_4List.listRule74_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals try solve | tauto | grind (splits := 0) (ematch := 0)
  generalize Real.sqrt (env "a" + env "b" * t + env "c" * t ^ 2) = S at *
  field_simp [*]
  have hn : t * env "e" + env "d" ≠ 0 := by
    simpa [add_comm, mul_comm] using (show env "d" + env "e" * t ≠ 0 by assumption)
  ring_nf
  simp only [hs]
  field_simp [hn]
  ring

theorem rubi1214r90Nondeg_real : Rubi.S1_2_1_4List.listRule90_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_4List.listRule90_nondegenerate.conditions Rubi.S1_2_1_4List.listRule90_nondegenerate.body Rubi.S1_2_1_4List.listRule90_nondegenerate.result Rubi.S1_2_1_4List.listRule90_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((Rubi.S1_2_1_4List.listRule90_nondegenerate.integrals[0]!).2) ((Rubi.S1_2_1_4List.listRule90_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.pow (.var "e") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule90_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule90_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule90_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc2
  have hc3 := hcs (.ne (.var "e") (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule90_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc3
  have h0 := hF.self_of_nhds
  simp [Rubi.S1_2_1_4List.listRule90_nondegenerate, Defined, eval, Interp.real] at h0
  have hp : 0 < env "f" + env "g" * t := by
    apply affine_radicand_pos (d := env "d") (e := env "e") (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [Rubi.S1_2_1_4List.listRule90_nondegenerate, Defined, eval, Interp.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  have hp2 : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_4List.listRule90_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem rubi1214r91Nondeg_real : Rubi.S1_2_1_4List.listRule91_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_4List.listRule91_nondegenerate.conditions Rubi.S1_2_1_4List.listRule91_nondegenerate.body Rubi.S1_2_1_4List.listRule91_nondegenerate.result Rubi.S1_2_1_4List.listRule91_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((Rubi.S1_2_1_4List.listRule91_nondegenerate.integrals[0]!).2) ((Rubi.S1_2_1_4List.listRule91_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.pow (.var "e") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule91_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule91_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.var "e") (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule91_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [Rubi.S1_2_1_4List.listRule91_nondegenerate, Defined, eval, Interp.real] at h0
  have hp : 0 < env "f" + env "g" * t := by
    apply affine_radicand_pos (d := env "d") (e := env "e") (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [Rubi.S1_2_1_4List.listRule91_nondegenerate, Defined, eval, Interp.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  have hp2 : 0 < env "a" + env "c"*t^2 := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_4List.listRule91_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem rubi1215r16Nondeg_real : Rubi.S1_2_1_4.rule33_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_4.rule33_nondegenerate.conditions Rubi.S1_2_1_4.rule33_nondegenerate.body Rubi.S1_2_1_4.rule33_nondegenerate.result Rubi.S1_2_1_4.rule33_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((Rubi.S1_2_1_4.rule33_nondegenerate.integrals[0]!).2) ((Rubi.S1_2_1_4.rule33_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "f") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_4.rule33_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Rubi.S1_2_1_4.rule33_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.var "f") (.int 0)) (by simp [Rubi.S1_2_1_4.rule33_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [Rubi.S1_2_1_4.rule33_nondegenerate, Defined, eval, Interp.real] at h0
  have hp : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by
    apply quadratic_radicand_pos (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [Rubi.S1_2_1_4.rule33_nondegenerate, Defined, eval, Interp.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_4.rule33_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem rubi1215r17Nondeg_real : Rubi.S1_2_1_4.rule34_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_4.rule34_nondegenerate.conditions Rubi.S1_2_1_4.rule34_nondegenerate.body Rubi.S1_2_1_4.rule34_nondegenerate.result Rubi.S1_2_1_4.rule34_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((Rubi.S1_2_1_4.rule34_nondegenerate.integrals[0]!).2) ((Rubi.S1_2_1_4.rule34_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "f") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_4.rule34_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc1 := hcs (.ne (.var "f") (.int 0)) (by simp [Rubi.S1_2_1_4.rule34_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc1
  have h0 := hF.self_of_nhds
  simp [Rubi.S1_2_1_4.rule34_nondegenerate, Defined, eval, Interp.real] at h0
  have hp : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by
    apply quadratic_radicand_pos (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [Rubi.S1_2_1_4.rule34_nondegenerate, Defined, eval, Interp.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_4.rule34_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem rubi1217r27Nondeg_real : Rubi.S1_2_1_7List.listRule27_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_7List.listRule27_nondegenerate.conditions Rubi.S1_2_1_7List.listRule27_nondegenerate.body Rubi.S1_2_1_7List.listRule27_nondegenerate.result Rubi.S1_2_1_7List.listRule27_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((Rubi.S1_2_1_7List.listRule27_nondegenerate.integrals[0]!).2) ((Rubi.S1_2_1_7List.listRule27_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_7List.listRule27_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Rubi.S1_2_1_7List.listRule27_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [Rubi.S1_2_1_7List.listRule27_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [Rubi.S1_2_1_7List.listRule27_nondegenerate, Defined, eval, Interp.real] at h0
  repeat' casesm* _ ∧ _
  have hp2 : 0 < env "d" + env "e" * t + env "f" * t^2 := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_7List.listRule27_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem rubi1217r28Nondeg_real : Rubi.S1_2_1_7List.listRule28_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_7List.listRule28_nondegenerate.conditions Rubi.S1_2_1_7List.listRule28_nondegenerate.body Rubi.S1_2_1_7List.listRule28_nondegenerate.result Rubi.S1_2_1_7List.listRule28_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((Rubi.S1_2_1_7List.listRule28_nondegenerate.integrals[0]!).2) ((Rubi.S1_2_1_7List.listRule28_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_7List.listRule28_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Rubi.S1_2_1_7List.listRule28_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [Rubi.S1_2_1_7List.listRule28_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [Rubi.S1_2_1_7List.listRule28_nondegenerate, Defined, eval, Interp.real] at h0
  repeat' casesm* _ ∧ _
  have hp2 : 0 < env "d" + env "e" * t + env "f" * t^2 := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_7List.listRule28_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1212c1_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_2.rule1 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_2.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_2.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_2_1_2.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1212c1_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_2.rule1 := r1212c1_sample _

theorem r1212c1_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_2.rule1 := r1212c1_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1212c1Nondeg_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_2.rule1_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_2.rule1_nondegenerate,Rubi.S1_2_1_2.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_2.rule1_nondegenerate,Rubi.S1_2_1_2.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_2_1_2.rule1_nondegenerate,Rubi.S1_2_1_2.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1212c1Nondeg_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_2.rule1_nondegenerate := r1212c1Nondeg_sample _

theorem r1212c1Nondeg_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_2.rule1_nondegenerate := r1212c1Nondeg_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1213c4_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_3.rule4 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_3.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_3.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_2_1_3.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1213c4_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule4 := r1213c4_sample _

theorem r1213c4_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_3.rule4 := r1213c4_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1213c4Nondeg_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_3.rule4_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_3.rule4_nondegenerate,Rubi.S1_2_1_3.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_3.rule4_nondegenerate,Rubi.S1_2_1_3.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_2_1_3.rule4_nondegenerate,Rubi.S1_2_1_3.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1213c4Nondeg_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule4_nondegenerate := r1213c4Nondeg_sample _

theorem r1213c4Nondeg_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_3.rule4_nondegenerate := r1213c4Nondeg_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1214c1_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_4.rule1 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_4.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_4.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_2_1_4.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1214c1_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_4.rule1 := r1214c1_sample _

theorem r1214c1_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_4.rule1 := r1214c1_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1214c1Nondeg_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_4.rule1_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_4.rule1_nondegenerate,Rubi.S1_2_1_4.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_4.rule1_nondegenerate,Rubi.S1_2_1_4.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_2_1_4.rule1_nondegenerate,Rubi.S1_2_1_4.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1214c1Nondeg_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_4.rule1_nondegenerate := r1214c1Nondeg_sample _

theorem r1214c1Nondeg_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_4.rule1_nondegenerate := r1214c1Nondeg_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1215c3_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_5.rule3 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_5.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_5.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_2_1_5.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1215c3_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_5.rule3 := r1215c3_sample _

theorem r1215c3_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_5.rule3 := r1215c3_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1215c3Nondeg_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_5.rule3_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_5.rule3_nondegenerate,Rubi.S1_2_1_5.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_5.rule3_nondegenerate,Rubi.S1_2_1_5.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_2_1_5.rule3_nondegenerate,Rubi.S1_2_1_5.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1215c3Nondeg_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_5.rule3_nondegenerate := r1215c3Nondeg_sample _

theorem r1215c3Nondeg_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_5.rule3_nondegenerate := r1215c3Nondeg_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1215c4_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_5.rule4 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_5.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_5.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_2_1_5.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1215c4_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_5.rule4 := r1215c4_sample _

theorem r1215c4_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_5.rule4 := r1215c4_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1215c4Nondeg_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_5.rule4_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_5.rule4_nondegenerate,Rubi.S1_2_1_5.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_5.rule4_nondegenerate,Rubi.S1_2_1_5.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_2_1_5.rule4_nondegenerate,Rubi.S1_2_1_5.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1215c4Nondeg_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_5.rule4_nondegenerate := r1215c4Nondeg_sample _

theorem r1215c4Nondeg_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_5.rule4_nondegenerate := r1215c4Nondeg_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1233c64_sample  : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_3_3.rule64 := by
  let sample := fun s:String => if s="e1" ∨ s="e2" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_3_3.rule64,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_3_3.rule64,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_2_3_3.rule64,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1233c64_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_3_3.rule64 := r1233c64_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1234c115_sample  : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_3_4.rule115 := by
  let sample := fun s:String => if s="e1" ∨ s="e2" ∨ s="m" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_3_4.rule115,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_3_4.rule115,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_2_3_4.rule115,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1234c115_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_3_4.rule115 := r1234c115_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1213c2_sample  : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule2 := by
  let sample := fun s:String => if s="m" ∨ s="n" ∨ s="p" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_3.rule2,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_1_3.rule2,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_2_1_3.rule2,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1213c2_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule2 := r1213c2_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1213c66_sample  : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule66 := by
  let sample := fun s:String => if s="c" then -1 else if s="a" then 3 else if s="b" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_3.rule66,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_1_3.rule66,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_2_1_3.rule66,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1213c66_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule66 := r1213c66_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem r1224c95_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_4.rule95 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_2_2_4.rule95,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_2_2_4.rule95,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.S1_2_2_4.rule95,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem r1224c95_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_4.rule95 := r1224c95_sample

theorem r1224c95Nondeg_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_4.rule95_nondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_2_2_4.rule95_nondegenerate,Rubi.S1_2_2_4.rule95,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_2_2_4.rule95_nondegenerate,Rubi.S1_2_2_4.rule95,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.S1_2_2_4.rule95_nondegenerate,Rubi.S1_2_2_4.rule95,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem r1224c95Nondeg_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_4.rule95_nondegenerate := r1224c95Nondeg_sample

theorem r1224c95_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_2_2_4.rule95.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_2_2_4.rule95,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1223c62_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_3.rule62 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_3.rule62,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_3.rule62,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_2_2_3.rule62,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1223c62_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_3.rule62 := r1223c62_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1223c62Nondeg_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_3.rule62_nondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_3.rule62_nondegenerate,Rubi.S1_2_2_3.rule62,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_3.rule62_nondegenerate,Rubi.S1_2_2_3.rule62,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_2_2_3.rule62_nondegenerate,Rubi.S1_2_2_3.rule62,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1223c62Nondeg_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_3.rule62_nondegenerate := r1223c62Nondeg_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1223c63_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_3.rule63 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_3.rule63,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_3.rule63,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_2_2_3.rule63,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1223c63_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_3.rule63 := r1223c63_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1211c1_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_2_1_1.rule1 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_1.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_1.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_2_1_1.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1211c1_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_1.rule1 := r1211c1_sample _

theorem r1211c1_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_1.rule1 := r1211c1_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1211c1Nondeg_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_2_1_1.rule1_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_1.rule1_nondegenerate,Rubi.S1_2_1_1.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_1.rule1_nondegenerate,Rubi.S1_2_1_1.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_2_1_1.rule1_nondegenerate,Rubi.S1_2_1_1.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1211c1Nondeg_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_1.rule1_nondegenerate := r1211c1Nondeg_sample _

theorem r1211c1Nondeg_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_1.rule1_nondegenerate := r1211c1Nondeg_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1221c3_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_2_2_1.rule3 := by
  let sample := fun s:String => if s="b" then 2 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_1.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_2_1.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_2_2_1.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1221c3_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule3 := r1221c3_sample _

theorem r1221c3_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_2_2_1.rule3 := r1221c3_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1221c3Nondeg_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_2_2_1.rule3_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_1.rule3_nondegenerate,Rubi.S1_2_2_1.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_2_1.rule3_nondegenerate,Rubi.S1_2_2_1.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_2_2_1.rule3_nondegenerate,Rubi.S1_2_2_1.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1221c3Nondeg_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule3_nondegenerate := r1221c3Nondeg_sample _

theorem r1221c3Nondeg_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_2_2_1.rule3_nondegenerate := r1221c3Nondeg_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1221c9_sample  : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule9 := by
  let sample := fun s:String => if s="c" ∨ s="p" then -1 else if s="a" then 4 else if s="d" then 2 else if s="e" then 1 else if s="n" ∨ s="n2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_1.rule9,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_1.rule9,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_2_2_1.rule9,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1221c9_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule9 := r1221c9_sample

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1221c10_necessary (env : String → ℝ)
    (src : Defined Interp.real env Rubi.S1_2_2_1.rule10.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [Rubi.S1_2_2_1.rule10,Interp.real,Defined,eval,im] at src
  grind

theorem r1221c11_necessary (env : String → ℝ)
    (src : Defined Interp.real env Rubi.S1_2_2_1.rule11.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [Rubi.S1_2_2_1.rule11,Interp.real,Defined,eval,im] at src
  grind

theorem r1213c35_necessary (env : String → ℝ)
    (src : Defined Interp.real env Rubi.S1_2_1_3.rule35.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [Rubi.S1_2_1_3.rule35,Interp.real,Defined,eval,im] at src
  grind

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
variable {K : Type} [NontriviallyNormedField K]
open Filter Topology

theorem r1221c10Nondeg_varying : Varying Rubi.S1_2_2_1.rule10_nondegenerate := varying Rubi.S1_2_2_1.rule10_nondegenerate Rubi.S1_2_2_1.r1221c10Nondeg_weighted

theorem r1221c11Nondeg_varying : Varying Rubi.S1_2_2_1.rule11_nondegenerate := varying Rubi.S1_2_2_1.rule11_nondegenerate Rubi.S1_2_2_1.r1221c11Nondeg_weighted

theorem r1213c35Nondeg_varying : Varying Rubi.S1_2_1_3.rule35_nondegenerate := varying Rubi.S1_2_1_3.rule35_nondegenerate Rubi.S1_2_1_3.r1213c35Nondeg_weighted

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1221c10_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule10 := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1221c10Nondeg_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule10_nondegenerate := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_1.rule10_nondegenerate,Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_1.rule10_nondegenerate,Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.S1_2_2_1.rule10_nondegenerate,Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1221c10_without_e : ¬ Rubi.S1_2_2_1.rule10.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="e" then 0 else if s="c" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · refine ⟨Rubi.S1_2_2_1.rule10.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1221c11_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule11 := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1221c11Nondeg_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule11_nondegenerate := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_1.rule11_nondegenerate,Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_1.rule11_nondegenerate,Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.S1_2_2_1.rule11_nondegenerate,Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1221c11_without_e : ¬ Rubi.S1_2_2_1.rule11.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="e" then 0 else if s="c" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · refine ⟨Rubi.S1_2_2_1.rule11.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1213c35_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule35 := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]; positivity
  · projectNum [Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1213c35Nondeg_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule35_nondegenerate := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_3.rule35_nondegenerate,Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_1_3.rule35_nondegenerate,Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]; positivity
  · projectNum [Rubi.S1_2_1_3.rule35_nondegenerate,Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1213c35_without_e : ¬ Rubi.S1_2_1_3.rule35.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="e" then 0 else if s="c" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · refine ⟨Rubi.S1_2_1_3.rule35.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two_add_neg_one

set_option maxHeartbeats 1800000 in
theorem rubi1213r32Nondeg_real : Rubi.S1_2_1_3List.listRule32_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_3List.listRule32_nondegenerate.conditions Rubi.S1_2_1_3List.listRule32_nondegenerate.body Rubi.S1_2_1_3List.listRule32_nondegenerate.result Rubi.S1_2_1_3List.listRule32_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (Rubi.S1_2_1_3List.listRule32_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    simp [Rubi.S1_2_1_3List.listRule32_nondegenerate, Defined, eval, Interp.real, hm] at ht
  have hmcast : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have ht := hF.self_of_nhds
    simp [Rubi.S1_2_1_3List.listRule32_nondegenerate, Defined, eval, Interp.real, hp] at ht
  have hpcast : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hp
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_3List.listRule32_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc1 := hcs (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Rubi.S1_2_1_3List.listRule32_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [Rubi.S1_2_1_3List.listRule32_nondegenerate])
  simp [Cond.Holds, Defined, eval, hmcast, hpcast] at hc2
  have hc4 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [Rubi.S1_2_1_3List.listRule32_nondegenerate])
  simp [Cond.Holds, Defined, eval, hmcast, hpcast] at hc4
  have hc5 := hcs (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [Rubi.S1_2_1_3List.listRule32_nondegenerate])
  simp [Cond.Holds, Defined, eval, hmcast, hpcast] at hc5
  have ht := hF.self_of_nhds
  simp [Rubi.S1_2_1_3List.listRule32_nondegenerate, Defined, eval, Interp.real, hmcast, hpcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_3List.listRule32_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hmcast, hpcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  have hPshift := real_zpow_add_one_of (x := env "a" + env "b" * t + env "c" * t^2) (m := kp) (by assumption)
  have hfactor : (env "e")^2 * (env "a" + env "b" * t + env "c" * t^2) = (env "d" + env "e" * t) * (env "e"*env "c"*t + env "e"*env "b" - env "c"*env "d") := by
    linear_combination hc1
  rw [hPshift]
  by_cases hx : env "d" + env "e" * t = 0
  · have hZ : env "a" + env "b" * t + env "c" * t^2 = 0 := by
      rw [hx, zero_mul] at hfactor
      rcases mul_eq_zero.mp hfactor with he | h
      · have : env "e" = 0 := by simpa using he
        contradiction
      · exact h
    by_cases hm0 : km = 0 <;> by_cases hp0 : kp = 0
    all_goals simp [hx, hZ, hm0, hp0, zero_zpow_eq]
    field_simp [*]
    ring1
  · rw [zpow_add₀ hx, zpow_neg_one]
    generalize (env "d" + env "e" * t) ^ km = P
    generalize (env "a" + env "b" * t + env "c" * t^2) ^ kp = Q
    field_simp (disch := first | positivity | assumption | grind (ematch := 0))
    grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two_add_neg_one

set_option maxHeartbeats 1800000 in
theorem rubi1214r70Nondeg_real : Rubi.S1_2_1_4List.listRule70_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_4List.listRule70_nondegenerate.conditions Rubi.S1_2_1_4List.listRule70_nondegenerate.body Rubi.S1_2_1_4List.listRule70_nondegenerate.result Rubi.S1_2_1_4List.listRule70_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5))) (.int (-1)))) (Rubi.S1_2_1_4List.listRule70_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    simp [Rubi.S1_2_1_4List.listRule70_nondegenerate, Defined, eval, Interp.real, hm] at ht
  have hmcast : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hm
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule70_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule70_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule70_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc2
  have hc4 := hcs (.ge (.var "m") (.int (-1))) (by simp [Rubi.S1_2_1_4List.listRule70_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hmcast] at hc4
  have hc5 := hcs (.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule70_nondegenerate])
  simp [Cond.Holds, Defined, eval, hmcast] at hc5
  have ht := hF.self_of_nhds
  simp [Rubi.S1_2_1_4List.listRule70_nondegenerate, Defined, eval, Interp.real, hmcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hP : 0 < env "f" + env "g"*t := by
    apply affine_radicand_pos (d := env "d") (e := env "e") (by convert hc0 using 1; ring)
    filter_upwards [hF] with w hw
    simp [Rubi.S1_2_1_4List.listRule70_nondegenerate, Defined, eval, Interp.real, hmcast, intValue?_eq] at hw
    tauto
  have hQ : 0 < env "a" + env "b"*t + env "c"*t^2 := by
    apply quadratic_radicand_pos (by convert hc1 using 1; ring)
    filter_upwards [hF] with w hw
    simp [Rubi.S1_2_1_4List.listRule70_nondegenerate, Defined, eval, Interp.real, hmcast, intValue?_eq] at hw
    tauto
  have hsP := Real.sq_sqrt hP.le
  have hsQ := Real.sq_sqrt hQ.le
  have hsPd := (Real.sqrt_pos.mpr hP).ne'
  have hsQd := (Real.sqrt_pos.mpr hQ).ne'
  have hkm : -1 ≤ km := by exact_mod_cast (show (-1 : ℝ) ≤ (km : ℝ) by grind)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_4List.listRule70_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hmcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  rw [real_zpow_add_one_of (x := env "d" + env "e" * t) (m := km) (by assumption)]
  generalize (env "d" + env "e" * t) ^ km = P
  generalize Real.sqrt (env "a" + env "b" * t + env "c" * t^2) = S at *
  generalize Real.sqrt (env "f"+env "g"*t) = T at *
  field_simp (disch := first | positivity | assumption | grind (ematch := 0))
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two_add_neg_one _root_.OSR.Toolkit.intValue_real_four_add_neg_one

set_option maxHeartbeats 1800000 in
theorem rubi1223r39Nondeg_real : Rubi.S1_2_2_3.listRule39_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_2_3.listRule39_nondegenerate.conditions Rubi.S1_2_2_3.listRule39_nondegenerate.body Rubi.S1_2_2_3.listRule39_nondegenerate.result Rubi.S1_2_2_3.listRule39_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (Rubi.S1_2_2_3.listRule39_nondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hq : intValue? (env "q") with _ | kq
  · have ht := hF.self_of_nhds
    simp [Rubi.S1_2_2_3.listRule39_nondegenerate, Defined, eval, Interp.real, hq] at ht
  have hqcast : env "q" = (kq : ℝ) := (intValue?_eq _ _).1 hq
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_2_3.listRule39_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc2 := hcs (.gt (.int (-1)) (.var "q")) (by simp [Rubi.S1_2_2_3.listRule39_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hqcast] at hc2
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)) (by simp [Rubi.S1_2_2_3.listRule39_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hqcast] at hc3
  have ht := hF.self_of_nhds
  simp [Rubi.S1_2_2_3.listRule39_nondegenerate, Defined, eval, Interp.real, hqcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hQ : 0 < env "a" + env "b" * t^2 + env "c" * t^4 := by grind
  have hsQ := Real.sq_sqrt hQ.le
  have hsN := (Real.sqrt_pos.mpr hQ).ne'
  have hkq : kq < -1 := by exact_mod_cast hc2
  have hX : env "d" + env "e"*t^2 ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_2_3.listRule39_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hqcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  rw [real_zpow_add_one_of (x := env "d" + env "e" * t^2) (m := kq) (by assumption)]
  generalize (env "d" + env "e" * t^2) ^ kq = P
  generalize Real.sqrt (env "a" + env "b" * t^2 + env "c" * t^4) = S at *
  field_simp (disch := first | positivity | assumption | grind (ematch := 0))
  ring_nf
  simp only [hsQ]
  ring1

set_option maxHeartbeats 1800000 in
theorem rubi1223r40Nondeg_real : Rubi.S1_2_2_3.listRule40_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_2_3.listRule40_nondegenerate.conditions Rubi.S1_2_2_3.listRule40_nondegenerate.body Rubi.S1_2_2_3.listRule40_nondegenerate.result Rubi.S1_2_2_3.listRule40_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (Rubi.S1_2_2_3.listRule40_nondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hq : intValue? (env "q") with _ | kq
  · have ht := hF.self_of_nhds
    simp [Rubi.S1_2_2_3.listRule40_nondegenerate, Defined, eval, Interp.real, hq] at ht
  have hqcast : env "q" = (kq : ℝ) := (intValue?_eq _ _).1 hq
  have hc1 := hcs (.gt (.int (-1)) (.var "q")) (by simp [Rubi.S1_2_2_3.listRule40_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hqcast] at hc1
  have hc2 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)) (by simp [Rubi.S1_2_2_3.listRule40_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hqcast] at hc2
  have ht := hF.self_of_nhds
  simp [Rubi.S1_2_2_3.listRule40_nondegenerate, Defined, eval, Interp.real, hqcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hQ : 0 < env "a" + env "c" * t^4 := by grind
  have hsQ := Real.sq_sqrt hQ.le
  have hsN := (Real.sqrt_pos.mpr hQ).ne'
  have hkq : kq < -1 := by exact_mod_cast hc1
  have hX : env "d" + env "e"*t^2 ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_2_3.listRule40_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hqcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  rw [real_zpow_add_one_of (x := env "d" + env "e" * t^2) (m := kq) (by assumption)]
  generalize (env "d" + env "e" * t^2) ^ kq = P
  generalize Real.sqrt (env "a" + env "c" * t^4) = S at *
  field_simp (disch := first | positivity | assumption | grind (ematch := 0))
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two_add_neg_one _root_.OSR.Toolkit.intValue_real_four_add_neg_one

set_option maxHeartbeats 1800000 in
theorem rubi1224r69Nondeg_real : Rubi.S1_2_2_4.rule99_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_2_4.rule99_nondegenerate.conditions Rubi.S1_2_2_4.rule99_nondegenerate.body Rubi.S1_2_2_4.rule99_nondegenerate.result Rubi.S1_2_2_4.rule99_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (Rubi.S1_2_2_4.rule99_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    simp [Rubi.S1_2_2_4.rule99_nondegenerate, Defined, eval, Interp.real, hm] at ht
  have hmcast : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hm
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_2_4.rule99_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc2 := hcs (.gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [Rubi.S1_2_2_4.rule99_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hmcast] at hc2
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [Rubi.S1_2_2_4.rule99_nondegenerate])
  simp [Cond.Holds, Defined, eval, hmcast] at hc3
  have ht := hF.self_of_nhds
  simp [Rubi.S1_2_2_4.rule99_nondegenerate, Defined, eval, Interp.real, hmcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hQ : 0 < env "a" + env "b" * t^2 + env "c" * t^4 := by grind
  have hsQ := Real.sq_sqrt hQ.le
  have hsN := (Real.sqrt_pos.mpr hQ).ne'
  have hkm : km < 0 := by exact_mod_cast (show (km : ℝ) < 0 by linarith)
  have htN : t ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_2_4.rule99_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hmcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  rw [real_zpow_add_one_of (x := t) (m := km) (by assumption)]
  rw [zpow_add₀ htN km 2, zpow_ofNat]
  generalize (t) ^ km = P
  generalize Real.sqrt (env "a" + env "b" * t^2 + env "c" * t^4) = S at *
  field_simp (disch := first | positivity | assumption | grind (ematch := 0))
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four_add_neg_one

set_option maxHeartbeats 1800000 in
theorem rubi1224r70Nondeg_real : Rubi.S1_2_2_4.rule100_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_2_4.rule100_nondegenerate.conditions Rubi.S1_2_2_4.rule100_nondegenerate.body Rubi.S1_2_2_4.rule100_nondegenerate.result Rubi.S1_2_2_4.rule100_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (Rubi.S1_2_2_4.rule100_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    simp [Rubi.S1_2_2_4.rule100_nondegenerate, Defined, eval, Interp.real, hm] at ht
  have hmcast : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hm
  have hc1 := hcs (.gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [Rubi.S1_2_2_4.rule100_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hmcast] at hc1
  have hc2 := hcs (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [Rubi.S1_2_2_4.rule100_nondegenerate])
  simp [Cond.Holds, Defined, eval, hmcast] at hc2
  have ht := hF.self_of_nhds
  simp [Rubi.S1_2_2_4.rule100_nondegenerate, Defined, eval, Interp.real, hmcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hQ : 0 < env "a" + env "c" * t^4 := by grind
  have hsQ := Real.sq_sqrt hQ.le
  have hsN := (Real.sqrt_pos.mpr hQ).ne'
  have hkm : km < 0 := by exact_mod_cast (show (km : ℝ) < 0 by linarith)
  have htN : t ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_2_4.rule100_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hmcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  rw [real_zpow_add_one_of (x := t) (m := km) (by assumption)]
  rw [zpow_add₀ htN km 2, zpow_ofNat]
  generalize (t) ^ km = P
  generalize Real.sqrt (env "a" + env "c" * t^4) = S at *
  field_simp (disch := first | positivity | assumption | grind (ematch := 0))
  grind (splits := 0)

end

end OSR.Toolkit
