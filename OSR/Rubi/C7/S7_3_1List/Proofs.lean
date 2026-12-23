module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_1.Lemmas
public import OSR.Rubi.C7.S7_3_1List.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.1List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_1List

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_3_1_r7 with non-degeneracy conditions (numerically checked) -/
def listRule7_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r7_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.eq (.var "p") (.int 1)) (.int (.var "m")),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18323
  description := "RUBI 7.3.1 #7"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:7" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#7"

/-- integration.rubi_7_3_1_r8 with non-degeneracy conditions (numerically checked) -/
def listRule8_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r8_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.eq (.var "p") (.int 1)) (.int (.var "m")),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18353
  description := "RUBI 7.3.1 #8"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:8" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#8"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem listRule168_real : listRule168.Holds .real := by
  show AntiderivRecHolds Interp.real "x" listRule168.conditions listRule168.body listRule168.result listRule168.integrals
  intro env hc t hF
  rcases hk : intValue? (env "n") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [listRule168, Defined, eval, Interp.real, hk] at h
  have h_n : env "n" = (k : ℝ) := (intValue?_eq _ _).1 hk
  have e2 : intValue? (2 * env "n") = some (2 * k) := (intValue?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hsq : ∀ w : ℝ, w ^ (2 * k) = (w ^ k) ^ 2 := fun w => by rw [mul_comm, zpow_mul]; norm_cast
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) listRule168.body → (k < 0 → w ≠ 0) ∧ -1 < (env "c" * w ^ k) ∧ (env "c" * w ^ k) < 1 := by
    intro w h
    simp [listRule168, Defined, eval, Interp.real, hk] at h
    first | exact h | tauto | (trace_state; sorry)
  have hDnz : ∀ w, -1 < (env "c" * w ^ k) → (env "c" * w ^ k) < 1 → (1 - (env "c" * w ^ k) ^ 2) ≠ 0 := by
    intro w h1 h2; nlinarith
  obtain ⟨hw0, hd1, hd2⟩ := hBody t hF.self_of_nhds
  have hor : t ≠ 0 ∨ 0 ≤ k := by
    by_cases h : k < 0
    · exact Or.inl (hw0 h)
    · exact Or.inr (by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule168, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [Defined, eval, Interp.real, hk, e2, i2, im1, hsq]
    have hA1 := hb.1
    have hA2 : 2 * k < 0 → ¬ w = 0 := fun h => hb.1 (by omega)
    have hDw : (1 - (env "c" * w ^ k) ^ 2) ≠ 0 := hDnz w hb.2.1 hb.2.2
    refine ⟨hA1, ?_⟩
    try refine ⟨⟨hA1, hA2⟩, ?_⟩
    try refine ⟨hA2, ?_⟩
    intro h0; apply hDw; linear_combination h0
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [listRule168, Defined, eval, recEnv, Interp.real, hk]
    first | done | tauto | (trace_state; sorry)
  · simp only [listRule168, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t ^ k * (1 - (env "c" * t ^ k) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hk, e2, i2, im1, hsq]
      first | ring1 | (left; ring1) | trivial | simp | (trace_state; sorry)
    have hfun : (fun w => eval Interp.real (recEnv env (listRule168.integrals.map (·.1)) Φ "x" w) listRule168.result) =
        fun w => w * Real.artanh (env "c" * w ^ k) + -1 * env "c" * env "n" * Φ "I1" w := by
      funext w; simp [listRule168, eval, recEnv, Interp.real, hk]
    have hEF : eval Interp.real (Function.update env "x" t) listRule168.body = Real.artanh (env "c" * t ^ k) := by
      simp [listRule168, eval, Interp.real, hk]
    rw [hfun, hEF]
    have hu : HasDerivAt (fun w => (env "c" * w ^ k)) (env "c" * ((k : ℝ) * t ^ (k - 1))) t := by
      simpa using (((hasDerivAt_zpow k t hor).const_mul (env "c")))
    have hA := (Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hu
    refine (((hasDerivAt_id t).mul hA).add (hΦ'.const_mul _)).congr_deriv ?_
    have tk := Toolkit.int_mul_zpow_pred t k
    rw [h_n]
    simp only [id, one_mul, Function.comp_def]
    generalize (1 - (env "c" * t ^ k) ^ 2)⁻¹ = Q
    linear_combination (env "c" * Q) * tk

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem listRule1_real : listRule1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" listRule1.conditions listRule1.body listRule1.result listRule1.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [listRule1, Defined, eval, Interp.real, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have hp0 : 0 < kp := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [listRule1])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkp] at h; simp [Interp.real] at h; exact_mod_cast h
  have ht := hF.self_of_nhds
  simp [listRule1, Defined, eval, Interp.real, i2, im1, hk_p] at ht
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [listRule1, Defined, eval, Interp.real, i2, im1, hk_p, p1] at hw ⊢
    have hsq : 0 < 1 + -(env "c" ^ 2 * w ^ 2) := by nlinarith [mul_pos (sub_pos.2 hw.1.2) (by linarith [hw.1.1] : (0:ℝ) < 1 + env "c" * w)]
    have k1 : ¬ kp - 1 < 0 := by omega
    have k2 : ¬ kp < 1 := by omega
    refine ⟨⟨hw.1, ?_⟩, hsq.ne'⟩
    first | tauto | simp [k1, k2] | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [listRule1, Defined, eval, recEnv, Interp.real, i2, im1, hk_p, p1] at hw ⊢
    tauto
  · simp only [listRule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    simp [listRule1, Defined, eval, recEnv, Interp.real, i2, im1, hk_p, p1] at hΦ ⊢
    obtain ⟨⟨h1, h2⟩, -⟩ := ht
    have hlin : HasDerivAt (fun v : ℝ => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id t).const_mul (env "c")
    have hF' := (Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t hlin
    have hA := (hF'.const_mul (env "b")).const_add (env "a")
    have hAn := (hasDerivAt_zpow kp _ (Or.inr hp0.le)).comp t hA
    have hP := (hasDerivAt_id t).mul hAn
    refine HasDerivAt.congr_deriv (hP.add ((hΦ.const_mul _).neg)) ?_
    have hR : 1 + -(env "c" ^ 2 * t ^ 2) ≠ 0 := by nlinarith [mul_pos (sub_pos.2 h2) (by linarith : (0:ℝ) < 1 + env "c" * t)]
    have hR' : 1 - (env "c" * t) ^ 2 ≠ 0 := by intro h; apply hR; linear_combination h
    have hR'' : 1 - env "c" ^ 2 * t ^ 2 ≠ 0 := by intro h; apply hR; linear_combination h
    simp only [Function.comp_def, id, one_mul]
    rw [hkp]
    field_simp
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem listRule7_nondegenerate_real : listRule7_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" listRule7_nondegenerate.conditions listRule7_nondegenerate.body
    listRule7_nondegenerate.result listRule7_nondegenerate.integrals
  intro env hc t hF
  have hW : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [listRule7_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [listRule7_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hd, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule7_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule7_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hj1' : j + 1 < 0 → j < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) listRule7_nondegenerate.body →
      (j < 0 → env "d" * w ≠ 0) ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [listRule7_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hk0] at h
    refine ⟨?_, ?_⟩
    · simp only [ne_eq, mul_eq_zero, not_or]; tauto
    · tauto
  obtain ⟨hd0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hdw, hw1, hw2⟩ := hD w hw
    have hdw' : j + 1 < 0 → env "d" * w ≠ 0 := fun h => hdw (hj1' h)
    have hq := S7_3.one_sub_sq_mul_ne hw1 hw2
    simp only [ne_eq, mul_eq_zero, not_or] at hdw'
    simp [Defined, eval, Interp.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1', hw1, hw2,
      sub_eq_add_neg] at hq ⊢
    tauto
  · filter_upwards [hF] with w hw
    obtain ⟨hdw, hw1, hw2⟩ := hD w hw
    have hdw' : j + 1 < 0 → env "d" * w ≠ 0 := fun h => hdw (hj1' h)
    simp only [ne_eq, mul_eq_zero, not_or] at hdw'
    simp [listRule7_nondegenerate, Defined, eval, recEnv, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one, hd, hm1, hk0,
      hw1, hw2]
    tauto
  · simp only [listRule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
        (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (listRule7_nondegenerate.integrals.map (·.1)) Φ
        "x" w) listRule7_nondegenerate.result) =
        fun w => (env "d" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k * (env "d" * (env "m" + 1))⁻¹ +
          -env "b" * env "c" * env "p" * (env "d" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [listRule7_nondegenerate, eval, recEnv, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) listRule7_nondegenerate.body =
        (env "d" * t) ^ j * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k := by
      simp [listRule7_nondegenerate, eval, Interp.real, hkm, hkp]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_mul h1 h2).const_mul (env "b")).const_add (env "a")
    have hor : env "d" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hd0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t ((hasDerivAt_id' t).const_mul (env "d"))
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "p" := hp.symm
    rw [hjr, hkr]
    have hD' := S7_3.one_sub_sq_mul_ne h1 h2
    have hD'' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD'
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = R1
    generalize (env "d" * t) ^ j = P
    generalize (env "d" * t) ^ (j + 1) = P1
    field_simp
    ring

theorem listRule8_nondegenerate_real : listRule8_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" listRule8_nondegenerate.conditions listRule8_nondegenerate.body
    listRule8_nondegenerate.result listRule8_nondegenerate.integrals
  intro env hc t hF
  have hW : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [listRule8_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [listRule8_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hd, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule8_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule8_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hj1' : j + 1 < 0 → j < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) listRule8_nondegenerate.body →
      (j < 0 → env "d" * w ≠ 0) ∧ (env "c" ≠ 0 ∧ w ≠ 0) ∧
        (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [listRule8_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one] at h
    refine ⟨?_, ?_, ?_⟩
    · simp only [ne_eq, mul_eq_zero, not_or]; tauto
    · tauto
    · tauto
  obtain ⟨hd0, ⟨hcz, ht0⟩, hc1, hc2⟩ := hD t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule8_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hdw, ⟨hcw, hw0⟩, hw1, hw2⟩ := hD w hw
    have hdw' : j + 1 < 0 → env "d" * w ≠ 0 := fun h => hdw (hj1' h)
    have hq := S7_3.one_sub_sq_inv_ne (mul_ne_zero hcw hw0) (by rw [mul_inv_rev]; exact hw1)
      (by rw [mul_inv_rev]; exact hw2)
    simp only [ne_eq, mul_eq_zero, not_or] at hdw'
    simp [Defined, eval, Interp.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1', hw1, hw2, hcw, hw0,
      sub_eq_add_neg] at hq ⊢
    tauto
  · filter_upwards [hF] with w hw
    obtain ⟨-, ⟨hcw, hw0⟩, hw1, hw2⟩ := hD w hw
    simp [listRule8_nondegenerate, Defined, eval, recEnv, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one, hd, hm1, hk0,
      hw1, hw2, hcw, hw0]
  · simp only [listRule8_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) *
        (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (listRule8_nondegenerate.integrals.map (·.1)) Φ
        "x" w) listRule8_nondegenerate.result) =
        fun w => (env "d" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ k * (env "d" * (env "m" + 1))⁻¹ +
          -env "b" * env "c" * env "p" * (env "d" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [listRule8_nondegenerate, eval, recEnv, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) listRule8_nondegenerate.body =
        (env "d" * t) ^ j * (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k := by
      simp [listRule8_nondegenerate, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hor : env "d" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hd0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t ((hasDerivAt_id' t).const_mul (env "d"))
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "p" := hp.symm
    rw [hjr, hkr]
    have hD' := S7_3.one_sub_sq_inv_ne hct h1 h2
    have hD'' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD'
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k = R1
    generalize (env "d" * t) ^ j = P
    generalize (env "d" * t) ^ (j + 1) = P1
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #168: rewriting as another integral. -/
theorem rubi731r168_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" listRule168.conditions
      listRule168.body listRule168.result
      listRule168.integrals := by
  intro env _ t hF
  simp [listRule168, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (chain (f := fun v => c * P.pow v n)
    (ic.arctanh_at _ hbb.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize I.fn Op1.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2) ^ 2) = 1 + (-(c ^ 2 * W2 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  field_simp
  grind

theorem listRule168_fractional_real : listRule168.HoldsF .real :=
  rubi731r168_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real

theorem listRule168_fractional_complex : listRule168.HoldsF .complex :=
  rubi731r168_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex

/-- 7.3.1 #7: raising `m` by 1 and lowering `p` by 1. -/
theorem rubi731r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule7_nondegenerate.conditions
      listRule7_nondegenerate.body listRule7_nondegenerate.result
      listRule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, -, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbi] with x hba hbb hbc hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W2 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem listRule7_nondegenerate_fractional_real : listRule7_nondegenerate.HoldsF .real :=
  rubi731r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem listRule7_nondegenerate_fractional_complex : listRule7_nondegenerate.HoldsF .complex :=
  rubi731r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #8: raising `m` by 1 and lowering `p` by 1. -/
theorem rubi731r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule8_nondegenerate.conditions
      listRule8_nondegenerate.body listRule8_nondegenerate.result
      listRule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule8_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, -, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_of_closed_neg_one hbci
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hbd.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p / (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z1 = z6 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz6
  grind

theorem listRule8_nondegenerate_fractional_real : listRule8_nondegenerate.HoldsF .real :=
  rubi731r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem listRule8_nondegenerate_fractional_complex : listRule8_nondegenerate.HoldsF .complex :=
  rubi731r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #2: lowering `p` by 1. -/
theorem rubi731r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule2.conditions
      listRule2.body listRule2.result
      listRule2.integrals := by
  intro env hcs t hF
  simp [listRule2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbi] with x hba hbb hbc hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hbc.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p / (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbi hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  field_simp
  subst hz5
  grind

theorem listRule2_fractional_real : listRule2.HoldsF .real :=
  rubi731r2_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem listRule2_fractional_complex : listRule2.HoldsF .complex :=
  rubi731r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex OrdCalc.complex

/-- 7.3.1 #169: rewriting as another integral. -/
theorem rubi731r169_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" listRule169.conditions
      listRule169.body listRule169.result
      listRule169.integrals := by
  intro env _ t hF
  simp [listRule169, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbci0 := K.ne_of_closed_neg_one hbci
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (chain (f := fun v => (c * P.pow v n)⁻¹)
    (ic.arctanh_at _ hbc.self_of_nhds) (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_inv (by grind)))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize I.fn Op1.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W2 ^ 2))) * (-((c * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W2 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  field_simp
  grind

theorem listRule169_fractional_real : listRule169.HoldsF .real :=
  rubi731r169_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real

theorem listRule169_fractional_complex : listRule169.HoldsF .complex :=
  rubi731r169_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 7.3.1 #170: `arctanh u = (ln(1 + u) - ln(1 - u)) / 2` for `u = c xⁿ`. -/
theorem listRule170_fractional_real : listRule170.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule170.conditions
    listRule170.body listRule170.result
      listRule170.integrals
  intro env hcs t hF
  simp [listRule170, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [PowerCalc.real.pow_neg_one] at *
  obtain ⟨⟨hX, hT⟩, hP⟩ := hF
  refine ⟨⟨⟨⟨hX, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).1⟩, hX,
    hT.mono fun x h => (InvValues.real.arctanh_ln _ h).2.1⟩,
      (hP.and hT).mono fun x h => by rw [S7_3_1.key h.2]; exact h.1⟩, fun Φ i1 => ?_⟩
  rwa [S7_3_1.key hT.self_of_nhds] at i1

/-- 7.3.1 #171: `arctanh u = (ln(1 + u) - ln(1 - u)) / 2` for `u = (c xⁿ)⁻¹ = x^(-n) / c`. -/
theorem listRule171_fractional_real : listRule171.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule171.conditions
    listRule171.body listRule171.result
      listRule171.integrals
  intro env hcs t hF
  simp [listRule171, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [PowerCalc.real.pow_neg_one] at *
  obtain ⟨-, -, ⟨k, hk⟩⟩ := hcs
  obtain rfl : n = k := (Interp.real.toInt?_eq _ _).1 hk
  obtain ⟨⟨⟨hX, hC⟩, hT⟩, hP⟩ := hF
  have hc : c ≠ 0 := by
    rcases hC.self_of_nhds with h | h
    · exact h.1
    · exact left_ne_zero_of_mul (h.elim (fun h => h.ne') fun h => h.1)
  have hXn : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined x (-(k : ℝ)) :=
    hX.mono fun x h => h.imp_right fun h => ⟨h.1, -k, by push_cast; ring⟩
  simp only [S7_3_1.inv_form]
  refine ⟨⟨⟨⟨⟨hXn, Or.inl hc⟩, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).1⟩,
    ⟨hXn, Or.inl hc⟩, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).2.1⟩,
      (hP.and hT).mono fun x h => by rw [S7_3_1.key h.2]; exact h.1⟩, fun Φ i1 => ?_⟩
  rw [S7_3_1.key hT.self_of_nhds] at i1
  exact i1

/-- 7.3.1 #176: `arctanh u = (ln(1 + u) - ln(1 - u)) / 2` for `u = c xⁿ`, times `(d x)^m`. -/
theorem listRule176_fractional_real : listRule176.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule176.conditions listRule176.body
      listRule176.result listRule176.integrals
  intro env hcs t hF
  simp [listRule176, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
    env "p" = p at *
  simp only [PowerCalc.real.pow_neg_one] at *
  obtain ⟨hD, ⟨hX, hT⟩, hP⟩ := hF
  refine ⟨⟨hD, ⟨⟨hX, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).1⟩, hX,
    hT.mono fun x h => (InvValues.real.arctanh_ln _ h).2.1⟩,
      (hP.and hT).mono fun x h => by rw [S7_3_1.key h.2]; exact h.1⟩, fun Φ i1 => ?_⟩
  rwa [S7_3_1.key hT.self_of_nhds] at i1

/-- 7.3.1 #177: `arctanh u = (ln(1 + u) - ln(1 - u)) / 2` for `u = (c xⁿ)⁻¹`, times `(d x)^m`. -/
theorem listRule177_fractional_real : listRule177.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule177.conditions listRule177.body
      listRule177.result listRule177.integrals
  intro env hcs t hF
  simp [listRule177, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
    env "p" = p at *
  simp only [PowerCalc.real.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨k, hk⟩⟩ := hcs
  obtain rfl : n = k := (Interp.real.toInt?_eq _ _).1 hk
  obtain ⟨hD, ⟨⟨hX, hC⟩, hT⟩, hP⟩ := hF
  have hc : c ≠ 0 := by
    rcases hC.self_of_nhds with h | h
    · exact h.1
    · exact left_ne_zero_of_mul (h.elim (fun h => h.ne') fun h => h.1)
  have hXn : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined x (-(k : ℝ)) :=
    hX.mono fun x h => h.imp_right fun h => ⟨h.1, -k, by push_cast; ring⟩
  simp only [S7_3_1.inv_form]
  refine ⟨⟨hD, ⟨⟨⟨hXn, Or.inl hc⟩, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).1⟩,
    ⟨hXn, Or.inl hc⟩, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).2.1⟩,
      (hP.and hT).mono fun x h => by rw [S7_3_1.key h.2]; exact h.1⟩, fun Φ i1 => ?_⟩
  rw [S7_3_1.key hT.self_of_nhds] at i1
  exact i1

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule174_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" listRule174.conditions listRule174.body listRule174.result
        listRule174.integrals := by
  refine L.reduction (derivative% listRule174) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule174, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : P.pow x n * c - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * c) - 1) * h)
  have hn2 : P.pow x n * c + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * c) + 1) * h)
  have hn3 : 1 + -1 * c ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * c ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * c - 1) * (P.pow x n
        * c + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : d * (m + 1) ≠ 0 := by
    rw [show d * (m + 1) = d * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, H8, H9⟩, hn5⟩, hn5⟩,
      fun _ => FnDeriv.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(c * P.pow x n) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * P.pow x n) ^ 2 = (-1) * (P.pow x n * c - 1) * (P.pow x n * c + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn7 : m + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  rw [show 1 + -1 * c ^ 2 * P.pow x n ^ 2 = 1 + -(c * P.pow x n) ^ 2 by ring]
  generalize P.pow (d * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (c * X2) = X3 at *
  generalize eD1 : 1 + -(c * X2) ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule174_fractional_real : listRule174.HoldsF .real :=
    listRule174_reduction Laws.real .real

theorem listRule174_fractional_complex : listRule174.HoldsF .complex :=
    listRule174_reduction Laws.complex .complex

theorem listRule175_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" listRule175.conditions listRule175.body listRule175.result
        listRule175.integrals := by
  refine L.reduction (derivative% listRule175) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule175, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hn1 : P.pow x n * c - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (c * P.pow x n)⁻¹ ^ 2 = (P.pow x n * c - 1) * ((P.pow x n
        * c + 1) / (P.pow x n ^ 2 * c ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn2 : P.pow x n * c + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (c * P.pow x n)⁻¹ ^ 2 = (P.pow x n * c + 1) * ((P.pow x n
        * c - 1) / (P.pow x n ^ 2 * c ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn3 : 1 + -1 * c ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * c ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * c - 1) * (P.pow x n
        * c + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : d * (m + 1) ≠ 0 := by
    rw [show d * (m + 1) = d * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, ⟨H8, H9⟩, H10⟩, hn5⟩, hn5⟩,
      fun _ => FnDeriv.arctanh ic H10 rfl⟩, ?_⟩
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(c * P.pow x n)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * P.pow x n)⁻¹ ^ 2 = ((P.pow x n * c - 1) * (P.pow x n
        * c + 1)) / (P.pow x n ^ 2 * c ^ 2) by (generalize P.pow x n = X2 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (hn2)) (mul_ne_zero (pow_ne_zero _ (L.pow_ne H8))
        (pow_ne_zero _ H5))
  have hn7 : m + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (c * X2)⁻¹ = X3 at *
  generalize eD1 : 1 + -(c * X2)⁻¹ ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : 1 + -1 * c ^ 2 * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem listRule175_fractional_real : listRule175.HoldsF .real :=
    listRule175_reduction Laws.real .real

theorem listRule175_fractional_complex : listRule175.HoldsF .complex :=
    listRule175_reduction Laws.complex .complex

end

end OSR.Rubi.S7_3_1List

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_3_1List.listRule7_fractional_complex : OSR.Rubi.S7_3_1List.listRule7.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_1List.listRule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_1List.listRule7, OSR.Rubi.S7_3_1List.listRule7_nondegenerate]) (by
      intro env h
      have h0 := h (.or (.eq (.var "p") (.int 1)) (.int (.var "m"))) (by simp [OSR.Rubi.S7_3_1List.listRule7])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_1List.listRule7])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_1List.listRule7])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_1List.listRule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_1List.listRule7_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_1List.listRule7_fractional_real : OSR.Rubi.S7_3_1List.listRule7.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_1List.listRule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_1List.listRule7, OSR.Rubi.S7_3_1List.listRule7_nondegenerate]) (by
      intro env h
      have h0 := h (.or (.eq (.var "p") (.int 1)) (.int (.var "m"))) (by simp [OSR.Rubi.S7_3_1List.listRule7])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_1List.listRule7])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_1List.listRule7])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_1List.listRule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_1List.listRule7_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_1List.listRule7_real : OSR.Rubi.S7_3_1List.listRule7.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_1List.listRule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_1List.listRule7, OSR.Rubi.S7_3_1List.listRule7_nondegenerate]) (by
      intro env h
      have h0 := h (.or (.eq (.var "p") (.int 1)) (.int (.var "m"))) (by simp [OSR.Rubi.S7_3_1List.listRule7])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_1List.listRule7])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_1List.listRule7])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_1List.listRule7])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_1List.listRule7_nondegenerate_real

theorem OSR.Rubi.S7_3_1List.listRule8_fractional_complex : OSR.Rubi.S7_3_1List.listRule8.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_1List.listRule8_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_1List.listRule8, OSR.Rubi.S7_3_1List.listRule8_nondegenerate]) (by
      intro env h
      have h0 := h (.or (.eq (.var "p") (.int 1)) (.int (.var "m"))) (by simp [OSR.Rubi.S7_3_1List.listRule8])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_1List.listRule8])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_1List.listRule8])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_1List.listRule8])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_1List.listRule8_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_1List.listRule8_fractional_real : OSR.Rubi.S7_3_1List.listRule8.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_1List.listRule8_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_1List.listRule8, OSR.Rubi.S7_3_1List.listRule8_nondegenerate]) (by
      intro env h
      have h0 := h (.or (.eq (.var "p") (.int 1)) (.int (.var "m"))) (by simp [OSR.Rubi.S7_3_1List.listRule8])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_1List.listRule8])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_1List.listRule8])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_1List.listRule8])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_1List.listRule8_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_1List.listRule8_real : OSR.Rubi.S7_3_1List.listRule8.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_1List.listRule8_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_1List.listRule8, OSR.Rubi.S7_3_1List.listRule8_nondegenerate]) (by
      intro env h
      have h0 := h (.or (.eq (.var "p") (.int 1)) (.int (.var "m"))) (by simp [OSR.Rubi.S7_3_1List.listRule8])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_1List.listRule8])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_1List.listRule8])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_1List.listRule8])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_1List.listRule8_nondegenerate_real
