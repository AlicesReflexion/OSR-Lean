module

public import OSR.Toolkit.WeakerConditions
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
public import OSR.FractionalPower.ComplexArccosh
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C7.S7.Lemmas
public import OSR.Rubi.C7.S7_2_1.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolicCosine
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2_1

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_2_1_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_7_2_1_r2_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.1 (a+b arccosh(c x))^n:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 11955
  description := "RUBI 7.2.1 #2"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.1 (a+b arccosh(c x))^n:2" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.1 (a+b arccosh(c x))^n.m#2"

/-- integration.rubi_7_2_1_r3 with non-degeneracy conditions (numerically checked) -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_7_2_1_r3_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.1 (a+b arccosh(c x))^n:3"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1))))))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "n"]
  conditions := [.ne (.app2 .mul (.var "b") (.var "c")) (.int 0)]
  priority := 19386
  description := "RUBI 7.2.1 #3"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.1 (a+b arccosh(c x))^n:3" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.1 (a+b arccosh(c x))^n.m#3"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule1_real : rule1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule1.conditions rule1.body rule1.result rule1.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule1, Defined, eval, Interp.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n1' : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n1'' : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule1])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [Interp.real] at h; exact_mod_cast h
  have hpt : ∀ z, Defined Interp.real (Function.update env "x" z) rule1.body → 1 ≤ env "c" * z := by
    intro z hz; simp [rule1, Defined, eval, Interp.real, hk_n] at hz; tauto
  have hstr : ∀ᶠ w in 𝓝 t, 1 < env "c" * w :=
    hF.eventually_nhds.mono fun w hw => Toolkit.one_lt_mul_of_eventually_one_le (hw.mono fun z hz => hpt z hz)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF, hstr] with w hw hs
    simp [rule1, Defined, eval, Interp.real, i2, im1, hk_n, n1, n1', n1''] at hw ⊢
    have hq1 : ¬√(1 + env "c" * w) = 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hq2 : ¬√(-1 + env "c" * w) = 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hle : 0 ≤ 1 + env "c" * w := by linarith
    have hle' : 1 ≤ env "c" * w := hs.le
    have k1 : ¬ kn < 1 := by omega
    tauto
  · filter_upwards [hF] with w hw
    simp [rule1, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n1', n1''] at hw ⊢
    tauto
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule1, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n1', n1''] at ht hΦ ⊢
    have hs0 := hstr.self_of_nhds
    have hR1 : √(1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hR2 : √(-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hlin : HasDerivAt (fun v : ℝ => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id t).const_mul (env "c")
    have hF' := (Real.hasDerivAt_arcosh (Set.mem_Ioi.2 hs0)).comp t hlin
    have hA := (hF'.const_mul (env "b")).const_add (env "a")
    have hAn := (hasDerivAt_zpow kn _ (Or.inr hn0.le)).comp t hA
    have hP := (hasDerivAt_id t).mul hAn
    refine HasDerivAt.congr_deriv (by
      first
        | exact hP.add ((hΦ.const_mul _).neg)
        | exact hP.add (hΦ.const_mul _)) ?_
    rw [show (env "c" * t) ^ 2 - 1 = (-1 + env "c" * t) * (1 + env "c" * t) by ring, Real.sqrt_mul (by linarith)]
    simp only [Function.comp_def, id, one_mul, add_sub_cancel_right]
    rw [hkn]
    push_cast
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

/-- `sqrt(1 + c x) sqrt(-1 + c x)` has derivative `c^2 x / (sqrt(1 + c x) sqrt(-1 + c x))`. -/
theorem hasDerivAt_sqrt_prod {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.sqrt (1 + c * w) * Real.sqrt (-1 + c * w))
      (c ^ 2 * t * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have h1 : 0 < 1 + c * t := by linarith
  have h2 : 0 < -1 + c * t := by linarith
  have hS1 := (Real.hasDerivAt_sqrt h1.ne').comp t (Toolkit.hasDerivAt_real_linear 1 c t)
  have hS2 := (Real.hasDerivAt_sqrt h2.ne').comp t (Toolkit.hasDerivAt_real_linear (-1) c t)
  refine (hS1.mul hS2).congr_deriv ?_
  simp only [Function.comp_apply]
  have e1 : Real.sqrt (1 + c * t) ^ 2 = 1 + c * t := Real.sq_sqrt h1.le
  have e2 : Real.sqrt (-1 + c * t) ^ 2 = -1 + c * t := Real.sq_sqrt h2.le
  have n1 : Real.sqrt (1 + c * t) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have n2 : Real.sqrt (-1 + c * t) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  generalize Real.sqrt (1 + c * t) = S1 at e1 n1 ⊢
  generalize Real.sqrt (-1 + c * t) = S2 at e2 n2 ⊢
  rw [show 1 / (2 * S1) * c * S2 + S1 * (1 / (2 * S2) * c) = c * (S1 ^ 2 + S2 ^ 2) / (2 * S1 * S2)
    by field_simp; ring, e1, e2]
  field_simp
  ring

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result rule2_nondegenerate.integrals
  intro env hc t hF
  have hnlt : env "n" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW : env "b" * env "c" * (env "n" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n")
      (.int 1))) (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, hcz⟩, hn1⟩ := hW'
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkn] at h
  have hn : env "n" = (k : ℝ) := (intValue?_eq _ _).1 hkn
  have hk : k < -1 := by
    have : (k : ℝ) < -1 := hn ▸ hnlt
    exact_mod_cast this
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have en1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule2_nondegenerate.body →
      env "a" + env "b" * Real.arcosh (env "c" * w) ≠ 0 ∧ 1 ≤ env "c" * w := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkn, hk0] at h
    tauto
  have hA0 := (hD t hF.self_of_nhds).1
  have hct := Toolkit.one_lt_mul_of_eventually_one_le (hF.mono fun w hw => (hD w hw).2)
  have hnear1 : ∀ᶠ w in 𝓝 t, 1 < env "c" * w :=
    ((continuous_const.mul continuous_id).continuousAt (x := t)).eventually (Ioi_mem_nhds hct)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF, hnear1] with w hw hw1
    have hAw := (hD w hw).1
    have hS1 : 0 < 1 + env "c" * w := by linarith
    have hS2 : 0 < -1 + env "c" * w := by linarith
    simp [Defined, eval, Interp.real, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hAw, hS1.le, hS2.le, hS1.ne',
      hS2.ne', hw1.le]
  · filter_upwards [hF, hnear1] with w hw hw1
    have hAw := (hD w hw).1
    have hS1 : 0 < 1 + env "c" * w := by linarith
    have hS2 : 0 < -1 + env "c" * w := by linarith
    simp [rule2_nondegenerate, Defined, eval, recEnv, Interp.real, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hcz, hn1,
      hAw, hS1.le, hS2.le, hw1.le]
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t * (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ (k + 1) *
        (Real.sqrt (1 + env "c" * t) * Real.sqrt (-1 + env "c" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, en1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule2_nondegenerate.result) =
        fun w => Real.sqrt (1 + env "c" * w) * Real.sqrt (-1 + env "c" * w) *
            (env "a" + env "b" * Real.arcosh (env "c" * w)) ^ (k + 1) *
            (env "b" * env "c" * (env "n" + 1))⁻¹ +
          -env "c" * (env "b" * (env "n" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, Interp.real, en1, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule2_nondegenerate.body =
        (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k := by
      simp [rule2_nondegenerate, eval, Interp.real, hkn]
    rw [hfun, hEF]
    have hR := hasDerivAt_sqrt_prod hct
    have hA := ((Toolkit.hasDerivAt_arcosh_const_mul hct).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hA0)).comp t hA
    refine (((hR.mul hP).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show k + 1 - 1 = k by ring]
    have hkr : ((k + 1 : ℤ) : ℝ) = env "n" + 1 := by rw [hn]; push_cast; ring
    rw [hkr]
    have n1 : Real.sqrt (1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have n2 : Real.sqrt (-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have eP : (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ (k + 1) =
        (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k *
          (env "a" + env "b" * Real.arcosh (env "c" * t)) := zpow_add_one₀ hA0 k
    rw [eP]
    generalize (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = R
    generalize env "a" + env "b" * Real.arcosh (env "c" * t) = A
    generalize Real.sqrt (1 + env "c" * t) = S1 at n1 ⊢
    generalize Real.sqrt (-1 + env "c" * t) = S2 at n2 ⊢
    field_simp
    ring

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule3_nondegenerate.conditions
    rule3_nondegenerate.body rule3_nondegenerate.result rule3_nondegenerate.integrals
    rule3_nondegenerate.substs
  intro env hc t hF
  have hW : env "b" * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "c")) (.int 0)) (by simp [rule3_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hb, hcz⟩ := hW'
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3_nondegenerate, Defined, eval, Interp.real, hkn] at h
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule3_nondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arcosh (env "c" * w) ≠ 0) ∧ 1 ≤ env "c" * w := by
    intro w h
    simp [rule3_nondegenerate, Defined, eval, Interp.real, hkn] at h
    tauto
  have h0 := (hD t hF.self_of_nhds).1
  have hct := Toolkit.one_lt_mul_of_eventually_one_le (hF.mono fun w hw => (hD w hw).2)
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "a" + env "b" * Real.arcosh (env "c" * t)),
      k < 0 → u ≠ 0 := by
    by_cases hk : k < 0
    · filter_upwards [eventually_ne_nhds (h0 hk)] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  have hsub : substAt Interp.real env rule3_nondegenerate.substs "x" "I1" t =
      env "a" + env "b" * Real.arcosh (env "c" * t) := by
    simp [rule3_nondegenerate, substAt, eval, Interp.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rule3_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, Interp.real, (hD w hw).2]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simpa [Defined, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one, hb] using hu
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule3_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hb, hcz]
    · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have harg : -(env "a" * (env "b")⁻¹) +
          (env "a" + env "b" * Real.arcosh (env "c" * t)) * (env "b")⁻¹ =
          Real.arcosh (env "c" * t) := by field_simp; ring
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k *
            Real.sinh (Real.arcosh (env "c" * t)))
          (env "a" + env "b" * Real.arcosh (env "c" * t)) := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one, harg,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      have hA := ((Toolkit.hasDerivAt_arcosh_const_mul hct).const_mul (env "b")).const_add (env "a")
      have h := (hΦ'.comp t hA).const_mul (env "b" * env "c")⁻¹
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule3_nondegenerate.integrals.map (·.1))
            rule3_nondegenerate.substs Φ "x" w) rule3_nondegenerate.result) =
          fun w => (env "b" * env "c")⁻¹ *
            Φ "I1" (env "a" + env "b" * Real.arcosh (env "c" * w)) := by
        funext w
        simp [rule3_nondegenerate, substEnv, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      have hEF : eval Interp.real (Function.update env "x" t) rule3_nondegenerate.body =
          (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k := by
        simp [rule3_nondegenerate, eval, Interp.real, hkn]
      rw [hEF, Real.sinh_arcosh hct.le,
        show (env "c" * t) ^ 2 - 1 = (1 + env "c" * t) * (-1 + env "c" * t) by ring,
        Real.sqrt_mul (by linarith)]
      have n1 : Real.sqrt (1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have n2 : Real.sqrt (-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.1 #1: lowering `n` by 1. -/
theorem rubi721r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule1.conditions
      rule1.body rule1.result
      rule1.integrals := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have ho1 := hcs
  have ho1n := oc.ne _ _ ho1
  have hban := chc.mul_near ic hba
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hban.1.mono fun _ h => h.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hban.1.mono fun _ h => h.2
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne hbar2.self_of_nhds (K.ne_of_closed_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_of_closed_neg_one hbas2.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne hbar4.self_of_nhds (K.ne_of_closed_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_of_closed_neg_one hbas4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbar2, hbas2, hbar4, hbas4] with x hba hbb hbar2 hbas2 hbar4 hbas4
    have hbb0 := K.ne_zero _ _ hbb
    have hbas20 := K.ne_of_closed_neg_one hbas2
    have hbas40 := K.ne_of_closed_neg_one hbas4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hbb.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hba.self_of_nhds hbas2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n / (a + b * I.fn Op1.arccosh (c * t)) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbar2 hbas2 hbar4 hbas4 hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize hz2 : a + b * z1 = z2 at *
  field_simp
  subst hz2
  grind

theorem rule1_fractional_real : rule1.HoldsF .real :=
  rubi721r1_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real OrdCalc.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  rubi721r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex OrdCalc.complex

/-- 7.2.1 #2: raising `n` by 1. -/
theorem rubi721r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body rule2_nondegenerate.result
      rule2_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hban := chc.mul_near ic hba
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hban.1.mono fun _ h => h.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hban.1.mono fun _ h => h.2
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne hbar2.self_of_nhds (K.ne_of_closed_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_of_closed_neg_one hbas2.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne hbar4.self_of_nhds (K.ne_of_closed_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_of_closed_neg_one hbas4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbar2, hbas2, hbar4, hbas4] with x hba hbb hbar2 hbas2 hbar4 hbas4
    have hbb0 := K.ne_zero _ _ hbb
    have hbas20 := K.ne_of_closed_neg_one hbas2
    have hbas40 := K.ne_of_closed_neg_one hbas4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => 1 + c * v) (ic.root _ hbar4.self_of_nhds hbas4u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => -1 + c * v) (ic.root _ hbar2.self_of_nhds hbas2u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hba.self_of_nhds hbas2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n * (a + b * I.fn Op1.arccosh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbar2 hbas2 hbar4 hbas4 hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  rubi721r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  rubi721r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 7.2.1 #3: rewriting as another integral. -/
theorem rubi721r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (cv : CoshValues I) (fc : FunCalc I) :
    AntiderivSubstHoldsF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body rule3_nondegenerate.result
      rule3_nondegenerate.integrals rule3_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule3_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hban := chc.mul_near ic hba
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hban.1.mono fun _ h => h.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hban.1.mono fun _ h => h.2
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne hbar2.self_of_nhds (K.ne_of_closed_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_of_closed_neg_one hbas2.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne hbar4.self_of_nhds (K.ne_of_closed_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_of_closed_neg_one hbas4.self_of_nhds
  have hti1 : I.fn Op1.sinh (-(a * b⁻¹) + (a + b * I.fn Op1.arccosh (c * t)) * b⁻¹) = I.root
    (-1 + c * t) 2 * I.root (1 + c * t) 2 := by
    rw [show -(a * b⁻¹) + (a + b * I.fn Op1.arccosh (c * t)) * b⁻¹ = I.fn Op1.arccosh (c * t) by
      grind]
    exact cv.sinh_arccosh _ hba.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (a + b * I.fn Op1.arccosh (c * t)), P.powDefined x n :=
    K.defined_nhds _ _ hbb.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (a + b * I.fn Op1.arccosh (c * t)), I.fnDefined Op1.sinh
    (-(a * (b)⁻¹) + x * (b)⁻¹) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => a + b * I.fn Op1.arccosh (c * v)) h1
    (((chain (f := fun v => c * v) (chc.arccosh _ hba.self_of_nhds hbas2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).const_mul _).congr_deriv ?_
  simp only [hti1]
  clear hu1 hu2 hba hbb hbar2 hbas2 hbar4 hbas4 h1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W1 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize hz2 : a + b * z1 = z2 at *
  field_simp

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  rubi721r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real
    CoshValues.real FunCalc.real

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex :=
  rubi721r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex CoshValues.complex FunCalc.complex

end

end OSR.Rubi.S7_2_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_2_1.rule2_fractional_real : OSR.Rubi.S7_2_1.rule2.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_2_1.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_2_1.rule2, OSR.Rubi.S7_2_1.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S7_2_1.rule2])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_2_1.rule2])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_2_1.rule2])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_2_1.rule2_nondegenerate_fractional_real

theorem OSR.Rubi.S7_2_1.rule2_real : OSR.Rubi.S7_2_1.rule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_2_1.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_2_1.rule2, OSR.Rubi.S7_2_1.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S7_2_1.rule2])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_2_1.rule2])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_2_1.rule2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_2_1.rule2_nondegenerate_real

theorem OSR.Rubi.S7_2_1.rule3_fractional_real : OSR.Rubi.S7_2_1.rule3.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_2_1.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S7_2_1.rule3, OSR.Rubi.S7_2_1.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_2_1.rule3])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_2_1.rule3])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_2_1.rule3_nondegenerate_fractional_real

theorem OSR.Rubi.S7_2_1.rule3_real : OSR.Rubi.S7_2_1.rule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_2_1.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S7_2_1.rule3, OSR.Rubi.S7_2_1.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_2_1.rule3])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_2_1.rule3])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_2_1.rule3_nondegenerate_real
