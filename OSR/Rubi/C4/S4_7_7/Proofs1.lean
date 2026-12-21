module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_7.Lemmas
public import OSR.Rubi.C4.S4_7_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec14
public import OSR.Toolkit.IntegrationRec155
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section4StatedVariantProofs
public import OSR.Toolkit.Section4_7

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_7

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at F = 1, c = 1, d = 1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi477r5_counterexample_real and rubi477r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule5_counterexample_real : ¬ rule5.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule5.conditions rule5.body rule5.result
  refine not_antiderivHoldsUnder (fun s => if s = "F" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) (1 : ℝ) (by simp [rule5, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (Eventually.of_forall fun w => by simp [rule5, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4]) ?_
  intro h
  simp [rule5, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] at h <;> norm_num at h

/-- counterexample: at F = 1, c = 1, d = 1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi477r5_counterexample_real and rubi477r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule5_counterexample_complex : ¬ rule5.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule5.conditions rule5.body rule5.result
  refine not_antiderivHoldsUnder (fun s => if s = "F" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) (1 : ℂ) (by simp [rule5, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (Eventually.of_forall fun w => by simp [rule5, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4]) ?_
  intro h
  simp [rule5, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] at h <;> norm_num at h

/-- counterexample: at F = 1, c = 1, d = 1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi477r6_counterexample_real and rubi477r6_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule6_counterexample_real : ¬ rule6.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule6.conditions rule6.body rule6.result
  refine not_antiderivHoldsUnder (fun s => if s = "F" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) (1 : ℝ) (by simp [rule6, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (Eventually.of_forall fun w => by simp [rule6, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4]) ?_
  intro h
  simp [rule6, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] at h <;> norm_num at h

/-- counterexample: at F = 1, c = 1, d = 1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi477r6_counterexample_real and rubi477r6_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule6_counterexample_complex : ¬ rule6.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule6.conditions rule6.body rule6.result
  refine not_antiderivHoldsUnder (fun s => if s = "F" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) (1 : ℂ) (by simp [rule6, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (Eventually.of_forall fun w => by simp [rule6, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4]) ?_
  intro h
  simp [rule6, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule13_real : rule13.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule13.conditions rule13.body rule13.result rule13.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule13, Defined, eval, Interp.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n6 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n7 : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n8 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rule13, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.real] using hn⟩
  have hcb := Toolkit.int_valued_const hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Cond.Holds, Defined, eval, Interp.real, hkn] at hcn
  have hkb : kn < -1 := by exact_mod_cast hcn
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule13, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule13, Defined, eval, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, Fn.sec, Fn.csc] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rule13, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, Fn.sec, Fn.csc] at hw ⊢
    tauto
  · simp only [rule13, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule13, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2, Fn.sec, Fn.csc] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sin _).comp t hu
    have hC := (Real.hasDerivAt_cos _).comp t hu
    have hB : Real.cos (env "d" + env "e" * t) ≠ 0 := ht.2.1
    have hP := (hasDerivAt_zpow (-1 + -kn) _ (Or.inl hB)).comp t hC
    refine HasDerivAt.congr_deriv (((((hP.const_mul _).mul hS).mul_const _).neg).add (hΦ.const_mul _)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_neg, zpow_one, zpow_ofNat]
    have hP0 : Real.cos (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Real.cos (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (-K*((kn:ℝ) + 1)) * hr

theorem rule14_real : rule14.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule14.conditions rule14.body rule14.result rule14.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule14, Defined, eval, Interp.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n6 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n7 : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n8 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rule14, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.real] using hn⟩
  have hcb := Toolkit.int_valued_const hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Cond.Holds, Defined, eval, Interp.real, hkn] at hcn
  have hkb : kn < -1 := by exact_mod_cast hcn
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule14, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule14, Defined, eval, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, Fn.sec, Fn.csc] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rule14, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, Fn.sec, Fn.csc] at hw ⊢
    tauto
  · simp only [rule14, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule14, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2, Fn.sec, Fn.csc] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sin _).comp t hu
    have hC := (Real.hasDerivAt_cos _).comp t hu
    have hB : Real.sin (env "d" + env "e" * t) ≠ 0 := ht.2.1
    have hP := (hasDerivAt_zpow (-1 + -kn) _ (Or.inl hB)).comp t hS
    refine HasDerivAt.congr_deriv ((((hP.const_mul _).mul hC).mul_const _).add (hΦ.const_mul _)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_neg, zpow_one, zpow_ofNat]
    have hP0 : Real.sin (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Real.sin (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (-K*((kn:ℝ) + 1)) * hr

theorem rule17_real : rule17.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule17.conditions rule17.body rule17.result rule17.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule17, Defined, eval, Interp.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n6 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n7 : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n8 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rule17, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.real] using hn⟩
  have hcb := Toolkit.int_valued_const hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Cond.Holds, Defined, eval, Interp.real, hkn] at hcn
  have hkb : 1 < kn := by exact_mod_cast hcn
  have hcm := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, Interp.real, hkn] at hcm
  have hk2 : kn ≠ 2 := by intro h; apply hcm; rw [h]; norm_num
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule17, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule17, Defined, eval, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, Fn.sec, Fn.csc] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rule17, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, Fn.sec, Fn.csc] at hw ⊢
    tauto
  · simp only [rule17, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule17, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2, Fn.sec, Fn.csc] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sin _).comp t hu
    have hC := (Real.hasDerivAt_cos _).comp t hu
    have hB : Real.cos (env "d" + env "e" * t) ≠ 0 := ht.2.1
    have hP := (hasDerivAt_zpow (1 - kn) _ (Or.inl hB)).comp t hC
    refine HasDerivAt.congr_deriv ((((hP.const_mul _).mul hS).mul_const _).add (hΦ.const_mul _)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have r3 : (kn : ℝ) + -2 ≠ 0 := by norm_cast; omega
    have hr := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_neg, zpow_one, zpow_ofNat]
    have hP0 : Real.cos (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Real.cos (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*((kn:ℝ) - 1)) * hr

theorem rule18_real : rule18.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule18.conditions rule18.body rule18.result rule18.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule18, Defined, eval, Interp.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n6 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n7 : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n8 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rule18, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.real] using hn⟩
  have hcb := Toolkit.int_valued_const hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Cond.Holds, Defined, eval, Interp.real, hkn] at hcn
  have hkb : 1 < kn := by exact_mod_cast hcn
  have hcm := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, Interp.real, hkn] at hcm
  have hk2 : kn ≠ 2 := by intro h; apply hcm; rw [h]; norm_num
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule18, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule18, Defined, eval, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, Fn.sec, Fn.csc] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rule18, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, Fn.sec, Fn.csc] at hw ⊢
    tauto
  · simp only [rule18, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule18, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2, Fn.sec, Fn.csc] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sin _).comp t hu
    have hC := (Real.hasDerivAt_cos _).comp t hu
    have hB : Real.sin (env "d" + env "e" * t) ≠ 0 := ht.2.1
    have hP := (hasDerivAt_zpow (1 - kn) _ (Or.inl hB)).comp t hS
    refine HasDerivAt.congr_deriv (((((hP.const_mul _).mul hC).mul_const _).neg).add (hΦ.const_mul _)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have r3 : (kn : ℝ) + -2 ≠ 0 := by norm_cast; omega
    have hr := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_neg, zpow_one, zpow_ofNat]
    have hP0 : Real.sin (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Real.sin (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*((kn:ℝ) - 1)) * hr

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.7.7 #1: closed form. -/
theorem rubi477r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule1.conditions
      rule1.body rule1.result := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_add (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg)).congr_deriv ?_
  clear hba
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule1_fractional_real : rule1.HoldsF .real :=
  rubi477r1_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  rubi477r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

omit [CharZero 𝕜] in
/-- 4.7.7 #2: closed form. -/
theorem rubi477r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule2.conditions
      rule2.body rule2.result := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_add ((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _)).congr_deriv ?_
  clear hba
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule2_fractional_real : rule2.HoldsF .real :=
  rubi477r2_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  rubi477r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

/-- 4.7.7 #3: lowering `n` by 2. -/
theorem rubi477r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule3.conditions
      rule3.body rule3.result
      rule3.integrals := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d + e * x)) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d + e * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (d + e * v)) hbb.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.sin (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (d + e * t)) (n + (-1)) = P.pow (I.sin (d + e * t)) n /
    (I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (I.sin (d + e * t)) (n + (-2)) = P.pow (I.sin (d + e * t)) n /
    (I.sin (d + e * t)) ^ 2 := by
    rw [K.pow_shift hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (I.sin (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (I.sin (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * n ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule3_fractional_real : rule3.HoldsF .real :=
  rubi477r3_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real S4.section4Stated_real_ord

theorem rule3_fractional_complex : rule3.HoldsF .complex :=
  rubi477r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex S4.section4Stated_complex_ord

/-- 4.7.7 #4: lowering `m` by 2. -/
theorem rubi477r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule4.conditions
      rule4.body rule4.result
      rule4.integrals := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d + e * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d + e * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (d + e * v)) hbb.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.cos (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (d + e * t)) (m + (-1)) = P.pow (I.cos (d + e * t)) m /
    (I.cos (d + e * t)) ^ 1 := by
    rw [K.pow_shift hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (I.cos (d + e * t)) (m + (-2)) = P.pow (I.cos (d + e * t)) m /
    (I.cos (d + e * t)) ^ 2 := by
    rw [K.pow_shift hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.cos (d + e * t)) (m + (-1)) = W1 at *
  generalize P.pow (I.cos (d + e * t)) (m + (-2)) = W2 at *
  generalize P.pow (I.cos (d + e * t)) m = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * m ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule4_fractional_real : rule4.HoldsF .real :=
  rubi477r4_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real S4.section4Stated_real_ord

theorem rule4_fractional_complex : rule4.HoldsF .complex :=
  rubi477r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex S4.section4Stated_complex_ord

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 4.7.7 #7 fails over `ℝ` at `e = 0`, `F = 5`, `n = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule7_fractional_counterexample_real : ¬rule7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule7 h (by simp [rule7, List.lookup])
    (fun s => if s = "e" then 0 else if s = "F" then 5 else if s = "n" then -3 else 1)
    (by real_defined [rule7])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule7, h0, h0.ne', pow_pos h0 2])
  real_defined [rule7] at hΦ

/-- 4.7.7 #8 fails over `ℝ` at `e = 0`, `F = 5`, `n = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule8_fractional_counterexample_real : ¬rule8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule8 h (by simp [rule8, List.lookup])
    (fun s => if s = "e" then 0 else if s = "F" then 5 else if s = "n" then -3 else 1)
    (by real_defined [rule8])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule8, h0, h0.ne', pow_pos h0 2])
  real_defined [rule8] at hΦ

/-- 4.7.7 #15 fails over `ℝ` at `e = 0`, `n = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule15_fractional_counterexample_real : ¬rule15.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    rule15 h
    (fun s => if s = "e" then 0 else if s = "n" then 4 else 1)
    (by real_defined [rule15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule15, h0, h0.ne', pow_pos h0 2])
  real_defined [rule15] at hΦ

/-- 4.7.7 #16 fails over `ℝ` at `e = 0`, `n = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule16_fractional_counterexample_real : ¬rule16.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    rule16 h
    (fun s => if s = "e" then 0 else if s = "n" then 4 else 1)
    (by real_defined [rule16])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule16, h0, h0.ne', pow_pos h0 2])
  real_defined [rule16] at hΦ

end

section
open OSR OSR.Calculus

/-- `rubi477r7` with the condition `e ≠ 0`. -/
def rule7_nondegenerate : CRule :=
  { rule7 with
    id := rule7.id ++ "_nondegenerate"
    conditions := rule7.conditions ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.7 #7: raising `n` by 2. -/
theorem rubi477r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body
        rule7_nondegenerate.result
      rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, rule7, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d + e * x)) (n + 2) :=
    hbb.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d + e * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add ((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.sin (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (d + e * t)) (n + 2) = P.pow (I.sin (d + e * t)) n * (I.sin (d + e * t))
    ^ 2 :=
    K.pow_shift hbb0 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.sin (d + e * t)) (n + 1) = P.pow (I.sin (d + e * t)) n * (I.sin (d + e * t))
    ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.sin (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.sin (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.sin (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * (n + 2) ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  rubi477r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    S4.section4StatedVariantProofs_real_ord

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF
  .complex :=
  rubi477r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex S4.section4StatedVariantProofs_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi477r8` with the condition `e ≠ 0`. -/
def rule8_nondegenerate : CRule :=
  { rule8 with
    id := rule8.id ++ "_nondegenerate"
    conditions := rule8.conditions ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.7 #8: raising `n` by 2. -/
theorem rubi477r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions
      rule8_nondegenerate.body
        rule8_nondegenerate.result
      rule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule8_nondegenerate, rule8, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d + e * x)) (n + 2) :=
    hbb.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d + e * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.cos (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (d + e * t)) (n + 2) = P.pow (I.cos (d + e * t)) n * (I.cos (d + e * t))
    ^ 2 :=
    K.pow_shift hbb0 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.cos (d + e * t)) (n + 1) = P.pow (I.cos (d + e * t)) n * (I.cos (d + e * t))
    ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.cos (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.cos (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.cos (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * (n + 2) ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
  rubi477r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    S4.section4StatedVariantProofs_real_ord

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF
  .complex :=
  rubi477r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex S4.section4StatedVariantProofs_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi477r15` with the condition `e ≠ 0`. -/
def rule15_nondegenerate : CRule :=
  { rule15 with
    id := rule15.id ++ "_nondegenerate"
    conditions := rule15.conditions ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.7 #15: closed form. -/
theorem rubi477r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule15_nondegenerate.conditions
      rule15_nondegenerate.body
        rule15_nondegenerate.result := by
  intro env hcs t hF
  simp [rule15_nondegenerate, rule15, CondF,
    DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sec (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sec (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sec (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (Toolkit.section4StatedVariantProofs_sec_d fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add ((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sec (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (Toolkit.section4StatedVariantProofs_sec_d fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sec (d + e * t)) (n + (-2)) = P.pow (I.fn Op1.sec (d + e * t)) n /
    (I.fn Op1.sec (d + e * t)) ^ 2 := by
    rw [K.pow_shift hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn Op1.sec (d + e * t)) (n + (-1)) = P.pow (I.fn Op1.sec (d + e * t)) n /
    (I.fn Op1.sec (d + e * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  simp only [fc.sec_eq] at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real :=
  rubi477r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule15_nondegenerate_fractional_complex : rule15_nondegenerate.HoldsF
  .complex :=
  rubi477r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

theorem log_two_ne : Complex.log 2 ≠ 0 := by
  have h : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]
    norm_num
  rw [h]
  exact_mod_cast (Real.log_pos (by norm_num)).ne'

theorem sin_one_ne : Complex.sin 1 ≠ 0 := by
  have h : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h]
  exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.7 #13: raising `n` by 2. -/
theorem rubi477r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule13.conditions
      rule13.body rule13.result
      rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sec (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sec (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sec (d + e * v)) hb3.self_of_nhds
    (chain (f := fun v => d + e * v) (Toolkit.section4_7_sec_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sec (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (Toolkit.section4_7_sec_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sec (d + e * t)) (n + 1) = P.pow (I.fn Op1.sec (d + e * t)) n *
    (I.fn Op1.sec (d + e * t)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.sec (d + e * t)) (n + 2) = P.pow (I.fn Op1.sec (d + e * t)) n *
    (I.fn Op1.sec (d + e * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  simp only [fc.sec_eq] at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hw1 : e ^ 2 * n ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule13_fractional_real : rule13.HoldsF .real :=
  rubi477r13_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real S4_7.real_ord

theorem rule13_fractional_complex : rule13.HoldsF .complex :=
  rubi477r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

/-- 4.7.7 #14: raising `n` by 2. -/
theorem rubi477r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule14.conditions
      rule14.body rule14.result
      rule14.integrals := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csc (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csc (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csc (d + e * v)) hb3.self_of_nhds
    (chain (f := fun v => d + e * v) (Toolkit.section4_7_csc_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csc (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (Toolkit.section4_7_csc_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.csc (d + e * t)) (n + 1) = P.pow (I.fn Op1.csc (d + e * t)) n *
    (I.fn Op1.csc (d + e * t)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.csc (d + e * t)) (n + 2) = P.pow (I.fn Op1.csc (d + e * t)) n *
    (I.fn Op1.csc (d + e * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  simp only [fc.csc_eq] at *
  generalize P.pow ((I.sin (d + e * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow ((I.sin (d + e * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow ((I.sin (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hw1 : e ^ 2 * n ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule14_fractional_real : rule14.HoldsF .real :=
  rubi477r14_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real S4_7.real_ord

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  rubi477r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex complex_ord

omit [CharZero 𝕜] in
/-- With `e = 0` the result of 4.7.7 #17 divides by zero, while the integrand can be defined. -/
theorem rubi477r17_fails (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (env : String → 𝕜)
    (hcs : ∀ c ∈ rule17.conditions, CondF I P env c) (he : env "e" = 0)
    (hF : ∀ᶠ v in 𝓝 (0 : 𝕜), DefinedF I P (Function.update env "x" v)
      rule17.body) :
    ¬AntiderivRecHoldsF I P "x" rule17.conditions
      rule17.body rule17.result
      rule17.integrals := by
  intro h
  have h0 : ¬P.powDefined (0 : 𝕜) (-1) := fun h => K.ne_zero _ _ h rfl
  have h1 := ((h env hcs 0 hF).2 (fun _ v => evalF I P (Function.update env "x" 0)
    (rule17.integrals.map Prod.snd).head! * v) (by
      intro i hi
      simp only [rule17, List.mem_singleton] at hi
      subst hi
      simpa [rule17] using (hasDerivAt_id' (0 : 𝕜)).const_mul
        _)).1.self_of_nhds
  simp [rule17, DefinedF, evalF, recEnv, he, h0] at h1

/-- 4.7.7 #17 fails at `F = 2`, `b = c = 1`, `d = 0`, `n = 3`, `a = e = 0`: the result divides by
`e`. -/
theorem rule17_fractional_counterexample_real : ¬rule17.HoldsF .real := by
  let env : String → ℝ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 0 else if s = "n" then 3 else 0
  refine rubi477r17_fails Interp.real PowerExt.real PowerCalc.real env ?_ (by simp [env]) ?_
  · have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [rule17, CondF, DefinedF, evalF, PowerExt.real, Interp.real, env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℝ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
    exact ⟨Or.inl (i2.imp fun _ h => h.1), i2⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExt.real.powDefined 2 v := Or.inl two_pos
    have hz : (1 / Real.cos 0) ≠ 0 := by simp
    have h3 := PowerCalc.real.int_defined _ (3) hz
    push_cast at h3
    simp [rule17, DefinedF, evalF, env, Function.update, Interp.real, Fn.sec]
    exact ⟨h2, by simpa using h3⟩

/-- 4.7.7 #17 fails over `ℂ` at `F = 2`, `b = c = 1`, `d = 0`, `n = 3`, `a = e = 0`: the result
  divides by
`e`. -/
theorem rule17_fractional_counterexample_complex : ¬rule17.HoldsF .complex :=
  by
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 0 else if s = "n" then 3 else 0
  refine rubi477r17_fails Interp.complex PowerExt.complex PowerCalc.complex env ?_ (by simp [env])
    ?_
  · have hl : Complex.log 2 ≠ 0 := log_two_ne
    simp [rule17, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex,
      env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℂ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
    exact ⟨Or.inl (i2.imp fun _ h => h.1), i2⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExt.complex.powDefined 2 v := Or.inl (Or.inl (by norm_num))
    have hz : (1 / Complex.cos 0) ≠ 0 := by simp
    have h3 := PowerCalc.complex.int_defined _ (3) hz
    push_cast at h3
    simp [rule17, DefinedF, evalF, env, Function.update, Interp.complex,
      FnC.sec]
    exact ⟨h2, by simpa using h3⟩

omit [CharZero 𝕜] in
/-- With `e = 0` the result of 4.7.7 #18 divides by zero, while the integrand can be defined. -/
theorem rubi477r18_fails (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (env : String → 𝕜)
    (hcs : ∀ c ∈ rule18.conditions, CondF I P env c) (he : env "e" = 0)
    (hF : ∀ᶠ v in 𝓝 (0 : 𝕜), DefinedF I P (Function.update env "x" v)
      rule18.body) :
    ¬AntiderivRecHoldsF I P "x" rule18.conditions
      rule18.body rule18.result
      rule18.integrals := by
  intro h
  have h0 : ¬P.powDefined (0 : 𝕜) (-1) := fun h => K.ne_zero _ _ h rfl
  have h1 := ((h env hcs 0 hF).2 (fun _ v => evalF I P (Function.update env "x" 0)
    (rule18.integrals.map Prod.snd).head! * v) (by
      intro i hi
      simp only [rule18, List.mem_singleton] at hi
      subst hi
      simpa [rule18] using (hasDerivAt_id' (0 : 𝕜)).const_mul
        _)).1.self_of_nhds
  simp [rule18, DefinedF, evalF, recEnv, he, h0] at h1

/-- 4.7.7 #18 fails at `F = 2`, `b = c = 1`, `d = 1`, `n = 3`, `a = e = 0`: the result divides by
`e`. -/
theorem rule18_fractional_counterexample_real : ¬rule18.HoldsF .real := by
  let env : String → ℝ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then 3 else 0
  refine rubi477r18_fails Interp.real PowerExt.real PowerCalc.real env ?_ (by simp [env]) ?_
  · have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [rule18, CondF, DefinedF, evalF, PowerExt.real, Interp.real, env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℝ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
    exact ⟨Or.inl (i2.imp fun _ h => h.1), i2⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExt.real.powDefined 2 v := Or.inl two_pos
    have hs : Real.sin 1 ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'
    have hz : 1 / Real.sin 1 ≠ 0 := one_div_ne_zero hs
    have h3 := PowerCalc.real.int_defined _ (3) hz
    push_cast at h3
    simp [rule18, DefinedF, evalF, env, Function.update, Interp.real, Fn.csc]
    exact ⟨h2, hs, by simpa using h3⟩

/-- 4.7.7 #18 fails over `ℂ` at `F = 2`, `b = c = 1`, `d = 1`, `n = 3`, `a = e = 0`: the result
  divides by
`e`. -/
theorem rule18_fractional_counterexample_complex : ¬rule18.HoldsF .complex :=
  by
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then 3 else 0
  refine rubi477r18_fails Interp.complex PowerExt.complex PowerCalc.complex env ?_ (by simp [env])
    ?_
  · have hl : Complex.log 2 ≠ 0 := log_two_ne
    simp [rule18, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex,
      env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℂ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
    exact ⟨Or.inl (i2.imp fun _ h => h.1), i2⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExt.complex.powDefined 2 v := Or.inl (Or.inl (by norm_num))
    have hs : Complex.sin 1 ≠ 0 := sin_one_ne
    have hz : 1 / Complex.sin 1 ≠ 0 := one_div_ne_zero hs
    have h3 := PowerCalc.complex.int_defined _ (3) hz
    push_cast at h3
    simp [rule18, DefinedF, evalF, env, Function.update, Interp.complex,
      FnC.csc]
    exact ⟨h2, hs, by simpa using h3⟩

end

end OSR.Rubi.S4_7_7
