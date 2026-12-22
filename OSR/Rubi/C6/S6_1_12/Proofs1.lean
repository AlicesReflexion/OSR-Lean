module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rubi.C6.S6_1_12.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.CarriedIntegrand

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_1_12

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.lp37Reciprocal_readNeg _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_add_two
open OSR OSR.Calculus Filter Topology

theorem rule5_source_real : rule5_source.Holds .real := by
  apply Toolkit.invert rule5_source.body (rule5_source.integrals[0]!).2
  intro env guards w hw
  have gn := guards _ (show rule5_source.conditions[0]! ∈ rule5_source.conditions by simp [rule5_source])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq _ _).1 hkn
  have gnegative := guards _ (show rule5_source.conditions[1]! ∈ rule5_source.conditions by simp [rule5_source])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, Interp.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gp := guards _ (show rule5_source.conditions[2]! ∈ rule5_source.conditions by simp [rule5_source])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq _ _).1 hkp
  simp [rule5_source, Defined, eval, Interp.real, en, ep, hn] at hw ⊢
  tauto

theorem rule6_source_real : rule6_source.Holds .real := by
  apply Toolkit.invert rule6_source.body (rule6_source.integrals[0]!).2
  intro env guards w hw
  have gn := guards _ (show rule6_source.conditions[0]! ∈ rule6_source.conditions by simp [rule6_source])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq _ _).1 hkn
  have gnegative := guards _ (show rule6_source.conditions[1]! ∈ rule6_source.conditions by simp [rule6_source])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, Interp.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gp := guards _ (show rule6_source.conditions[2]! ∈ rule6_source.conditions by simp [rule6_source])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq _ _).1 hkp
  simp [rule6_source, Defined, eval, Interp.real, en, ep, hn] at hw ⊢
  tauto

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule21_real : rule21.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule21.conditions rule21.body rule21.result rule21.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | k_n
  · exfalso; have h := hF.self_of_nhds; simp [rule21, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule21, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rule21, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto | (trace_state; sorry))
  · exact Eventually.of_forall fun w => by simp [rule21, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
  · simp only [rule21, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rule21, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hb
    have hfun : (fun w => eval Interp.real (recEnv env (rule21.integrals.map (·.1)) Φ "x" w) rule21.result) =
        fun w => eval Interp.real env (.app1 .sinh (.var "c")) * Φ "I1" w + eval Interp.real env (.app1 .cosh (.var "c")) * Φ "I2" w := by
      funext w; simp [rule21, eval, recEnv, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule21, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    simp only [Real.sinh_add, Real.cosh_add]
    ring

theorem rule22_real : rule22.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule22.conditions rule22.body rule22.result rule22.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | k_n
  · exfalso; have h := hF.self_of_nhds; simp [rule22, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule22, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rule22, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto | (trace_state; sorry))
  · exact Eventually.of_forall fun w => by simp [rule22, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
  · simp only [rule22, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rule22, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hb
    have hfun : (fun w => eval Interp.real (recEnv env (rule22.integrals.map (·.1)) Φ "x" w) rule22.result) =
        fun w => eval Interp.real env (.app1 .cosh (.var "c")) * Φ "I1" w + eval Interp.real env (.app1 .sinh (.var "c")) * Φ "I2" w := by
      funext w; simp [rule22, eval, recEnv, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule22, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    simp only [Real.sinh_add, Real.cosh_add]
    ring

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
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule1, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule1, Defined, eval, recEnv, Interp.real, i2, im1]
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule1, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rule1_complex : rule1.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule1.conditions rule1.body rule1.result rule1.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule1, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule1, Defined, eval, recEnv, Interp.complex, i2, im1]
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule1, eval, recEnv, Interp.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rule2_real : rule2.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule2.conditions rule2.body rule2.result rule2.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule2, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule2, Defined, eval, recEnv, Interp.real, i2, im1]
  · simp only [rule2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule2, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rule2_complex : rule2.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule2.conditions rule2.body rule2.result rule2.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule2, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule2, Defined, eval, recEnv, Interp.complex, i2, im1]
  · simp only [rule2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule2, eval, recEnv, Interp.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rule9_real : rule9.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule9.conditions rule9.body rule9.result rule9.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule9, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule9, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule9, Defined, eval, recEnv, Interp.real, i2, im1]
  · simp only [rule9, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule9, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rule9_complex : rule9.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule9.conditions rule9.body rule9.result rule9.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule9, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule9, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule9, Defined, eval, recEnv, Interp.complex, i2, im1]
  · simp only [rule9, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule9, eval, recEnv, Interp.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rule10_real : rule10.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule10.conditions rule10.body rule10.result rule10.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule10, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule10, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule10, Defined, eval, recEnv, Interp.real, i2, im1]
  · simp only [rule10, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule10, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rule10_complex : rule10.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule10.conditions rule10.body rule10.result rule10.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule10, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule10, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule10, Defined, eval, recEnv, Interp.complex, i2, im1]
  · simp only [rule10, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule10, eval, recEnv, Interp.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem rule21_complex : rule21.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule21.conditions
    rule21.body rule21.result rule21.integrals
  refine antiderivRec_lin2_def (I := Interp.complex) _
    ((rule21.integrals[0]!).2) ((rule21.integrals[1]!).2)
    (.app1 .sinh (.var "c")) (.app1 .cosh (.var "c")) (by decide) (by decide) ?_
  intro env _ t hF
  refine ⟨by simp [Defined, Interp.complex], by simp [Defined, Interp.complex], ?_, ?_, ?_⟩
  · filter_upwards [hF] with w hw
    simpa [rule21, Defined, Interp.complex] using hw
  · filter_upwards [hF] with w hw
    simpa [rule21, Defined, Interp.complex] using hw
  · simp [rule21, eval, Interp.complex, Complex.sinh_add]
    ring

theorem rule22_complex : rule22.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule22.conditions
    rule22.body rule22.result rule22.integrals
  refine antiderivRec_lin2_def (I := Interp.complex) _
    ((rule22.integrals[0]!).2) ((rule22.integrals[1]!).2)
    (.app1 .cosh (.var "c")) (.app1 .sinh (.var "c")) (by decide) (by decide) ?_
  intro env _ t hF
  refine ⟨by simp [Defined, Interp.complex], by simp [Defined, Interp.complex], ?_, ?_, ?_⟩
  · filter_upwards [hF] with w hw
    simpa [rule22, Defined, Interp.complex] using hw
  · filter_upwards [hF] with w hw
    simpa [rule22, Defined, Interp.complex] using hw
  · simp [rule22, eval, Interp.complex, Complex.cosh_add]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.12 #19: splitting into two integrals. -/
theorem rubi6112r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule21.conditions
      rule21.body rule21.result
      rule21.integrals := by
  intro env _ t hF
  simp [rule21, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hdh2 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hdh3 : I.fnDefined Op1.cosh c := fc.cosh_def _
  have hdh4 : I.fnDefined Op1.sinh c := fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.hadd (c + d * P.pow t n) c (d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  have hsc2 := fc.hsq (d * P.pow t n)
  generalize I.fn Op1.sinh (d * P.pow t n) = sh2 at *
  generalize I.fn Op1.cosh (d * P.pow t n) = ch2 at *
  have hsc4 := fc.hsq c
  generalize I.fn Op1.sinh c = sh3 at *
  generalize I.fn Op1.cosh c = ch3 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rule21_fractional_real : rule21.HoldsF .real :=
  rubi6112r19_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule21_fractional_complex : rule21.HoldsF .complex :=
  rubi6112r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.12 #20: splitting into two integrals. -/
theorem rubi6112r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule22.conditions
      rule22.body rule22.result
      rule22.integrals := by
  intro env _ t hF
  simp [rule22, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hdh2 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hdh3 : I.fnDefined Op1.cosh c := fc.cosh_def _
  have hdh4 : I.fnDefined Op1.sinh c := fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.hadd (c + d * P.pow t n) c (d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  have hsc2 := fc.hsq (d * P.pow t n)
  generalize I.fn Op1.sinh (d * P.pow t n) = sh2 at *
  generalize I.fn Op1.cosh (d * P.pow t n) = ch2 at *
  have hsc4 := fc.hsq c
  generalize I.fn Op1.sinh c = sh3 at *
  generalize I.fn Op1.cosh c = ch3 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rule22_fractional_real : rule22.HoldsF .real :=
  rubi6112r20_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule22_fractional_complex : rule22.HoldsF .complex :=
  rubi6112r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.1.12 #7: splitting into two integrals. -/
theorem rubi6112r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule9.conditions
      rule9.body rule9.result
      rule9.integrals := by
  intro env _ t hF
  simp [rule9, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hb1 hb2 h1 h2
  have hx1 := fc.exp_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rule9_fractional_real : rule9.HoldsF .real :=
  rubi6112r7_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  rubi6112r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.1.12 #8: splitting into two integrals. -/
theorem rubi6112r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule10.conditions
      rule10.body rule10.result
      rule10.integrals := by
  intro env _ t hF
  simp [rule10, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 h1 h2
  have hx1 := fc.exp_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rule10_fractional_real : rule10.HoldsF .real :=
  rubi6112r8_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule10_fractional_complex : rule10.HoldsF .complex :=
  rubi6112r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule15_fractional_real : rule15.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule16_fractional_real : rule16.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule13_fractional_real : CRule.HoldsF rule13 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 2) rfl)

theorem rule13_fractional_complex : CRule.HoldsF rule13 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 2) rfl)

theorem rule14_fractional_real : CRule.HoldsF rule14 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 2) rfl)

theorem rule14_fractional_complex : CRule.HoldsF rule14 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 2) rfl)

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule23_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule23.x rule23.conditions rule23.body rule23.result
      rule23.integrals rule23.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self))))) (.var rfl) (by decide))

theorem rule23_fractional_real : CRule.HoldsF rule23 .real :=
  rule23_substF PowerCalc.real PowerAlg.real

theorem rule23_fractional_complex : CRule.HoldsF rule23 .complex :=
  rule23_substF PowerCalc.complex PowerAlg.complex

theorem rule24_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule24.x rule24.conditions rule24.body rule24.result
      rule24.integrals rule24.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self))))) (.var rfl) (by decide))

theorem rule24_fractional_real : CRule.HoldsF rule24 .real :=
  rule24_substF PowerCalc.real PowerAlg.real

theorem rule24_fractional_complex : CRule.HoldsF rule24 .complex :=
  rule24_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S6_1_12
