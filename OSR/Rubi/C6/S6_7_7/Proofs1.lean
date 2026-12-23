module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C6.S6_7_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.General
public import OSR.Toolkit.Hyperbolic
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MiscellaneousHyperbolic
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_7

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_7_r5 with non-degeneracy conditions (numerically checked) -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_6_7_7_r5_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sinh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .sinh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app1 .sinh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.int (-1)))))
  independent := ["F", "a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.var "n") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0)]
  priority := 9827
  description := "RUBI 6.7.7 #5"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:5" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#5"

end

section
open Lean.Parser.Tactic
macro_rules
| `(tactic| miscSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {K : Type} [RCLike K]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_7_r6 with non-degeneracy conditions (numerically checked) -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_6_7_7_r6_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app1 .sinh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.int (-1)))))
  independent := ["F", "a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.var "n") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0)]
  priority := 9828
  description := "RUBI 6.7.7 #6"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:6" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#6"

end

section
open Lean.Parser.Tactic
macro_rules
| `(tactic| miscSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {K : Type} [RCLike K]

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

theorem rule26_real : rule26.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule26.conditions rule26.body rule26.result rule26.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule26, Defined, eval, Interp.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0)) (by simp [rule26])
    simp [Cond.Holds, Defined, eval] at h; linear_combination h
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule26])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [Interp.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hv : ∀ w : ℝ, env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := fun w => by ring
  have hc1 : ∀ w : ℝ, Real.cosh (env "d" + env "e" * w) = 2 * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 - 1 := by
    intro w; rw [hv, Real.cosh_two_mul]; linear_combination -Real.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hc2 : ∀ w : ℝ, Real.cosh (env "d" + env "e" * w) = 2 * Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 + 1 := by
    intro w; rw [hv, Real.cosh_two_mul]; linear_combination Real.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hs1 : ∀ w : ℝ, Real.sinh (env "d" + env "e" * w) = 2 * Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := by
    intro w; rw [hv, Real.sinh_two_mul]
  have hfac : ∀ w : ℝ, env "f" + env "g" * Real.cosh (env "d" + env "e" * w) = 2 * env "g" * (Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)) := by
    intro w; rw [hfg, hc1]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule26, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
    simp [rule26, Defined, eval, Interp.real, i2, im1, hk_n, n2, hq] at hw ⊢
    rw [hfac] at hw
    refine ⟨hw.1, ?_⟩
    intro hk h0
    first
      | (exact (hw.2 (by omega)) (by rw [h0]; simp))
      | (exact (hw.2 (by omega)) (by rw [show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from h0]; simp))
      | (apply hw.2 (by omega); rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [hs1]
         rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [show (env "d" + env "e" * w) = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from (by
           rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Real.sinh_eq_zero] at h0
           rcases h0 with h0 | h0
           · exact h0
           · exact absurd h0 (Real.cosh_pos _).ne')]; ring)
      | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule26, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n2] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    first | exact hw.2 (by omega) (by ring) | (simp at hw; omega) | (trace_state; sorry)
  · simp only [rule26, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rule26, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n2, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    rw [hfac]
    have hne := ht.2 hn0
    rw [hfac] at hne
    have hc0 : Real.cosh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) ≠ 0 := fun h => hne (by rw [h]; ring)
    rw [mul_zpow, mul_zpow, mul_zpow, show (2 : ℤ) * kn = kn + kn by ring, zpow_add₀ hc0]
    ring

theorem rule26_complex : rule26.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule26.conditions rule26.body rule26.result rule26.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule26, Defined, eval, Interp.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0)) (by simp [rule26])
    simp [Cond.Holds, Defined, eval] at h; linear_combination h
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule26])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [Interp.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hv : ∀ w : ℂ, env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := fun w => by ring
  have hc1 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 - 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination -Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hc2 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 + 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hs1 : ∀ w : ℂ, Complex.sinh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := by
    intro w; rw [hv, Complex.sinh_two_mul]
  have hfac : ∀ w : ℂ, env "f" + env "g" * Complex.cosh (env "d" + env "e" * w) = 2 * env "g" * (Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)) := by
    intro w; rw [hfg, hc1]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule26, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
    simp [rule26, Defined, eval, Interp.complex, i2, im1, hk_n, n2, hq] at hw ⊢
    rw [hfac] at hw
    refine ⟨hw.1, ?_⟩
    intro hk h0
    first
      | (exact (hw.2 (by omega)) (by rw [h0]; simp))
      | (exact (hw.2 (by omega)) (by rw [show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from h0]; simp))
      | (apply hw.2 (by omega); rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [hs1]
         rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [show (env "d" + env "e" * w) = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from (by
           rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Complex.sinh_eq_zero] at h0
           rcases h0 with h0 | h0
           · exact h0
           · exact absurd h0 (Complex.cosh_pos _).ne')]; ring)
      | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule26, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n2] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    first | exact hw.2 (by omega) (by ring) | (simp at hw; omega) | (trace_state; sorry)
  · simp only [rule26, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rule26, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n2, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    rw [hfac]
    have hne := ht.2 hn0
    rw [hfac] at hne
    have hc0 : Complex.cosh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) ≠ 0 := fun h => hne (by rw [h]; ring)
    rw [mul_zpow, mul_zpow, mul_zpow, show (2 : ℤ) * kn = kn + kn by ring, zpow_add₀ hc0]
    ring

theorem rule27_real : rule27.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule27.conditions rule27.body rule27.result rule27.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule27, Defined, eval, Interp.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = -env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.var "g")) (.int 0)) (by simp [rule27])
    simp [Cond.Holds, Defined, eval] at h; linear_combination h
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule27])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [Interp.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hv : ∀ w : ℝ, env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := fun w => by ring
  have hc1 : ∀ w : ℝ, Real.cosh (env "d" + env "e" * w) = 2 * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 - 1 := by
    intro w; rw [hv, Real.cosh_two_mul]; linear_combination -Real.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hc2 : ∀ w : ℝ, Real.cosh (env "d" + env "e" * w) = 2 * Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 + 1 := by
    intro w; rw [hv, Real.cosh_two_mul]; linear_combination Real.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hs1 : ∀ w : ℝ, Real.sinh (env "d" + env "e" * w) = 2 * Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := by
    intro w; rw [hv, Real.sinh_two_mul]
  have hfac : ∀ w : ℝ, env "f" + env "g" * Real.cosh (env "d" + env "e" * w) = 2 * env "g" * (Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)) := by
    intro w; rw [hfg, hc2]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule27, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
    simp [rule27, Defined, eval, Interp.real, i2, im1, hk_n, n2, hq] at hw ⊢
    rw [hfac] at hw
    refine ⟨hw.1, ?_⟩
    intro hk h0
    first
      | (exact (hw.2 (by omega)) (by rw [h0]; simp))
      | (exact (hw.2 (by omega)) (by rw [show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from h0]; simp))
      | (apply hw.2 (by omega); rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [hs1]
         rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [show (env "d" + env "e" * w) = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from (by
           rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Real.sinh_eq_zero] at h0
           rcases h0 with h0 | h0
           · exact h0
           · exact absurd h0 (Real.cosh_pos _).ne')]; ring)
      | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule27, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n2] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    first | exact hw.2 (by omega) (by ring) | (simp at hw; omega) | (trace_state; sorry)
  · simp only [rule27, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rule27, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n2, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    rw [hfac]
    have hne := ht.2 hn0
    rw [hfac] at hne
    have hc0 : Real.sinh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) ≠ 0 := fun h => hne (by rw [h]; ring)
    rw [mul_zpow, mul_zpow, mul_zpow, show (2 : ℤ) * kn = kn + kn by ring, zpow_add₀ hc0]
    ring

theorem rule27_complex : rule27.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule27.conditions rule27.body rule27.result rule27.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule27, Defined, eval, Interp.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = -env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.var "g")) (.int 0)) (by simp [rule27])
    simp [Cond.Holds, Defined, eval] at h; linear_combination h
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule27])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [Interp.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hv : ∀ w : ℂ, env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := fun w => by ring
  have hc1 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 - 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination -Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hc2 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 + 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hs1 : ∀ w : ℂ, Complex.sinh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := by
    intro w; rw [hv, Complex.sinh_two_mul]
  have hfac : ∀ w : ℂ, env "f" + env "g" * Complex.cosh (env "d" + env "e" * w) = 2 * env "g" * (Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)) := by
    intro w; rw [hfg, hc2]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule27, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
    simp [rule27, Defined, eval, Interp.complex, i2, im1, hk_n, n2, hq] at hw ⊢
    rw [hfac] at hw
    refine ⟨hw.1, ?_⟩
    intro hk h0
    first
      | (exact (hw.2 (by omega)) (by rw [h0]; simp))
      | (exact (hw.2 (by omega)) (by rw [show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from h0]; simp))
      | (apply hw.2 (by omega); rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [hs1]
         rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [show (env "d" + env "e" * w) = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from (by
           rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Complex.sinh_eq_zero] at h0
           rcases h0 with h0 | h0
           · exact h0
           · exact absurd h0 (Complex.cosh_pos _).ne')]; ring)
      | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule27, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n2] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    first | exact hw.2 (by omega) (by ring) | (simp at hw; omega) | (trace_state; sorry)
  · simp only [rule27, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rule27, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n2, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    rw [hfac]
    have hne := ht.2 hn0
    rw [hfac] at hne
    have hc0 : Complex.sinh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) ≠ 0 := fun h => hne (by rw [h]; ring)
    rw [mul_zpow, mul_zpow, mul_zpow, show (2 : ℤ) * kn = kn + kn by ring, zpow_add₀ hc0]
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule1_real : rule1.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule1.conditions rule1.body rule1.result
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rule1, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.real] using hn⟩
  have hcb := Toolkit.int_valued_const hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hcd := hc _ (List.mem_singleton_self _)
  simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at hcd
  obtain ⟨hF0, hD⟩ := hcd
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hD' := hD
  rw [hbc2] at hD
  have he : env "e" ≠ 0 := by intro h; apply hD; rw [h]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule1, Defined, eval, Interp.real, i2, im1, hlin, hk0] at hw ⊢
    first | tauto | (simp_all; done) | (trace_state; sorry)
  · simp [rule1, eval, Interp.real, i2, im1, hlin, hk0, hbc, hbc2]
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    refine HasDerivAt.congr_deriv (by
      first
        | exact (((Real.hasDerivAt_cosh _).comp t hu).const_mul _).mul_const _
        | exact (((Real.hasDerivAt_sinh _).comp t hu).const_mul _).mul_const _) ?_
    field_simp

theorem rule2_real : rule2.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule2.conditions rule2.body rule2.result
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rule2, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.real] using hn⟩
  have hcb := Toolkit.int_valued_const hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hcd := hc _ (List.mem_singleton_self _)
  simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at hcd
  obtain ⟨hF0, hD⟩ := hcd
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hD' := hD
  rw [hbc2] at hD
  have he : env "e" ≠ 0 := by intro h; apply hD; rw [h]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule2, Defined, eval, Interp.real, i2, im1, hlin, hk0] at hw ⊢
    first | tauto | (simp_all; done) | (trace_state; sorry)
  · simp [rule2, eval, Interp.real, i2, im1, hlin, hk0, hbc, hbc2]
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    refine HasDerivAt.congr_deriv (by
      first
        | exact (((Real.hasDerivAt_sinh _).comp t hu).const_mul _).mul_const _
        | exact (((Real.hasDerivAt_cosh _).comp t hu).const_mul _).mul_const _) ?_
    field_simp

theorem rule3_real : rule3.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule3.conditions rule3.body rule3.result rule3.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule3, Defined, eval, Interp.real, hk_n] at h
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
    simp only [rule3, Defined] at hw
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
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule3, Defined, eval, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · filter_upwards [hF] with w hw
    simp [rule3, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule3, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sinh _).comp t hu
    have hC := (Real.hasDerivAt_cosh _).comp t hu
    have hP := (hasDerivAt_zpow (kn - 1) _ (Or.inr (by omega))).comp t hS
    refine HasDerivAt.congr_deriv ((((hC.const_mul _).mul hP).mul_const _).add ((hΦ.const_mul _).neg)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    have e1 : Real.sinh (env "d" + env "e" * t) ^ (kn - 1) = Real.sinh (env "d" + env "e" * t) ^ (kn - 2) * Real.sinh (env "d" + env "e" * t) := by
      rw [show kn - 1 = (kn - 2) + 1 by ring, zpow_add' (Or.inr (Or.inl (by omega))), zpow_one]
    have e2 : Real.sinh (env "d" + env "e" * t) ^ kn = Real.sinh (env "d" + env "e" * t) ^ (kn - 2) * Real.sinh (env "d" + env "e" * t) ^ 2 := by
      conv_lhs => rw [show kn = (kn - 2) + 2 by ring]
      rw [zpow_add' (Or.inr (Or.inl (by omega)))]; norm_cast
    rw [show kn - 1 - 1 = kn - 2 by ring, e1, e2]
    generalize Real.sinh (env "d" + env "e" * t) ^ (kn - 2) = P
    push_cast
    generalize Real.sinh (env "d" + env "e" * t) = S at *
    generalize Real.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*P*((kn:ℝ) - 1)) * hr

theorem rule4_real : rule4.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule4.conditions rule4.body rule4.result rule4.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule4, Defined, eval, Interp.real, hk_n] at h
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
    simp only [rule4, Defined] at hw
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
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule4, Defined, eval, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · filter_upwards [hF] with w hw
    simp [rule4, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule4, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sinh _).comp t hu
    have hC := (Real.hasDerivAt_cosh _).comp t hu
    have hB : Real.cosh (env "d" + env "e" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hP := (hasDerivAt_zpow (kn - 1) _ (Or.inr (by omega))).comp t hC
    refine HasDerivAt.congr_deriv ((((hS.const_mul _).mul hP).mul_const _).add (hΦ.const_mul _)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_neg, zpow_one, zpow_ofNat]
    have hP0 : Real.cosh (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Real.cosh (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Real.sinh (env "d" + env "e" * t) = S at *
    generalize Real.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (-K*((kn:ℝ) - 1)) * hr

theorem rule7_real : rule7.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule7.conditions rule7.body rule7.result rule7.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule7, Defined, eval, Interp.real, hk_n] at h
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
    simp only [rule7, Defined] at hw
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
  have hcm := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, Interp.real, hkn] at hcm
  have hk2 : kn ≠ -2 := by intro h; apply hcm; rw [h]; norm_num
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule7, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule7, Defined, eval, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hu0 : ¬ (env "d" + env "e" * w) = 0 := hw.2 (by omega)
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · filter_upwards [hF] with w hw
    simp [rule7, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0] at hw ⊢
    have hu0 : ¬ (env "d" + env "e" * w) = 0 := hw.2 (by omega)
    have hch : ¬ Real.cosh (env "d" + env "e" * w) = 0 := (Real.cosh_pos _).ne'
    tauto
  · simp only [rule7, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule7, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sinh _).comp t hu
    have hC := (Real.hasDerivAt_cosh _).comp t hu
    have hB : Real.sinh (env "d" + env "e" * t) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; exact ht.2 (by omega) h
    have hP := (hasDerivAt_zpow (kn + 1) _ (Or.inl hB)).comp t hS
    refine HasDerivAt.congr_deriv ((((hC.const_mul _).mul hP).mul_const _).add ((hΦ.const_mul _).neg)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have r3 : (kn : ℝ) + 2 ≠ 0 := by norm_cast; omega
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_neg, zpow_one, zpow_ofNat]
    have hP0 : Real.sinh (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Real.sinh (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Real.sinh (env "d" + env "e" * t) = S at *
    generalize Real.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*((kn:ℝ) + 1)) * hr

end

section
open OSR OSR.Calculus Filter Topology

theorem rule1_complex : rule1.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule1.conditions rule1.body rule1.result
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rule1, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.complex] using hn⟩
  have hcb := Toolkit.slope_zero_of_eventually_integer hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hcd := hc _ (List.mem_singleton_self _)
  simp [Cond.Holds, Defined, eval, Interp.complex, i2] at hcd
  obtain ⟨hF0, hD⟩ := hcd
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hD' := hD
  rw [hbc2] at hD
  have he : env "e" ≠ 0 := by intro h; apply hD; rw [h]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule1, Defined, eval, Interp.complex, i2, im1, hlin, hk0] at hw ⊢
    tauto
  · simp [rule1, eval, Interp.complex, i2, im1, hlin, hk0, hbc, hbc2]
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    refine HasDerivAt.congr_deriv (by
      exact (((Complex.hasDerivAt_cosh _).comp t hu).const_mul _).mul_const _) ?_
    field_simp

theorem rule2_complex : rule2.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule2.conditions rule2.body rule2.result
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rule2, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.complex] using hn⟩
  have hcb := Toolkit.slope_zero_of_eventually_integer hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hcd := hc _ (List.mem_singleton_self _)
  simp [Cond.Holds, Defined, eval, Interp.complex, i2] at hcd
  obtain ⟨hF0, hD⟩ := hcd
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hD' := hD
  rw [hbc2] at hD
  have he : env "e" ≠ 0 := by intro h; apply hD; rw [h]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule2, Defined, eval, Interp.complex, i2, im1, hlin, hk0] at hw ⊢
    tauto
  · simp [rule2, eval, Interp.complex, i2, im1, hlin, hk0, hbc, hbc2]
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    refine HasDerivAt.congr_deriv (by
      exact (((Complex.hasDerivAt_sinh _).comp t hu).const_mul _).mul_const _) ?_
    field_simp

theorem rule3_complex : rule3.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule3.conditions rule3.body rule3.result rule3.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule3, Defined, eval, Interp.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rule3, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.complex] using hn⟩
  have hcb := Toolkit.slope_zero_of_eventually_integer hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Cond.Holds, Defined, eval, Interp.complex, i2] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Cond.Holds, Defined, eval, Interp.complex, hkn] at hcn
  have hkb : 1 < kn := by exact_mod_cast hcn
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule3, Defined, eval, Interp.complex, hk_n, n2, hlin, hk0] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rule3, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n1, hlin, hk0] at hw ⊢
    tauto
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule3, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n1, n2, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Complex.hasDerivAt_sinh _).comp t hu
    have hC := (Complex.hasDerivAt_cosh _).comp t hu
    have hP := (hasDerivAt_zpow (kn - 1) _ (Or.inr (by omega))).comp t hS
    refine HasDerivAt.congr_deriv ((((hC.const_mul _).mul hP).mul_const _).add ((hΦ.const_mul _).neg)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℂ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℂ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℂ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    have e1 : Complex.sinh (env "d" + env "e" * t) ^ (kn - 1) = Complex.sinh (env "d" + env "e" * t) ^ (kn - 2) * Complex.sinh (env "d" + env "e" * t) := by
      rw [show kn - 1 = (kn - 2) + 1 by ring, zpow_add' (Or.inr (Or.inl (by omega))), zpow_one]
    have e2 : Complex.sinh (env "d" + env "e" * t) ^ kn = Complex.sinh (env "d" + env "e" * t) ^ (kn - 2) * Complex.sinh (env "d" + env "e" * t) ^ 2 := by
      conv_lhs => rw [show kn = (kn - 2) + 2 by ring]
      rw [zpow_add' (Or.inr (Or.inl (by omega)))]; norm_cast
    rw [show kn - 1 - 1 = kn - 2 by ring, e1, e2]
    generalize Complex.sinh (env "d" + env "e" * t) ^ (kn - 2) = P
    push_cast
    generalize Complex.sinh (env "d" + env "e" * t) = S at *
    generalize Complex.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*P*((kn:ℂ) - 1)) * hr

theorem rule4_complex : rule4.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule4.conditions rule4.body rule4.result rule4.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule4, Defined, eval, Interp.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rule4, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.complex] using hn⟩
  have hcb := Toolkit.slope_zero_of_eventually_integer hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Cond.Holds, Defined, eval, Interp.complex, i2] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Cond.Holds, Defined, eval, Interp.complex, hkn] at hcn
  have hkb : 1 < kn := by exact_mod_cast hcn
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule4, Defined, eval, Interp.complex, hk_n, n2, hlin, hk0] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rule4, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n1, hlin, hk0] at hw ⊢
    tauto
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule4, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n1, n2, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Complex.hasDerivAt_sinh _).comp t hu
    have hC := (Complex.hasDerivAt_cosh _).comp t hu
    have hP := (hasDerivAt_zpow (kn - 1) _ (Or.inr (by omega))).comp t hC
    refine HasDerivAt.congr_deriv ((((hS.const_mul _).mul hP).mul_const _).add (hΦ.const_mul _)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℂ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℂ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℂ) + -1 ≠ 0 := by norm_cast; omega
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    have e1 : Complex.cosh (env "d" + env "e" * t) ^ (kn - 1) = Complex.cosh (env "d" + env "e" * t) ^ (kn - 2) * Complex.cosh (env "d" + env "e" * t) := by
      rw [show kn - 1 = (kn - 2) + 1 by ring, zpow_add' (Or.inr (Or.inl (by omega))), zpow_one]
    have e2 : Complex.cosh (env "d" + env "e" * t) ^ kn = Complex.cosh (env "d" + env "e" * t) ^ (kn - 2) * Complex.cosh (env "d" + env "e" * t) ^ 2 := by
      conv_lhs => rw [show kn = (kn - 2) + 2 by ring]
      rw [zpow_add' (Or.inr (Or.inl (by omega)))]; norm_cast
    rw [show kn - 1 - 1 = kn - 2 by ring, e1, e2]
    generalize Complex.cosh (env "d" + env "e" * t) ^ (kn - 2) = P
    push_cast
    generalize Complex.sinh (env "d" + env "e" * t) = S at *
    generalize Complex.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (-K*P*((kn:ℂ) - 1)) * hr

theorem rule7_complex : rule7.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule7.conditions rule7.body rule7.result rule7.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule7, Defined, eval, Interp.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have n3 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rule7, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, Interp.complex] using hn⟩
  have hcb := Toolkit.slope_zero_of_eventually_integer hk
  have hlin : ∀ w : ℂ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Cond.Holds, Defined, eval, Interp.complex, i2] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Cond.Holds, Defined, eval, Interp.complex, hkn] at hcn
  have hkb : kn < -1 := by exact_mod_cast hcn
  have hcm := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, hkn] at hcm
  have hk2 : kn ≠ -2 := by intro h; apply hcm; rw [h]; norm_num
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule7, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule7, Defined, eval, Interp.complex, hk_n, n4, hlin, hk0] at hw ⊢
    have hu0 : Complex.sinh (env "d" + env "e" * w) ≠ 0 := hw.2 (by omega)
    tauto
  · filter_upwards [hF] with w hw
    simp [rule7, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n3, n4, hlin, hk0] at hw ⊢
    have hu0 : Complex.sinh (env "d" + env "e" * w) ≠ 0 := hw.2 (by omega)
    tauto
  · simp only [rule7, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule7, Defined, eval, recEnv, Interp.complex, i2, im1, hk_n, n3, n4, hlin, hk0, hbc, hbc2] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℂ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Complex.hasDerivAt_sinh _).comp t hu
    have hC := (Complex.hasDerivAt_cosh _).comp t hu
    have hB : Complex.sinh (env "d" + env "e" * t) ≠ 0 := ht.2 (by omega)
    have hP := (hasDerivAt_zpow (kn + 1) _ (Or.inl hB)).comp t hS
    refine HasDerivAt.congr_deriv ((((hC.const_mul _).mul hP).mul_const _).add ((hΦ.const_mul _).neg)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℂ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℂ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℂ) + -1 ≠ 0 := by norm_cast; omega
    have r3 : (kn : ℂ) + 2 ≠ 0 := by norm_cast; omega
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_ofNat]
    have hP0 : Complex.sinh (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Complex.sinh (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Complex.sinh (env "d" + env "e" * t) = S at *
    generalize Complex.cosh (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*((kn:ℂ) + 1)) * hr

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi677r8` with the condition `e ≠ 0`. -/
def rule8_nondegenerate : CRule :=
  { rule8 with
    id := rule8.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "n") (.int (-2))] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #8: raising `n` by 2. -/
theorem rubi677r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions
      rule8_nondegenerate.body
        rule8_nondegenerate.result
      rule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule8_nondegenerate, rule8, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d + e * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d + e * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (chain (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (d + e * t)) (n + 2) = P.pow (I.fn Op1.cosh (d + e * t)) n *
    (I.fn Op1.cosh (d + e * t)) ^ 2 :=
    K.pow_shift hbc0 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.cosh (d + e * t)) (n + 1) = P.pow (I.fn Op1.cosh (d + e * t)) n *
    (I.fn Op1.cosh (d + e * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn Op1.cosh (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.fn Op1.cosh (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.fn Op1.cosh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * (n + 2) ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  generalize hw2 : n + 1 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real
  :=
  rubi677r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF
  .complex :=
  rubi677r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi677r15` with the condition `e ≠ 0`. -/
def rule15_nondegenerate : CRule :=
  { rule15 with
    id := rule15.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #15: closed form. -/
theorem rubi677r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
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
  have hbb0 := fc.sech_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sech (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sech (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sech (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (Toolkit.hasDerivAt_interp_sech fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sech (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (Toolkit.hasDerivAt_interp_sech fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (chain (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sech (d + e * t)) (n + (-2)) = P.pow (I.fn Op1.sech (d + e * t)) n /
    (I.fn Op1.sech (d + e * t)) ^ 2 := by
    rw [K.pow_shift hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn Op1.sech (d + e * t)) (n + (-1)) = P.pow (I.fn Op1.sech (d + e * t)) n /
    (I.fn Op1.sech (d + e * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  simp only [fc.sech_eq] at *
  generalize P.pow ((I.fn Op1.cosh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn Op1.cosh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn Op1.cosh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF
  .real :=
  rubi677r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule15_nondegenerate_fractional_complex : rule15_nondegenerate.HoldsF
  .complex :=
  rubi677r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

end

section
open OSR OSR.Calculus

/-- `rubi677r16` with the condition `e ≠ 0`. -/
def rule16_nondegenerate : CRule :=
  { rule16 with
    id := rule16.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #16: closed form. -/
theorem rubi677r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule16_nondegenerate.conditions
      rule16_nondegenerate.body
        rule16_nondegenerate.result := by
  intro env hcs t hF
  simp [rule16_nondegenerate, rule16, CondF,
    DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csch_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csch (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csch (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csch (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (Toolkit.hasDerivAt_interp_csch fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csch (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (Toolkit.hasDerivAt_interp_csch fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (chain (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.csch (d + e * t)) (n + (-2)) = P.pow (I.fn Op1.csch (d + e * t)) n /
    (I.fn Op1.csch (d + e * t)) ^ 2 := by
    rw [K.pow_shift hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn Op1.csch (d + e * t)) (n + (-1)) = P.pow (I.fn Op1.csch (d + e * t)) n /
    (I.fn Op1.csch (d + e * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  simp only [fc.csch_eq] at *
  generalize P.pow ((I.fn Op1.sinh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn Op1.sinh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn Op1.sinh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule16_nondegenerate_fractional_real : rule16_nondegenerate.HoldsF
  .real :=
  rubi677r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule16_nondegenerate_fractional_complex : rule16_nondegenerate.HoldsF
  .complex :=
  rubi677r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

end

section
open OSR OSR.Calculus

/-- `rubi677r17` with the condition `e ≠ 0`. -/
def rule17_nondegenerate : CRule :=
  { rule17 with
    id := rule17.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .gt (.var "n") (.int 1),
    .ne (.var "n") (.int 2)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #17: lowering `n` by 2. -/
theorem rubi677r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule17_nondegenerate.conditions
      rule17_nondegenerate.body
        rule17_nondegenerate.result
      rule17_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule17_nondegenerate, rule17, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sech_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sech (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sech (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sech (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (Toolkit.hasDerivAt_interp_sech fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sech (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (Toolkit.hasDerivAt_interp_sech fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (chain (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sech (d + e * t)) (n + (-2)) = P.pow (I.fn Op1.sech (d + e * t)) n /
    (I.fn Op1.sech (d + e * t)) ^ 2 := by
    rw [K.pow_shift hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn Op1.sech (d + e * t)) (n + (-1)) = P.pow (I.fn Op1.sech (d + e * t)) n /
    (I.fn Op1.sech (d + e * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.sech_eq] at *
  generalize P.pow ((I.fn Op1.cosh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn Op1.cosh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn Op1.cosh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : e ^ 2 * (n + -2) ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  generalize hw2 : n + -1 = w2 at *
  generalize hw3 : n + -2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rule17_nondegenerate_fractional_real : rule17_nondegenerate.HoldsF
  .real :=
  rubi677r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule17_nondegenerate_fractional_complex : rule17_nondegenerate.HoldsF
  .complex :=
  rubi677r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi677r18` with the condition `e ≠ 0`. -/
def rule18_nondegenerate : CRule :=
  { rule18 with
    id := rule18.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .gt (.var "n") (.int 1),
    .ne (.var "n") (.int 2)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #18: lowering `n` by 2. -/
theorem rubi677r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule18_nondegenerate.conditions
      rule18_nondegenerate.body
        rule18_nondegenerate.result
      rule18_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule18_nondegenerate, rule18, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csch_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csch (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csch (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csch (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (Toolkit.hasDerivAt_interp_csch fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csch (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (Toolkit.hasDerivAt_interp_csch fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (chain (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.csch (d + e * t)) (n + (-2)) = P.pow (I.fn Op1.csch (d + e * t)) n /
    (I.fn Op1.csch (d + e * t)) ^ 2 := by
    rw [K.pow_shift hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn Op1.csch (d + e * t)) (n + (-1)) = P.pow (I.fn Op1.csch (d + e * t)) n /
    (I.fn Op1.csch (d + e * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.csch_eq] at *
  generalize P.pow ((I.fn Op1.sinh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn Op1.sinh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn Op1.sinh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : e ^ 2 * (n + -2) ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  generalize hw2 : n + -1 = w2 at *
  generalize hw3 : n + -2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rule18_nondegenerate_fractional_real : rule18_nondegenerate.HoldsF
  .real :=
  rubi677r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule18_nondegenerate_fractional_complex : rule18_nondegenerate.HoldsF
  .complex :=
  rubi677r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem sinh_one_ne : Complex.sinh 1 ≠ 0 := by
  have h : Complex.sinh 1 = ((Real.sinh 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h]
  exact_mod_cast (Real.sinh_pos_iff.2 one_pos).ne'

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #24: a half-angle formula, with an integer power. -/
theorem rubi677r24_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule26.conditions
      rule26.body rule26.result
      rule26.integrals := by
  intro env hcs t hF
  simp [rule26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, -, hb2⟩ := hF
  obtain ⟨he1, ⟨k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hs (x : 𝕜) : f + g * I.fn .cosh (d + e * x) = 2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h1 := (fc.hdouble (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).1
    have h2 := fc.hsq (d * 2⁻¹ + e * x * 2⁻¹)
    rw [h1]
    linear_combination he1 - 2 * g * h2
  simp only [hs] at hb2 ⊢
  have hC (x : 𝕜) (h : P.powDefined (2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) k) :
      g ≠ 0 ∧ I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    constructor <;> intro h1 <;> simp [h1] at h0
  obtain ⟨hg, hC0⟩ := hC t hb2.self_of_nhds
  have e2 : 2 * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  refine ⟨⟨hb1, Filter.Eventually.of_forall fun _ => fc.cosh_def _,
    hb2.mono fun x h => e2 ▸ K.int_defined _ _ (hC x h).2⟩,
    fun Φ h1 => ⟨⟨K.int_defined _ _ two_ne_zero, K.int_defined _ _ hg⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [e2]
  simp only [K.pow_int]
  rw [mul_zpow, mul_zpow, zpow_mul, zpow_ofNat]
  ring

theorem rule26_fractional_real : rule26.HoldsF .real :=
  rubi677r24_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule26_fractional_complex : rule26.HoldsF .complex :=
  rubi677r24_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.7.7 #25: a half-angle formula, with an integer power. -/
theorem rubi677r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule27.conditions
      rule27.body rule27.result
      rule27.integrals := by
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, -, hb2⟩ := hF
  obtain ⟨he1, ⟨k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hs (x : 𝕜) : f + g * I.fn .cosh (d + e * x) = 2 * g * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h1 := (fc.hdouble (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).1
    have h2 := fc.hsq (d * 2⁻¹ + e * x * 2⁻¹)
    rw [h1]
    linear_combination he1
  simp only [hs] at hb2 ⊢
  have hC (x : 𝕜) (h : P.powDefined (2 * g * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) k) :
      g ≠ 0 ∧ I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    constructor <;> intro h1 <;> simp [h1] at h0
  obtain ⟨hg, hC0⟩ := hC t hb2.self_of_nhds
  have e2 : 2 * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  refine ⟨⟨hb1, Filter.Eventually.of_forall fun _ => fc.sinh_def _,
    hb2.mono fun x h => e2 ▸ K.int_defined _ _ (hC x h).2⟩,
    fun Φ h1 => ⟨⟨K.int_defined _ _ two_ne_zero, K.int_defined _ _ hg⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [e2]
  simp only [K.pow_int]
  rw [mul_zpow, mul_zpow, zpow_mul, zpow_ofNat]
  ring

theorem rule27_fractional_real : rule27.HoldsF .real :=
  rubi677r25_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule27_fractional_complex : rule27.HoldsF .complex :=
  rubi677r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.7 #1: closed form. -/
theorem rubi677r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule1.conditions
      rule1.body rule1.result := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, ?_⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add ((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (chain (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).congr_deriv ?_
  clear hb1 hb2
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rule1_fractional_real : rule1.HoldsF .real :=
  rubi677r1_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  rubi677r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

omit [CharZero 𝕜] in
/-- 6.7.7 #2: closed form. -/
theorem rubi677r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule2.conditions
      rule2.body rule2.result := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, ?_⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add ((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (chain (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).congr_deriv ?_
  clear hb1 hb2
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rule2_fractional_real : rule2.HoldsF .real :=
  rubi677r2_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  rubi677r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

/-- 6.7.7 #3: lowering `n` by 2. -/
theorem rubi677r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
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
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d + e * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d + e * x)) (n + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (d + e * v)) hb3.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (chain (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (d + e * t)) (n + (-1)) = P.pow (I.fn Op1.sinh (d + e * t)) n /
    (I.fn Op1.sinh (d + e * t)) ^ 1 := by
    rw [K.pow_shift hb30 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.fn Op1.sinh (d + e * t)) (n + (-2)) = P.pow (I.fn Op1.sinh (d + e * t)) n /
    (I.fn Op1.sinh (d + e * t)) ^ 2 := by
    rw [K.pow_shift hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn Op1.sinh (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.sinh (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.sinh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * n ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rule3_fractional_real : rule3.HoldsF .real :=
  rubi677r3_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule3_fractional_complex : rule3.HoldsF .complex :=
  rubi677r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 6.7.7 #4: lowering `n` by 2. -/
theorem rubi677r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule4.conditions
      rule4.body rule4.result
      rule4.integrals := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d + e * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d + e * x)) (n + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d + e * v)) hb3.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (chain (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (d + e * t)) (n + (-1)) = P.pow (I.fn Op1.cosh (d + e * t)) n /
    (I.fn Op1.cosh (d + e * t)) ^ 1 := by
    rw [K.pow_shift hb30 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.fn Op1.cosh (d + e * t)) (n + (-2)) = P.pow (I.fn Op1.cosh (d + e * t)) n /
    (I.fn Op1.cosh (d + e * t)) ^ 2 := by
    rw [K.pow_shift hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn Op1.cosh (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.cosh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * n ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rule4_fractional_real : rule4.HoldsF .real :=
  rubi677r4_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule4_fractional_complex : rule4.HoldsF .complex :=
  rubi677r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 6.7.7 #5: closed form. -/
theorem rubi677r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body rule5_nondegenerate.result := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add ((((chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (d + e * t)) (n + 2) = P.pow (I.fn Op1.sinh (d + e * t)) n *
    (I.fn Op1.sinh (d + e * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.sinh (d + e * t)) (n + 1) = P.pow (I.fn Op1.sinh (d + e * t)) n *
    (I.fn Op1.sinh (d + e * t)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 hp1 hp2
  generalize P.pow (I.fn Op1.sinh (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.fn Op1.sinh (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.fn Op1.sinh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : n + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi677r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  rubi677r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

/-- 6.7.7 #6: closed form. -/
theorem rubi677r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body rule6_nondegenerate.result := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d + e * v)) hd1.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (chain (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (d + e * v)) hd2.self_of_nhds
    (chain (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (d + e * t)) (n + 2) = P.pow (I.fn Op1.cosh (d + e * t)) n *
    (I.fn Op1.cosh (d + e * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.cosh (d + e * t)) (n + 1) = P.pow (I.fn Op1.cosh (d + e * t)) n *
    (I.fn Op1.cosh (d + e * t)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 hp1 hp2
  generalize P.pow (I.fn Op1.cosh (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.fn Op1.cosh (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.fn Op1.cosh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : n + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi677r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi677r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

omit [CharZero 𝕜] in
/-- With `e = 0` the result of 6.7.7 #7 divides by zero, while the integrand can be defined. -/
theorem rubi677r7_fails (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (env : String → 𝕜)
    (hcs : ∀ c ∈ rule7.conditions, CondF I P env c) (he : env "e" = 0)
    (hF : ∀ᶠ v in 𝓝 (0 : 𝕜), DefinedF I P (Function.update env "x" v)
      rule7.body) :
    ¬AntiderivRecHoldsF I P "x" rule7.conditions
      rule7.body rule7.result
      rule7.integrals := by
  intro h
  have h0 : ¬P.powDefined (0 : 𝕜) (-1) := fun h => K.ne_zero _ _ h rfl
  have h1 := ((h env hcs 0 hF).2 (fun _ v => evalF I P (Function.update env "x" 0)
    (rule7.integrals.map Prod.snd).head! * v) (by
      intro i hi
      simp only [rule7, List.mem_singleton] at hi
      subst hi
      simpa [rule7] using (hasDerivAt_id' (0 : 𝕜)).const_mul
        _)).1.self_of_nhds
  simp [rule7, DefinedF, evalF, recEnv, he, h0] at h1

/-- 6.7.7 #7 fails at `F = 2`, `b = c = 1`, `d = 1`, `n = -3`, `a = e = 0`: the result divides by
`e`. -/
theorem rule7_fractional_counterexample_real : ¬rule7.HoldsF .real := by
  let env : String → ℝ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then -3 else 0
  refine rubi677r7_fails Interp.real PowerExt.real PowerCalc.real env ?_ (by simp [env]) ?_
  · have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [rule7, CondF, DefinedF, evalF, PowerExt.real, Interp.real, env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℝ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
    exact ⟨⟨i2, Or.inl (i2.imp fun _ h => h.1)⟩, Or.inl (i2.imp fun _ h => h.1)⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExt.real.powDefined 2 v := Or.inl two_pos
    have hz : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.2 one_pos).ne'
    have h3 := PowerCalc.real.int_defined _ (-3) hz
    push_cast at h3
    simp [rule7, DefinedF, evalF, env, Function.update, Interp.real]
    exact ⟨h2, h3⟩

/-- 6.7.7 #7 fails over `ℂ` at `F = 2`, `b = c = 1`, `d = 1`, `n = -3`, `a = e = 0`: the result
  divides by
`e`. -/
theorem rule7_fractional_counterexample_complex : ¬rule7.HoldsF .complex := by
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 1 else if s = "n" then -3 else 0
  refine rubi677r7_fails Interp.complex PowerExt.complex PowerCalc.complex env ?_ (by simp [env]) ?_
  · have hl : Complex.log 2 ≠ 0 := Toolkit.complex_log_two_ne_zero
    simp [rule7, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex,
      env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℂ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
    exact ⟨⟨i2, Or.inl (i2.imp fun _ h => h.1)⟩, Or.inl (i2.imp fun _ h => h.1)⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExt.complex.powDefined 2 v := Or.inl (Or.inl (by norm_num))
    have hz : Complex.sinh 1 ≠ 0 := sinh_one_ne
    have h3 := PowerCalc.complex.int_defined _ (-3) hz
    push_cast at h3
    simp [rule7, DefinedF, evalF, env, Function.update, Interp.complex]
    exact ⟨h2, h3⟩

end

end OSR.Rubi.S6_7_7

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S6_7_7.rule15_fractional_complex : OSR.Rubi.S6_7_7.rule15.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S6_7_7.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_7.rule15, OSR.Rubi.S6_7_7.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_7.rule15_nondegenerate_fractional_complex

theorem OSR.Rubi.S6_7_7.rule15_fractional_real : OSR.Rubi.S6_7_7.rule15.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_7_7.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_7.rule15, OSR.Rubi.S6_7_7.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_7.rule15_nondegenerate_fractional_real

theorem OSR.Rubi.S6_7_7.rule16_fractional_complex : OSR.Rubi.S6_7_7.rule16.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S6_7_7.rule16_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_7.rule16, OSR.Rubi.S6_7_7.rule16_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_7.rule16_nondegenerate_fractional_complex

theorem OSR.Rubi.S6_7_7.rule16_fractional_real : OSR.Rubi.S6_7_7.rule16.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_7_7.rule16_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_7.rule16, OSR.Rubi.S6_7_7.rule16_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_7.rule16_nondegenerate_fractional_real

theorem OSR.Rubi.S6_7_7.rule17_fractional_complex : OSR.Rubi.S6_7_7.rule17.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S6_7_7.rule17_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_7.rule17, OSR.Rubi.S6_7_7.rule17_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_7.rule17_nondegenerate_fractional_complex

theorem OSR.Rubi.S6_7_7.rule17_fractional_real : OSR.Rubi.S6_7_7.rule17.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_7_7.rule17_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_7.rule17, OSR.Rubi.S6_7_7.rule17_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_7.rule17_nondegenerate_fractional_real

theorem OSR.Rubi.S6_7_7.rule18_fractional_complex : OSR.Rubi.S6_7_7.rule18.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S6_7_7.rule18_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_7.rule18, OSR.Rubi.S6_7_7.rule18_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_7.rule18_nondegenerate_fractional_complex

theorem OSR.Rubi.S6_7_7.rule18_fractional_real : OSR.Rubi.S6_7_7.rule18.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_7_7.rule18_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_7.rule18, OSR.Rubi.S6_7_7.rule18_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_7.rule18_nondegenerate_fractional_real

theorem OSR.Rubi.S6_7_7.rule5_fractional_complex : OSR.Rubi.S6_7_7.rule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S6_7_7.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S6_7_7.rule5, OSR.Rubi.S6_7_7.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S6_7_7.rule5])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S6_7_7.rule5])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [OSR.Rubi.S6_7_7.rule5])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S6_7_7.rule5])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_7.rule5])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S6_7_7.rule5_nondegenerate_fractional_complex

theorem OSR.Rubi.S6_7_7.rule5_fractional_real : OSR.Rubi.S6_7_7.rule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_7_7.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S6_7_7.rule5, OSR.Rubi.S6_7_7.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S6_7_7.rule5])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S6_7_7.rule5])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [OSR.Rubi.S6_7_7.rule5])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S6_7_7.rule5])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_7.rule5])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_7.rule5_nondegenerate_fractional_real

theorem OSR.Rubi.S6_7_7.rule6_fractional_complex : OSR.Rubi.S6_7_7.rule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S6_7_7.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S6_7_7.rule6, OSR.Rubi.S6_7_7.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S6_7_7.rule6])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S6_7_7.rule6])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [OSR.Rubi.S6_7_7.rule6])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S6_7_7.rule6])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_7.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S6_7_7.rule6_nondegenerate_fractional_complex

theorem OSR.Rubi.S6_7_7.rule6_fractional_real : OSR.Rubi.S6_7_7.rule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_7_7.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S6_7_7.rule6, OSR.Rubi.S6_7_7.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S6_7_7.rule6])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S6_7_7.rule6])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [OSR.Rubi.S6_7_7.rule6])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S6_7_7.rule6])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_7.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_7.rule6_nondegenerate_fractional_real

theorem OSR.Rubi.S6_7_7.rule8_fractional_complex : OSR.Rubi.S6_7_7.rule8.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S6_7_7.rule8_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_7.rule8, OSR.Rubi.S6_7_7.rule8_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_7.rule8_nondegenerate_fractional_complex

theorem OSR.Rubi.S6_7_7.rule8_fractional_real : OSR.Rubi.S6_7_7.rule8.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_7_7.rule8_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_7.rule8, OSR.Rubi.S6_7_7.rule8_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_7.rule8_nondegenerate_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S6_7_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4, H5⟩ := hc
  simp only [L.fn.tanh_eq, L.fn.cosh_exp, L.fn.sinh_exp] at hF ⊢
  obtain ⟨H6, H7, H8⟩ := hF
  have hc_1 := L.fn.tanh_ne _ H7
  rw [L.fn.cosh_exp] at hc_1
  have hx1 : I.exp (d + e * x) ≠ 0 := (L.fn.exp_ne _)
  have hn1 : I.exp (d + e * x) ^ 2 + 1 ≠ 0 := fun h => hc_1 (by
    rw [show (I.exp (d + e * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹ = (I.exp (d + e * x) ^ 2 + 1)
        * (1 / (2 * I.exp (d + e * x))) by (generalize I.exp (d + e * x) = X1 at *; field_simp), h,
        zero_mul])
  have hn2 : I.exp (d + e * x) - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show (I.exp (d + e * x) - (I.exp (d + e * x))⁻¹) * 2⁻¹ * ((I.exp (d + e
        * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹)⁻¹ = (I.exp (d + e * x) - 1) * ((I.exp (d + e
        * x) + 1) / (I.exp (d + e
        * x) ^ 2 + 1)) by (generalize I.exp (d + e * x) = X1 at *; field_simp; ring), h, zero_mul])
  have hn3 : I.exp (d + e * x) + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show (I.exp (d + e * x) - (I.exp (d + e * x))⁻¹) * 2⁻¹ * ((I.exp (d + e
        * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹)⁻¹ = (I.exp (d + e * x) + 1) * ((I.exp (d + e
        * x) - 1) / (I.exp (d + e
        * x) ^ 2 + 1)) by (generalize I.exp (d + e * x) = X1 at *; field_simp; ring), h, zero_mul])
  have hz1 : (I.exp (d + e * x) ^ 2 + 1) ^ (-k1) = ((I.exp (d + e
      * x) ^ 2 + 1) ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.int_pow (v := (I.exp (d + e * x) - (I.exp (d + e * x))⁻¹) * 2⁻¹ * ((I.exp (d + e
      * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹)⁻¹) (e := (k1 : 𝕜)) (r := (I.exp (d + e * x) - 1) ^ k1
      * (I.exp (d + e * x) + 1) ^ k1 * ((I.exp (d + e
      * x) ^ 2 + 1) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show (I.exp (d + e * x) - (I.exp (d + e * x))⁻¹) * 2⁻¹ * ((I.exp (d + e
          * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹)⁻¹ = (I.exp (d + e * x) - 1) * (I.exp (d + e
          * x) + 1) * (I.exp (d + e
          * x) ^ 2 + 1) ^ (-1 : ℤ) by (generalize I.exp (d + e * x) = X1 at *; field_simp; ring),
          mul_zpow, mul_zpow, ← zpow_mul (I.exp (d + e * x) ^ 2 + 1),
          show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have he1 : I.exp (2 * (d + e * x)) = I.exp (d + e * x) ^ 2 := by
    rw [show 2 * (d + e * x) = d + e * x + (d + e * x) by ring, L.fn.exp_add]; ring
  simp only [he1]
  have hn4 : -1 + I.exp (d + e * x) ^ 2 ≠ 0 := by
    rw [show -1 + I.exp (d + e * x) ^ 2 = (I.exp (d + e * x) - 1) * (I.exp (d + e * x) + 1) by ring]
    exact mul_ne_zero (hn2) (hn3)
  have hp2 := L.int_pow (v := -1 + I.exp (d + e * x) ^ 2) (e := (k1 : 𝕜)) (r := (I.exp (d + e
      * x) - 1) ^ k1 * (I.exp (d + e * x) + 1) ^ k1) k1 (hn4)
      (by ring) (by
      rw [show -1 + I.exp (d + e * x) ^ 2 = (I.exp (d + e * x) - 1) * (I.exp (d + e
          * x) + 1) by ring, mul_zpow])
  have hn5 : 1 + I.exp (d + e * x) ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp3 := L.int_pow (v := 1 + I.exp (d + e * x) ^ 2) (e := (k1 : 𝕜)) (r := (I.exp (d + e
      * x) ^ 2 + 1) ^ k1) k1 (hn5)
      (by ring) (by
      rw [show 1 + I.exp (d + e * x) ^ 2 = (I.exp (d + e * x) ^ 2 + 1) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨H6, hp2.1⟩, hp3.1, (zpow_ne_zero k1 hn1)⟩, ?_⟩
  ring

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_linear NearLaws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_linear NearLaws.complex

theorem rule12_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2, h3⟩ := hF
  have hs := L.fn.coth_ne _ h2
  have h4 := L.pow.ne_zero _ _ h3
  rw [L.fn.coth_eq] at h4
  have hch := left_ne_zero_of_mul h4
  have h5 : I.exp (2 * (d + e * x)) = I.exp (d + e * x) * I.exp (d + e * x) := by
    rw [← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have h6 := L.fn.exp_ne (d + e * x)
  have e1 : 1 + I.exp (2 * (d + e * x)) = 2 * I.exp (d + e * x) * I.fn .cosh (d + e * x) := by
    rw [h5, L.fn.cosh_exp]; field_simp; ring
  have e2 : -1 + I.exp (2 * (d + e * x)) = 2 * I.exp (d + e * x) * I.fn .sinh (d + e * x) := by
    rw [h5, L.fn.sinh_exp]; field_simp; ring
  have h7 := mul_ne_zero (mul_ne_zero two_ne_zero h6) hch
  have h8 := mul_ne_zero (mul_ne_zero two_ne_zero h6) hs
  rw [e1, e2, L.fn.coth_eq]
  have p1 := L.int_pow (e := (k : 𝕜)) k h7 rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h8 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  rw [p1.2, p2.2, p3.2]
  refine ⟨⟨⟨h1, p1.1⟩, p2.1, zpow_ne_zero k h8⟩, ?_⟩
  rw [mul_zpow, mul_zpow _ (I.fn .sinh _), mul_zpow _ (I.fn .sinh _)⁻¹, inv_zpow]
  have h9 := zpow_ne_zero k (mul_ne_zero two_ne_zero h6)
  have h10 := zpow_ne_zero k hs
  generalize (2 * I.exp (d + e * x)) ^ k = W at *
  generalize I.fn .sinh (d + e * x) ^ k = S at *
  generalize I.fn .cosh (d + e * x) ^ k = C at *
  field_simp

theorem rule12_fractional_real : rule12.HoldsF .real := rule12_linear FunLaws.real

theorem rule12_fractional_complex : rule12.HoldsF .complex := rule12_linear FunLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule13` where the denominator of the result is not zero. -/
def rule13_nondegenerate : CRule := {rule13 with
  id := rule13.id ++ "_nondegenerate"
  conditions := rule13.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow
      (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b")
      (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)]}

theorem rule13_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions rule13_nondegenerate.body
        rule13_nondegenerate.result rule13_nondegenerate.integrals := by
  refine L.reduction_exp (derivative% rule13_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule13_nondegenerate, rule13, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨H1, H2⟩, Ho1, H3, H4, H5, H6, ⟨H7, hd⟩⟩ := hc
  obtain ⟨H11, H12, H13⟩ := hF
  have H8 : I.ln F * b * c + -1 * e
      * n ≠ 0 := fun h => hd (by linear_combination (-(b * c * I.ln F + e * n)) * h)
  have H10 : b * c * I.ln F + e
      * n ≠ 0 := fun h => hd (by linear_combination (-(b * c * I.ln F - e * n)) * h)
  have hp1 := L.shift (v := I.fn .sech (d + e * x)) (e := n + 1) (r := P.pow (I.fn .sech (d + e
      * x)) n * I.fn .sech (d + e * x)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.fn .sech (d + e * x)) (e := n + -1) (r := P.pow (I.fn .sech (d + e
      * x)) n * (I.fn .sech (d + e * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.fn .sech (d + e
      * x)) (e := n + 1 + -1) (r := P.pow (I.fn .sech (d + e * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := I.fn .sech (d + e * x)) (e := n + 2) (r := P.pow (I.fn .sech (d + e
      * x)) n * I.fn .sech (d + e * x) ^ 2) 1 2 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a * c) (b * c) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl hn1)
  have hn2 : b * c * I.ln F - e * n ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * I.ln F ^ 2 ≠ 0 := by
    rw [show e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * I.ln F ^ 2 = (-1) * (b * c * I.ln F - e * n)
        * (b * c * I.ln F + e * n) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H10)
  refine ⟨⟨H11, H12, hp4.1⟩, ⟨⟨⟨⟨⟨⟨hb1, H11⟩, H12, H13⟩, hb1, hn3⟩, ⟨⟨H11, H12, hp1.1⟩,
      L.sinh_defined _⟩, hb1, hn3⟩, hb1, hn3⟩, ⟨⟨⟨⟨fun h => absurd h (by decide),
      fun _ => FnDeriv.sech L.fn H12 rfl⟩, fun h => absurd h (by decide)⟩,
      fun _ => FnDeriv.sech L.fn H12 rfl, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ⟨⟨⟨fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩,
      ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ⟨fun _ => ⟨rfl, hb1, hb1p⟩,
      fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  refine eq_of_relation ((-(P.pow F (c * (a + b * x)) * P.pow (I.fn .sech (d + e * x)) n * e * n
      * (b * c * I.ln F + e * n * I.fn .sech (d + e * x) * I.fn .sinh (d + e * x) + e
      * I.fn .sech (d + e * x) * I.fn .sinh (d + e * x)))) / ((b * c * I.ln F - e * n) * (b * c
      * I.ln F + e * n))) (tanh_sech L.fn (d + e * x)) ?_
  refine eq_of_relation ((P.pow F (c * (a + b * x)) * P.pow (I.fn .sech (d + e * x)) n * e ^ 2
      * n * I.fn .sech (d + e * x)) / ((b * c * I.ln F - e * n) * (b * c * I.ln F + e
      * n))) (cosh_sech L.fn (d + e * x)) ?_
  refine eq_of_relation ((-(P.pow F (c * (a + b * x)) * P.pow (I.fn .sech (d + e * x)) n * e ^ 2
      * n * I.fn .sech (d + e * x) ^ 2 * (n + 1))) / ((b * c * I.ln F - e * n) * (b * c
      * I.ln F + e * n))) (sinh_sq_sech L.fn (d + e * x)) ?_
  have hx1 : I.fn .sech (d + e * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : b * c * I.ln F - e * n ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.ln F = X1 at *
  generalize I.fn .sech (d + e * x) = X2 at *
  generalize P.pow X2 n = X3 at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  generalize I.fn .tanh (d + e * x) = X5 at *
  generalize I.fn .sinh (d + e * x) = X6 at *
  generalize I.fn .cosh (d + e * x) = X7 at *
  generalize eD1 : e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * X1 ^ 2 = D1 at *
  generalize eD2 : b * c * X1 - e * n = D2 at *
  generalize eD3 : b * c * X1 + e * n = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF .real :=
    rule13_nondegenerate_reduction Laws.real (.real .none)

theorem rule13_nondegenerate_fractional_complex : rule13_nondegenerate.HoldsF .complex :=
    rule13_nondegenerate_reduction Laws.complex (.complex .none)

/-- `rule14` where the denominator of the result is not zero. -/
def rule14_nondegenerate : CRule := {rule14 with
  id := rule14.id ++ "_nondegenerate"
  conditions := rule14.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow
      (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b")
      (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)]}

theorem rule14_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule14_nondegenerate.conditions rule14_nondegenerate.body
        rule14_nondegenerate.result rule14_nondegenerate.integrals := by
  refine L.reduction_exp (derivative% rule14_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule14_nondegenerate, rule14, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨H1, H2⟩, Ho1, H3, H4, H5, H6, ⟨H7, hd⟩⟩ := hc
  obtain ⟨H11, H12, H13⟩ := hF
  have H8 : I.ln F * b * c + -1 * e
      * n ≠ 0 := fun h => hd (by linear_combination (-(b * c * I.ln F + e * n)) * h)
  have H10 : b * c * I.ln F + e
      * n ≠ 0 := fun h => hd (by linear_combination (-(b * c * I.ln F - e * n)) * h)
  have hp1 := L.shift (v := I.fn .csch (d + e * x)) (e := n + 1) (r := P.pow (I.fn .csch (d + e
      * x)) n * I.fn .csch (d + e * x)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.fn .csch (d + e * x)) (e := n + -1) (r := P.pow (I.fn .csch (d + e
      * x)) n * (I.fn .csch (d + e * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.fn .csch (d + e
      * x)) (e := n + 1 + -1) (r := P.pow (I.fn .csch (d + e * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := I.fn .csch (d + e * x)) (e := n + 2) (r := P.pow (I.fn .csch (d + e
      * x)) n * I.fn .csch (d + e * x) ^ 2) 1 2 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a * c) (b * c) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl hn1)
  have hn2 : b * c * I.ln F - e * n ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * I.ln F ^ 2 ≠ 0 := by
    rw [show e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * I.ln F ^ 2 = (-1) * (b * c * I.ln F - e * n)
        * (b * c * I.ln F + e * n) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H10)
  refine ⟨⟨H11, H12, hp4.1⟩, ⟨⟨⟨⟨⟨⟨hb1, H11⟩, H12, H13⟩, hb1, hn3⟩, ⟨⟨H11, H12, hp1.1⟩,
      L.cosh_defined _⟩, hb1, hn3⟩, hb1, hn3⟩, ⟨⟨⟨⟨fun h => absurd h (by decide),
      fun _ => FnDeriv.csch L.fn H12 rfl⟩, fun h => absurd h (by decide)⟩,
      fun _ => FnDeriv.csch L.fn H12 rfl, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ⟨⟨⟨fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩,
      ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ⟨fun _ => ⟨rfl, hb1, hb1p⟩,
      fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  refine eq_of_relation ((-(P.pow F (c * (a + b * x)) * P.pow (I.fn .csch (d + e * x)) n * e * n
      * (b * c * I.ln F + I.fn .cosh (d + e * x) * I.fn .csch (d + e * x) * e
      * n + I.fn .cosh (d + e * x) * I.fn .csch (d + e * x) * e))) / ((b * c * I.ln F - e * n)
      * (b * c * I.ln F + e * n))) (coth_csch L.fn (d + e * x)) ?_
  refine eq_of_relation ((P.pow F (c * (a + b * x)) * P.pow (I.fn .csch (d + e * x)) n
      * I.fn .csch (d + e * x) * e ^ 2 * n) / ((b * c * I.ln F - e * n) * (b * c * I.ln F + e
      * n))) (sinh_csch L.fn (d + e * x)) ?_
  refine eq_of_relation ((-(P.pow F (c * (a + b * x)) * P.pow (I.fn .csch (d + e * x)) n
      * I.fn .csch (d + e * x) ^ 2 * e ^ 2 * n * (n + 1))) / ((b * c * I.ln F - e * n) * (b * c
      * I.ln F + e * n))) (cosh_sq_csch L.fn (d + e * x)) ?_
  have hx1 : I.fn .csch (d + e * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : b * c * I.ln F - e * n ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.ln F = X1 at *
  generalize I.fn .csch (d + e * x) = X2 at *
  generalize P.pow X2 n = X3 at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  generalize I.fn .coth (d + e * x) = X5 at *
  generalize I.fn .cosh (d + e * x) = X6 at *
  generalize I.fn .sinh (d + e * x) = X7 at *
  generalize eD1 : e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * X1 ^ 2 = D1 at *
  generalize eD2 : b * c * X1 - e * n = D2 at *
  generalize eD3 : b * c * X1 + e * n = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule14_nondegenerate_fractional_real : rule14_nondegenerate.HoldsF .real :=
    rule14_nondegenerate_reduction Laws.real (.real .none)

theorem rule14_nondegenerate_fractional_complex : rule14_nondegenerate.HoldsF .complex :=
    rule14_nondegenerate_reduction Laws.complex (.complex .none)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule7` with the condition `e ≠ 0`, which is necessary: for `e = 0` the result divides by 0.
For `b c = 0` the exponential is a constant; then `F` is positive (over `ℝ` it always is). -/
def rule7_nondegenerate : CRule := {rule7 with
  id := rule7.id ++ "_nondegenerate"
  conditions := rule7.conditions ++ [.ne (.var "e") (.int 0),
    .or (.ne (.app2 .mul (.var "b") (.var "c")) (.int 0)) (.gt (.var "F") (.int 0))]}

theorem rule7_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions rule7_nondegenerate.body
        rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  refine L.reduction_exp (derivative% rule7_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule7_nondegenerate, rule7, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨H1, H2⟩, Ho1, H3, H6, Hd⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := I.fn .sinh (d + e * x)) (e := n + 2) (r := P.pow (I.fn .sinh
      (d + e * x)) n * I.fn .sinh (d + e * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.fn .sinh (d + e * x)) (e := n + 1) (r := P.pow (I.fn .sinh
      (d + e * x)) n * I.fn .sinh (d + e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.fn .sinh (d + e * x)) (e := n + 2 + -1) (r := P.pow (I.fn .sinh
      (d + e * x)) n * I.fn .sinh (d + e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.fn .sinh (d + e * x)) (e := n + 1 + -1) (r := P.pow (I.fn .sinh
      (d + e * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hb1p : ∀ p, P.powDefined F p := by
    rcases Hd with hn1 | hn1
    · exact (K.defined F (a * c) (b * c) 0 x
          (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl hn1)).2
    · exact fun p => L.root_pow F p (L.root_of_pos F hn1).1 (L.root_of_pos F hn1).2
  have hn2 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : n + 2 ≠ 0 := fun h => (sub_ne_zero.2 H3) (by linear_combination h)
  have hn4 : e ^ 2 * (n + 1) * (n + 2) ≠ 0 := by
    rw [show e ^ 2 * (n + 1) * (n + 2) = (n + 1) * (n + 2) * e ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn2) (hn3)) (pow_ne_zero _ H6)
  have hn5 : e * (n + 1) ≠ 0 := by
    rw [show e * (n + 1) = e * (n + 1) by ring]
    exact mul_ne_zero (H6) (hn2)
  refine ⟨⟨H7, L.sinh_defined _, hp1.1⟩, ⟨⟨⟨⟨⟨⟨H1, H7⟩, L.sinh_defined _, hp1.1⟩, hn4⟩, ⟨⟨H7,
      L.cosh_defined _⟩, L.sinh_defined _, hp2.1⟩, hn5⟩, H1, hn4⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨⟨⟨fun _ => ⟨rfl, H1, hb1p⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ⟨fun _ => ⟨rfl, H1, hb1p⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h
      (by decide), fun h => absurd h (by decide)⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  refine eq_of_relation (P.pow F (c * (a + b * x)) * P.pow (I.fn .sinh (d + e * x)) n) (L.fn.hsq
      (d + e * x)) ?_
  have hn6 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn7 : n + 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.ln F = X1 at *
  generalize I.fn .sinh (d + e * x) = X2 at *
  generalize P.pow X2 n = X3 at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  generalize I.fn .cosh (d + e * x) = X5 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : n + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
    rule7_nondegenerate_reduction Laws.real .real (.real .none)

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
    rule7_nondegenerate_reduction Laws.complex .complex (.complex .none)

end

end OSR.Rubi.S6_7_7
