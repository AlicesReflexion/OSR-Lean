module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C6.S6_7_9.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_9

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus Filter Topology

theorem sourceComplexHyperbolic_sameIntegrand {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜)
    {F H : Expr} {cs : List Cond}
    (pointwise : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ w,
      Defined I (Function.update env "x" w) F →
      Defined I (Function.update env "x" w) H ∧
        eval I (Function.update env "x" w) F = eval I (Function.update env "x" w) H) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env guards t source
  refine ⟨?_, fun Φ slopes => ?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact source.mono fun w hw => (pointwise env guards w hw).1
  · refine ⟨Eventually.of_forall fun _ => trivial, ?_⟩
    rw [(pointwise env guards t source.self_of_nhds).2]
    simpa [eval, recEnv] using slopes ("I1", H) (by simp)

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem tanhRatio (v : ℂ) (h : Complex.cosh v ≠ 0) :
    1 + Complex.exp (2*v) ≠ 0 ∧ Complex.tanh v = 1 - 2*(1 + Complex.exp (2*v))⁻¹ := by
  have eq : 1 + Complex.exp (2*v) = 2*Complex.exp v*Complex.cosh v := by
    rw [Complex.cosh, Complex.exp_neg, two_mul v, Complex.exp_add]
    field_simp [Complex.exp_ne_zero]
    ring
  have denom : 1 + Complex.exp (2*v) ≠ 0 := by rw [eq]; exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) h
  refine ⟨denom, ?_⟩
  rw [Complex.tanh_eq_sinh_div_cosh, eq]
  field_simp [Complex.exp_ne_zero,h]
  rw [Complex.sinh, Complex.cosh, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  ring

theorem rule45_complex : rule45.Holds .complex := by
  apply sourceComplexHyperbolic_sameIntegrand Interp.complex
  intro env _ w hw
  have i1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  normalise [rule45, Defined, eval, Interp.complex, i1] at hw ⊢
  obtain ⟨denom, eq⟩ := tanhRatio _ hw
  refine ⟨denom, ?_⟩
  rw [eq, Complex.sinh]
  simp only [neg_add_rev, sub_eq_add_neg]
  ring

theorem rule48_complex : rule48.Holds .complex := by
  apply sourceComplexHyperbolic_sameIntegrand Interp.complex
  intro env _ w hw
  have i1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  normalise [rule48, Defined, eval, Interp.complex, i1] at hw ⊢
  obtain ⟨denom, eq⟩ := tanhRatio _ hw
  refine ⟨denom, ?_⟩
  rw [eq, Complex.cosh]
  simp only [neg_add_rev, sub_eq_add_neg]
  ring

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem cothRatio (v : ℝ) (hv : Real.sinh v ≠ 0) :
    1 - Real.exp (2*v) ≠ 0 ∧
    Fn.coth v = 1 - 2*(1 - Real.exp (2*v))⁻¹ := by
  have v0 : v ≠ 0 := by intro h; simp [h] at hv
  have denom : 1 - Real.exp (2*v) ≠ 0 := by
    intro h
    have e : Real.exp (2*v) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have := Real.exp_injective e
    exact v0 (by linarith)
  refine ⟨denom, ?_⟩
  rw [Fn.coth, Real.tanh_eq_sinh_div_cosh, one_div, inv_div]
  rw [show Real.exp (2*v) = Real.exp v * Real.exp v by rw [two_mul, Real.exp_add]] at denom ⊢
  rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  rw [Real.sinh_eq, Real.exp_neg] at hv
  field_simp [Real.exp_ne_zero, denom] at hv ⊢
  ring_nf at hv ⊢
  all_goals grind

theorem rule46_source_real : rule46_source.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand Interp.real
  intro env _ w hw
  have i1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  normalise [rule46_source, Defined, eval, Interp.real, i1] at hw ⊢
  have ratio := cothRatio _ (by simpa using hw)
  obtain ⟨denom, eq⟩ := ratio
  rw [eq, Real.cosh_eq]
  constructor
  · intro h
    apply denom
    linarith
  · simp only [neg_add_rev, sub_eq_add_neg]
    ring

theorem rule47_source_real : rule47_source.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand Interp.real
  intro env _ w hw
  have i1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  normalise [rule47_source, Defined, eval, Interp.real, i1] at hw ⊢
  have ratio := cothRatio _ (by simpa using hw)
  obtain ⟨denom, eq⟩ := ratio
  rw [eq, Real.sinh_eq]
  constructor
  · intro h
    apply denom
    linarith
  · simp only [neg_add_rev, sub_eq_add_neg]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_9_r26 with non-degeneracy conditions (numerically checked) -/
def rule26_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r26_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9910
  description := "RUBI 6.7.9 #26"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:26" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#26"

/-- integration.rubi_6_7_9_r27 with non-degeneracy conditions (numerically checked) -/
def rule27_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r27_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9911
  description := "RUBI 6.7.9 #27"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:27" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#27"

/-- integration.rubi_6_7_9_r28 with non-degeneracy conditions (numerically checked) -/
def rule28_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r28_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9912
  description := "RUBI 6.7.9 #28"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:28" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#28"

/-- integration.rubi_6_7_9_r29 with non-degeneracy conditions (numerically checked) -/
def rule29_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r29_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9913
  description := "RUBI 6.7.9 #29"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:29" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#29"

/-- integration.rubi_6_7_9_r30 with non-degeneracy conditions (numerically checked) -/
def rule30_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r30_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9914
  description := "RUBI 6.7.9 #30"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:30" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#30"

/-- integration.rubi_6_7_9_r31 with non-degeneracy conditions (numerically checked) -/
def rule31_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r31_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9915
  description := "RUBI 6.7.9 #31"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:31" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#31"

/-- integration.rubi_6_7_9_r32 with non-degeneracy conditions (numerically checked) -/
def rule32_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r32_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9916
  description := "RUBI 6.7.9 #32"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:32" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#32"

/-- integration.rubi_6_7_9_r33 with non-degeneracy conditions (numerically checked) -/
def rule33_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r33_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9917
  description := "RUBI 6.7.9 #33"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:33" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#33"

/-- integration.rubi_6_7_9_r34 with non-degeneracy conditions (numerically checked) -/
def rule34_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r34_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9918
  description := "RUBI 6.7.9 #34"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:34" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#34"

/-- integration.rubi_6_7_9_r49 with non-degeneracy conditions (numerically checked) -/
def rule49_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r49_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:49"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sinh (.app2 .mul (.var "a") (.var "x"))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19305
  description := "RUBI 6.7.9 #49"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:49" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#49"

/-- integration.rubi_6_7_9_r50 with non-degeneracy conditions (numerically checked) -/
def rule50_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r50_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:50"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cosh (.app2 .mul (.var "a") (.var "x"))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19050
  description := "RUBI 6.7.9 #50"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:50" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#50"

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

theorem rule45_real : rule45.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule45.conditions rule45.body rule45.result rule45.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule45, Defined, eval, Interp.real, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule45, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule45, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule45, Defined, eval, recEnv, Interp.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rule45, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rule45, eval, recEnv, Interp.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (hΦ1.const_mul (1))
    convert hD using 1
    · funext v
      simp [rule45, eval, recEnv, Interp.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rule45, eval, Interp.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rule48_real : rule48.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule48.conditions rule48.body rule48.result rule48.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule48, Defined, eval, Interp.real, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule48, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule48, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule48, Defined, eval, recEnv, Interp.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rule48, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rule48, eval, recEnv, Interp.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (hΦ1.const_mul (1))
    convert hD using 1
    · funext v
      simp [rule48, eval, recEnv, Interp.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rule48, eval, Interp.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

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

theorem rule26_nondegenerate_real : rule26_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule26_nondegenerate.conditions rule26_nondegenerate.body
    rule26_nondegenerate.result rule26_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule26_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule26_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule26_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule26_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule26_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule26_nondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule26_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule26_nondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule26_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        Fn.coth] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule26_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkk, ep1, hm0, hk0, hq1, Toolkit.intValue_real_neg_one, Fn.coth, huw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule26_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule26_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (q - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkk, ep1, Fn.coth]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (q - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, hkk, ep1, Toolkit.intValue_real_neg_one, Fn.coth]
    have hfun : (fun w => eval Interp.real (recEnv env (rule26_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule26_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule26_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule26_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cosh (env "c" + env "d" * t)) ^ q *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule26_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, Fn.coth]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eA : (Real.cosh (env "c" + env "d" * t)) ^ (q) =
        (Real.cosh (env "c" + env "d" * t)) ^ (q - 1) * (Real.cosh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.cosh (env "c" + env "d" * t)) (q - 1) 1 (by omega)
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    rw [eA]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cosh (env "c" + env "d" * t)) ^ (q - 1) = QA
    generalize ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule27_nondegenerate_real : rule27_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule27_nondegenerate.conditions rule27_nondegenerate.body
    rule27_nondegenerate.result rule27_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule27_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule27_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule27_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule27_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule27_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule27_nondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule27_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule27_nondegenerate.body → env "a" +
      env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule27_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        Fn.sech] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, Interp.real, hkm, en1, ep1', hm0, hk1, hq1', Toolkit.intValue_real_neg_one, Fn.sech] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule27_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q + 1) *
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, en1, ep1', Fn.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q + 1) *
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en1, ep1', Toolkit.intValue_real_neg_one, Fn.sech]
    have hfun : (fun w => eval Interp.real (recEnv env (rule27_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule27_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule27_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule27_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q *
        (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule27_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, Fn.sech]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eA : ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q + 1) =
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q) * ((Real.cosh (env "c" + env "d" * t))⁻¹) :=
        by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.cosh (env "c" + env "d" * t))⁻¹) (q) 1 (by omega)
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : (Real.tanh (env "c" + env "d" * t)) ^ (k) =
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) * (Real.tanh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.tanh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q) = QA
    generalize (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule28_nondegenerate_real : rule28_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule28_nondegenerate.conditions rule28_nondegenerate.body
    rule28_nondegenerate.result rule28_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule28_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule28_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule28_nondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule28_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule28_nondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        Fn.coth, Fn.csch] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, en1, ep1', hm0, hk1, Toolkit.intValue_real_neg_one, Fn.coth, Fn.csch,
          huw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule28_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q + 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, en1, ep1', Fn.coth, Fn.csch]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q + 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en1, ep1', Toolkit.intValue_real_neg_one, Fn.coth, Fn.csch]
    have hfun : (fun w => eval Interp.real (recEnv env (rule28_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule28_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule28_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule28_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule28_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, Fn.coth, Fn.csch]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eA : ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q + 1) =
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q) * ((Real.sinh (env "c" + env "d" * t))⁻¹) :=
        by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.sinh (env "c" + env "d" * t))⁻¹) (q) 1 (by omega)
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k) =
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.tanh (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q) = QA
    generalize ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule29_nondegenerate_real : rule29_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule29_nondegenerate.conditions rule29_nondegenerate.body
    rule29_nondegenerate.result rule29_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule29_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule29_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule29_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule29_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule29_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule29_nondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule29_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule29_nondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule29_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        Fn.coth] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule29_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkq, hkk, en1, ep1', hm0, hq0, hk0, hk1, hq1', Toolkit.intValue_real_neg_one,
          Fn.coth, huw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule29_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule29_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ q * ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k) t :=
        by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkq, hkk, Fn.coth]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (q + 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en1, ep1', Toolkit.intValue_real_neg_one, Fn.coth]
    have hfun : (fun w => eval Interp.real (recEnv env (rule29_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule29_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule29_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule29_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cosh (env "c" + env "d" * t)) ^ q *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule29_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, Fn.coth]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eA : (Real.cosh (env "c" + env "d" * t)) ^ (q + 1) =
        (Real.cosh (env "c" + env "d" * t)) ^ (q) * (Real.cosh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.cosh (env "c" + env "d" * t)) (q) 1 (by omega)
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k) =
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.tanh (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cosh (env "c" + env "d" * t)) ^ (q) = QA
    generalize ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule30_nondegenerate_real : rule30_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule30_nondegenerate.conditions rule30_nondegenerate.body
    rule30_nondegenerate.result rule30_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule30_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule30_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule30_nondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule30_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule30_nondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule30_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkq, hkk, en1, ep1', hm0, hq0, hk0, hk1, hq1', Toolkit.intValue_real_neg_one]
          at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule30_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ q * (Real.tanh (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkq, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (q + 1) *
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en1, ep1', Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (rule30_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule30_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule30_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule30_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ q *
        (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule30_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eA : (Real.sinh (env "c" + env "d" * t)) ^ (q + 1) =
        (Real.sinh (env "c" + env "d" * t)) ^ (q) * (Real.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.sinh (env "c" + env "d" * t)) (q) 1 (by omega)
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : (Real.tanh (env "c" + env "d" * t)) ^ (k) =
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) * (Real.tanh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.tanh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sinh (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule30_nondegenerate_complex : rule30_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule30_nondegenerate.conditions rule30_nondegenerate.body
    rule30_nondegenerate.result rule30_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule30_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, Interp.complex, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, Interp.complex, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule30_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule30_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkq] at h'
    have h'' : (0 : ℝ) < q := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule30_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkk] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule30_nondegenerate.body →
      Complex.cosh (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule30_nondegenerate, Defined, eval, Interp.complex, hkm, hkq, hkk, hm0, hq0, hk0,
        Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hchw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.complex, hkm, hkq, hkk, en1, ep1', hm0, hq0, hk0, hk1, hq1',
          Toolkit.intValue_complex_neg_one, hchw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule30_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ q *
        (Complex.tanh (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkm, hkq, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (q + 1) *
        (Complex.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, hkm, en1, ep1', Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule30_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule30_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule30_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval Interp.complex (Function.update env "x" t) rule30_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ q *
        (Complex.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule30_nondegenerate, eval, Interp.complex, hkm, hkq, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hcht, hDt⟩ := hD t hF.self_of_nhds
    have eA : (Complex.sinh (env "c" + env "d" * t)) ^ (q + 1) =
        (Complex.sinh (env "c" + env "d" * t)) ^ (q) * (Complex.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.sinh (env "c" + env "d" * t)) (q) 1 (by omega)
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : (Complex.tanh (env "c" + env "d" * t)) ^ (k) =
        (Complex.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (Complex.tanh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.tanh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.sinh (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Complex.tanh (env "c" + env "d" * t)) ^ (k - 1) = QB
    simp only [Complex.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule31_nondegenerate_real : rule31_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule31_nondegenerate.conditions rule31_nondegenerate.body
    rule31_nondegenerate.result rule31_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule31_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule31_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule31_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule31_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule31_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule31_nondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule31_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule31_nondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule31_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        Fn.coth, Fn.csch] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule31_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkq, hkk, ep1, hm0, hk0, Toolkit.intValue_real_neg_one, Fn.coth, Fn.csch, huw]
          at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule31_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule31_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkq, hkk, Fn.coth, Fn.csch]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, hkk, ep1, Toolkit.intValue_real_neg_one, Fn.coth, Fn.csch]
    have hfun : (fun w => eval Interp.real (recEnv env (rule31_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule31_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule31_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule31_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule31_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, Fn.coth, Fn.csch]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eA : ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q) =
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q - 1) *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.sinh (env "c" + env "d" * t))⁻¹) (q - 1) 1 (by omega)
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    rw [eA]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q - 1) = QA
    generalize ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule32_nondegenerate_real : rule32_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule32_nondegenerate.conditions rule32_nondegenerate.body
    rule32_nondegenerate.result rule32_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule32_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule32_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule32_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule32_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule32_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule32_nondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule32_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule32_nondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule32_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        Fn.sech] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule32_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkq, hkk, ep1, hm0, hq0, hk0, hq1, Toolkit.intValue_real_neg_one,
          Fn.sech] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule32_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule32_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q * (Real.tanh (env "c" + env "d" * t)) ^ k) t :=
        by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkq, hkk, Fn.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q - 1) *
        (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, hkk, ep1, Toolkit.intValue_real_neg_one, Fn.sech]
    have hfun : (fun w => eval Interp.real (recEnv env (rule32_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule32_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule32_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule32_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q *
        (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule32_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, Fn.sech]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eA : ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q) =
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q - 1) *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.cosh (env "c" + env "d" * t))⁻¹) (q - 1) 1 (by omega)
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    rw [eA]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q - 1) = QA
    generalize (Real.tanh (env "c" + env "d" * t)) ^ (k) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule33_nondegenerate_real : rule33_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule33_nondegenerate.conditions rule33_nondegenerate.body
    rule33_nondegenerate.result rule33_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule33_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule33_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule33_nondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule33_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule33_nondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule33_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        Fn.csch, Fn.sech] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule33_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkq, hkk, en1, hm0, hq0, Toolkit.intValue_real_neg_one, Fn.csch, Fn.sech, huw]
          at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule33_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule33_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkq, hkk, Fn.csch, Fn.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, hkq, en1, Toolkit.intValue_real_neg_one, Fn.csch, Fn.sech]
    have hfun : (fun w => eval Interp.real (recEnv env (rule33_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule33_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule33_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule33_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule33_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, Fn.csch, Fn.sech]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eB : ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k) =
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.sinh (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q) = QA
    generalize ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule34_nondegenerate_real : rule34_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule34_nondegenerate.conditions rule34_nondegenerate.body
    rule34_nondegenerate.result rule34_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule34_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule34_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule34_nondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule34_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule34_nondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule34_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        Fn.csch, Fn.sech] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule34_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkq, hkk, en1, hm0, hk0, hk1, Toolkit.intValue_real_neg_one, Fn.csch, Fn.sech,
          huw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule34_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule34_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkq, hkk, Fn.csch, Fn.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, hkq, en1, Toolkit.intValue_real_neg_one, Fn.csch, Fn.sech]
    have hfun : (fun w => eval Interp.real (recEnv env (rule34_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule34_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule34_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule34_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule34_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, Fn.csch, Fn.sech]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eB : ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k) =
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.cosh (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q) = QA
    generalize ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- RUBI rule49_nondegenerate: `u = g(x)`. -/
theorem rubi679r49Nondeg_holds (I : Interp 𝕜) (C : Calc I) :
    AntiderivSubstHolds I "x" rule49_nondegenerate.conditions rule49_nondegenerate.body rule49_nondegenerate.result rule49_nondegenerate.integrals
      rule49_nondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using Interp.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using Interp.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine antiderivSubst_chain C _ (rule49_nondegenerate.integrals.head!.2) (rule49_nondegenerate.substs.head!.2) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc2 := hcs (.ne (.var "d") (.int 0)) (by simp [rule49_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rule49_nondegenerate, Defined, eval, hkn, hm1] at h0
  have hknp1 : I.toInt? (env "n" + 1) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : I.toInt? (env "n" + 2) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : I.toInt? (env "n" + -1) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : I.toInt? (env "n" + -2) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rule49_nondegenerate, Defined, eval, hm1, hkn] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [rule49_nondegenerate, eval, Ok, Expr.varList, hm1]
    try tauto
  · simp [rule49_nondegenerate, eval, d, hm1, hm11, hc2]
    try tauto
  · filter_upwards [hF] with v hv
    simp [rule49_nondegenerate, Defined, eval, hm1, h2, hkn] at hv ⊢
    try tauto
  · simp [rule49_nondegenerate, eval, d, hm1, h2, hm11, hkn]
    try field_simp

theorem rule49_nondegenerate_real : rule49_nondegenerate.Holds .real := rubi679r49Nondeg_holds Interp.real Calc.real

theorem rule49_nondegenerate_complex : rule49_nondegenerate.Holds .complex := rubi679r49Nondeg_holds Interp.complex Calc.complex

/-- RUBI rule50_nondegenerate: `u = g(x)`. -/
theorem rubi679r50Nondeg_holds (I : Interp 𝕜) (C : Calc I) :
    AntiderivSubstHolds I "x" rule50_nondegenerate.conditions rule50_nondegenerate.body rule50_nondegenerate.result rule50_nondegenerate.integrals
      rule50_nondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using Interp.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using Interp.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine antiderivSubst_chain C _ (rule50_nondegenerate.integrals.head!.2) (rule50_nondegenerate.substs.head!.2) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc2 := hcs (.ne (.var "d") (.int 0)) (by simp [rule50_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rule50_nondegenerate, Defined, eval, hkn, hm1] at h0
  have hknp1 : I.toInt? (env "n" + 1) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : I.toInt? (env "n" + 2) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : I.toInt? (env "n" + -1) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : I.toInt? (env "n" + -2) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rule50_nondegenerate, Defined, eval, hm1, hkn] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [rule50_nondegenerate, eval, Ok, Expr.varList, hm1]
    try tauto
  · simp [rule50_nondegenerate, eval, d, hm1, hm11, hc2]
    try tauto
  · filter_upwards [hF] with v hv
    simp [rule50_nondegenerate, Defined, eval, hm1, h2, hkn] at hv ⊢
    try tauto
  · simp [rule50_nondegenerate, eval, d, hm1, h2, hm11, hkn]
    try field_simp

theorem rule50_nondegenerate_real : rule50_nondegenerate.Holds .real := rubi679r50Nondeg_holds Interp.real Calc.real

theorem rule50_nondegenerate_complex : rule50_nondegenerate.Holds .complex := rubi679r50Nondeg_holds Interp.complex Calc.complex

end

end OSR.Rubi.S6_7_9

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S6_7_9.rule26_listRule26_real : OSR.Rubi.S6_7_9.rule26_listRule26.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule26_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule26_listRule26, OSR.Rubi.S6_7_9.rule26_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule26_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule27_listRule27_real : OSR.Rubi.S6_7_9.rule27_listRule27.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule27_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule27_listRule27, OSR.Rubi.S6_7_9.rule27_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule27_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule28_listRule28_real : OSR.Rubi.S6_7_9.rule28_listRule28.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule28_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule28_listRule28, OSR.Rubi.S6_7_9.rule28_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule28_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule29_listRule29_real : OSR.Rubi.S6_7_9.rule29_listRule29.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule29_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule29_listRule29, OSR.Rubi.S6_7_9.rule29_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule29_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule30_complex : OSR.Rubi.S6_7_9.rule30.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S6_7_9.rule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule30, OSR.Rubi.S6_7_9.rule30_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule30_nondegenerate_complex

theorem OSR.Rubi.S6_7_9.rule30_real : OSR.Rubi.S6_7_9.rule30.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule30, OSR.Rubi.S6_7_9.rule30_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule30_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule31_real : OSR.Rubi.S6_7_9.rule31.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule31_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule31, OSR.Rubi.S6_7_9.rule31_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule31_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule32_listRule32_real : OSR.Rubi.S6_7_9.rule32_listRule32.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule32_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule32_listRule32, OSR.Rubi.S6_7_9.rule32_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule32_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule33_listRule33_real : OSR.Rubi.S6_7_9.rule33_listRule33.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule33_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule33_listRule33, OSR.Rubi.S6_7_9.rule33_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule33_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule34_listRule34_real : OSR.Rubi.S6_7_9.rule34_listRule34.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule34_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule34_listRule34, OSR.Rubi.S6_7_9.rule34_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule34_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule49_complex : OSR.Rubi.S6_7_9.rule49.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S6_7_9.rule49_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule49, OSR.Rubi.S6_7_9.rule49_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule49_nondegenerate_complex

theorem OSR.Rubi.S6_7_9.rule49_real : OSR.Rubi.S6_7_9.rule49.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule49_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule49, OSR.Rubi.S6_7_9.rule49_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule49_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule50_complex : OSR.Rubi.S6_7_9.rule50.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S6_7_9.rule50_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule50, OSR.Rubi.S6_7_9.rule50_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule50_nondegenerate_complex

theorem OSR.Rubi.S6_7_9.rule50_real : OSR.Rubi.S6_7_9.rule50.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule50_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule50, OSR.Rubi.S6_7_9.rule50_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule50_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S6_7_9

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule41_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body rule41.result rule41.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule41, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hF
  have e1 : -1 * I.exp (-1 * a + -1 * b * x) + I.exp (a + b * x) = 2 * I.fn .sinh (a + b * x) := by
    rw [show -1 * a + -1 * b * x = -(a + b * x) by ring, L.fn.exp_neg, L.fn.sinh_exp]
    ring
  have e2 : -1 * I.exp (-1 * c + -1 * d * x) + I.exp (c + d * x) = 2 * I.fn .sinh (c + d * x) := by
    rw [show -1 * c + -1 * d * x = -(c + d * x) by ring, L.fn.exp_neg, L.fn.sinh_exp]
    ring
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.scale_mul 2 _ q (.inr (L.lt_ofNat 2)) two_ne_zero h2
  obtain ⟨h5, -, h6⟩ := L.scale 2 _ q (.inr (L.lt_ofNat 2)) h4
  have p1 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) h3) rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) (r := P.pow 2 q * (2 : 𝕜) ^ k) 1 k h5 rfl
    (by push_cast; ring) (by rw [zpow_one])
  have h7 := L.pow_ne h5
  have h8 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [e1, e2, h6, p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h4, p1.1⟩, ⟨p3.1, mul_ne_zero h7 h8⟩, by field_simp⟩

theorem rule41_fractional_real : rule41.HoldsF .real := rule41_linear NearLaws.real

theorem rule41_fractional_complex : rule41.HoldsF .complex := rule41_linear NearLaws.complex

theorem rule42_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule42.conditions rule42.body rule42.result rule42.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule42, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hF
  have e1 : I.exp (-1 * a + -1 * b * x) + I.exp (a + b * x) = 2 * I.fn .cosh (a + b * x) := by
    rw [show -1 * a + -1 * b * x = -(a + b * x) by ring, L.fn.exp_neg, L.fn.cosh_exp]
    ring
  have e2 : I.exp (-1 * c + -1 * d * x) + I.exp (c + d * x) = 2 * I.fn .cosh (c + d * x) := by
    rw [show -1 * c + -1 * d * x = -(c + d * x) by ring, L.fn.exp_neg, L.fn.cosh_exp]
    ring
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.scale_mul 2 _ q (.inr (L.lt_ofNat 2)) two_ne_zero h2
  obtain ⟨h5, -, h6⟩ := L.scale 2 _ q (.inr (L.lt_ofNat 2)) h4
  have p1 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) h3) rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) (r := P.pow 2 q * (2 : 𝕜) ^ k) 1 k h5 rfl
    (by push_cast; ring) (by rw [zpow_one])
  have h7 := L.pow_ne h5
  have h8 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [e1, e2, h6, p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h4, p1.1⟩, ⟨p3.1, mul_ne_zero h7 h8⟩, by field_simp⟩

theorem rule42_fractional_real : rule42.HoldsF .real := rule42_linear NearLaws.real

theorem rule42_fractional_complex : rule42.HoldsF .complex := rule42_linear NearLaws.complex

theorem rule43_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule43, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hF
  have e1 : -1 * I.exp (-1 * a + -1 * b * x) + I.exp (a + b * x) = 2 * I.fn .sinh (a + b * x) := by
    rw [show -1 * a + -1 * b * x = -(a + b * x) by ring, L.fn.exp_neg, L.fn.sinh_exp]
    ring
  have e2 : I.exp (-1 * c + -1 * d * x) + I.exp (c + d * x) = 2 * I.fn .cosh (c + d * x) := by
    rw [show -1 * c + -1 * d * x = -(c + d * x) by ring, L.fn.exp_neg, L.fn.cosh_exp]
    ring
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.scale_mul 2 _ q (.inr (L.lt_ofNat 2)) two_ne_zero h2
  obtain ⟨h5, -, h6⟩ := L.scale 2 _ q (.inr (L.lt_ofNat 2)) h4
  have p1 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) h3) rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) (r := P.pow 2 q * (2 : 𝕜) ^ k) 1 k h5 rfl
    (by push_cast; ring) (by rw [zpow_one])
  have h7 := L.pow_ne h5
  have h8 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [e1, e2, h6, p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h4, p1.1⟩, ⟨p3.1, mul_ne_zero h7 h8⟩, by field_simp⟩

theorem rule43_fractional_real : rule43.HoldsF .real := rule43_linear NearLaws.real

theorem rule43_fractional_complex : rule43.HoldsF .complex := rule43_linear NearLaws.complex

theorem rule44_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions rule44.body rule44.result rule44.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule44, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hF
  have e1 : I.exp (-1 * a + -1 * b * x) + I.exp (a + b * x) = 2 * I.fn .cosh (a + b * x) := by
    rw [show -1 * a + -1 * b * x = -(a + b * x) by ring, L.fn.exp_neg, L.fn.cosh_exp]
    ring
  have e2 : -1 * I.exp (-1 * c + -1 * d * x) + I.exp (c + d * x) = 2 * I.fn .sinh (c + d * x) := by
    rw [show -1 * c + -1 * d * x = -(c + d * x) by ring, L.fn.exp_neg, L.fn.sinh_exp]
    ring
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.scale_mul 2 _ q (.inr (L.lt_ofNat 2)) two_ne_zero h2
  obtain ⟨h5, -, h6⟩ := L.scale 2 _ q (.inr (L.lt_ofNat 2)) h4
  have p1 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) h3) rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) (r := P.pow 2 q * (2 : 𝕜) ^ k) 1 k h5 rfl
    (by push_cast; ring) (by rw [zpow_one])
  have h7 := L.pow_ne h5
  have h8 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [e1, e2, h6, p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h4, p1.1⟩, ⟨p3.1, mul_ne_zero h7 h8⟩, by field_simp⟩

theorem rule44_fractional_real : rule44.HoldsF .real := rule44_linear NearLaws.real

theorem rule44_fractional_complex : rule44.HoldsF .complex := rule44_linear NearLaws.complex

end

end OSR.Rubi.S6_7_9
