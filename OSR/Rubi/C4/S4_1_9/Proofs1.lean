module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.SourceComplexWitness
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1_6.Proofs2
public import OSR.Rubi.C4.S4_1_9.Stated
public import OSR.Rubi.C6.S6_7_8.Proofs2
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.LocalSimp.ComplexSourcesA
public import OSR.Toolkit.LocalSimp.ComplexSourcesB
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_4StatedCounterexamplesMore

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_9

section
attribute [local simp] _root_.OSR.Toolkit.complexSourcesA_intAtP9 _root_.OSR.Toolkit.complexSourcesA_intAtP8 _root_.OSR.Toolkit.complexSourcesA_intAtP7 _root_.OSR.Toolkit.complexSourcesA_intAtP6 _root_.OSR.Toolkit.complexSourcesA_intAtP5 _root_.OSR.Toolkit.complexSourcesA_intAtP4 _root_.OSR.Toolkit.complexSourcesA_intAtP3 _root_.OSR.Toolkit.complexSourcesA_intAtP2 _root_.OSR.Toolkit.complexSourcesA_intAtP14 _root_.OSR.Toolkit.complexSourcesA_intAtP13 _root_.OSR.Toolkit.complexSourcesA_intAtP12 _root_.OSR.Toolkit.complexSourcesA_intAtP11 _root_.OSR.Toolkit.complexSourcesA_intAtP10 _root_.OSR.Toolkit.complexSourcesA_intAtP1 _root_.OSR.Toolkit.complexSourcesA_intAtP0 _root_.OSR.Toolkit.complexSourcesA_intAtN9 _root_.OSR.Toolkit.complexSourcesA_intAtN8 _root_.OSR.Toolkit.complexSourcesA_intAtN7 _root_.OSR.Toolkit.complexSourcesA_intAtN6 _root_.OSR.Toolkit.complexSourcesA_intAtN5 _root_.OSR.Toolkit.complexSourcesA_intAtN4 _root_.OSR.Toolkit.complexSourcesA_intAtN3 _root_.OSR.Toolkit.complexSourcesA_intAtN2 _root_.OSR.Toolkit.complexSourcesA_intAtN14 _root_.OSR.Toolkit.complexSourcesA_intAtN13 _root_.OSR.Toolkit.complexSourcesA_intAtN12 _root_.OSR.Toolkit.complexSourcesA_intAtN11 _root_.OSR.Toolkit.complexSourcesA_intAtN10 _root_.OSR.Toolkit.complexSourcesA_intAtN1 _root_.OSR.Toolkit.complexSourcesA_add_sinh_one_ne _root_.OSR.Toolkit.complexSourcesA_add_sin_one_ne _root_.OSR.Toolkit.complexSourcesA_add_cosh_one_ne _root_.OSR.Toolkit.complexSourcesA_add_cos_one_ne
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.S6_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

noncomputable def env_rubi_4_1_9_r5 : String → ℂ := (fun s => if s = "e" then (1 : ℂ) else if s = "p" then (3 : ℂ) else 0)

/-- complex: counterexample at x=1 with e=1, p=3, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_9_r5_refuted_complex). -/
theorem rule7_counterexample_complex : ¬ rule7.Holds .complex := by
  apply SourceComplex.badRec rule7 rfl env_rubi_4_1_9_r5 (1)
  · intro i hi
    simp only [rule7, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule7 env_rubi_4_1_9_r5
  · source_complex_near rule7 env_rubi_4_1_9_r5
  · intro Φ
    cnorm rule7 env_rubi_4_1_9_r5

noncomputable def env_rubi_4_1_9_r6 : String → ℂ := (fun s => if s = "e" then (1 : ℂ) else if s = "p" then (3 : ℂ) else 0)

/-- complex: counterexample at x=1 with e=1, p=3, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_9_r6_refuted_complex). -/
theorem rule8_counterexample_complex : ¬ rule8.Holds .complex := by
  apply SourceComplex.badRec rule8 rfl env_rubi_4_1_9_r6 (1)
  · intro i hi
    simp only [rule8, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule8 env_rubi_4_1_9_r6
  · source_complex_near rule8 env_rubi_4_1_9_r6
  · intro Φ
    cnorm rule8 env_rubi_4_1_9_r6

end

section
attribute [local simp] _root_.OSR.Toolkit.complexSourcesB_intAtP9 _root_.OSR.Toolkit.complexSourcesB_intAtP8 _root_.OSR.Toolkit.complexSourcesB_intAtP7 _root_.OSR.Toolkit.complexSourcesB_intAtP6 _root_.OSR.Toolkit.complexSourcesB_intAtP5 _root_.OSR.Toolkit.complexSourcesB_intAtP4 _root_.OSR.Toolkit.complexSourcesB_intAtP3 _root_.OSR.Toolkit.complexSourcesB_intAtP2 _root_.OSR.Toolkit.complexSourcesB_intAtP14 _root_.OSR.Toolkit.complexSourcesB_intAtP13 _root_.OSR.Toolkit.complexSourcesB_intAtP12 _root_.OSR.Toolkit.complexSourcesB_intAtP11 _root_.OSR.Toolkit.complexSourcesB_intAtP10 _root_.OSR.Toolkit.complexSourcesB_intAtP1 _root_.OSR.Toolkit.complexSourcesB_intAtP0 _root_.OSR.Toolkit.complexSourcesB_intAtN9 _root_.OSR.Toolkit.complexSourcesB_intAtN8 _root_.OSR.Toolkit.complexSourcesB_intAtN7 _root_.OSR.Toolkit.complexSourcesB_intAtN6 _root_.OSR.Toolkit.complexSourcesB_intAtN5 _root_.OSR.Toolkit.complexSourcesB_intAtN4 _root_.OSR.Toolkit.complexSourcesB_intAtN3 _root_.OSR.Toolkit.complexSourcesB_intAtN2 _root_.OSR.Toolkit.complexSourcesB_intAtN14 _root_.OSR.Toolkit.complexSourcesB_intAtN13 _root_.OSR.Toolkit.complexSourcesB_intAtN12 _root_.OSR.Toolkit.complexSourcesB_intAtN11 _root_.OSR.Toolkit.complexSourcesB_intAtN10 _root_.OSR.Toolkit.complexSourcesB_intAtN1 _root_.OSR.Toolkit.complexSourcesB_add_sinh_one_ne _root_.OSR.Toolkit.complexSourcesB_add_sin_one_ne _root_.OSR.Toolkit.complexSourcesB_add_cosh_one_ne _root_.OSR.Toolkit.complexSourcesB_add_cos_one_ne
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.S4_1_6.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

noncomputable def env_rubi_4_1_9_r2 : String → ℂ := (fun s => if s = "p" then (1 : ℂ) else 0)

/-- complex: counterexample at x=1 with p=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_9_r2_refuted_complex). -/
theorem rule2_counterexample_complex : ¬ rule2.Holds .complex := by
  apply SourceComplex.badRec rule2 rfl env_rubi_4_1_9_r2 (1)
  · intro i hi
    simp only [rule2, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule2 env_rubi_4_1_9_r2
  · source_complex_near rule2 env_rubi_4_1_9_r2
  · intro Φ
    cnorm rule2 env_rubi_4_1_9_r2

noncomputable def env_rubi_4_1_9_r1 : String → ℂ := (fun s => if s = "p" then (1 : ℂ) else 0)

/-- complex: counterexample at x=1 with p=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_9_r1_refuted_complex). -/
theorem rule1_counterexample_complex : ¬ rule1.Holds .complex := by
  apply SourceComplex.badRec rule1 rfl env_rubi_4_1_9_r1 (1)
  · intro i hi
    simp only [rule1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule1 env_rubi_4_1_9_r1
  · source_complex_near rule1 env_rubi_4_1_9_r1
  · intro Φ
    cnorm rule1 env_rubi_4_1_9_r1

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_9_r1 with non-degeneracy conditions (numerically checked) -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_4_1_9_r1_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13094
  description := "RUBI 4.1.9 #1"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:1" "4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p.m#1"

/-- integration.rubi_4_1_9_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_4_1_9_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 12861
  description := "RUBI 4.1.9 #2"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:2" "4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p.m#2"

/-- integration.rubi_4_1_9_r5 with non-degeneracy conditions (numerically checked) -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_4_1_9_r5_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 12631
  description := "RUBI 4.1.9 #5"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:5" "4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p.m#5"

/-- integration.rubi_4_1_9_r6 with non-degeneracy conditions (numerically checked) -/
def rule8_nondegenerate : CRule where
  id := "integration.rubi_4_1_9_r6_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 12723
  description := "RUBI 4.1.9 #6"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:6" "4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p.m#6"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at e = 1, p = 3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi419r5_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule7_counterexample_real : ¬ rule7.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule7.conditions rule7.body rule7.result rule7.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "e" then (1 : ℝ) else if s = "p" then (3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule7, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule7, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule7.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "e" then (1 : ℝ) else if s = "p" then (3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule7, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule7, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule7, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at e = 1, p = 3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi419r6_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule8_counterexample_real : ¬ rule8.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule8.conditions rule8.body rule8.result rule8.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "e" then (1 : ℝ) else if s = "p" then (3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule8, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule8, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule8.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "e" then (1 : ℝ) else if s = "p" then (3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule8, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule8, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi419r2_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule2_counterexample_real : ¬ rule2.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule2.conditions rule2.body rule2.result rule2.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "p" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule2.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule2, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi419r1_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule1_counterexample_real : ¬ rule1.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule1.conditions rule1.body rule1.result rule1.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "p" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule1, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule1, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule1.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule1, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule1, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule1_nondegenerate.conditions rule1_nondegenerate.body
    rule1_nondegenerate.result rule1_nondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule1_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, S4.integrationRec249_iv2R] at h
    linear_combination h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq _ _).1 hkj
    rw [hn2, (intValue?_eq _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule1_nondegenerate.body →
      (k < 0 → Real.sin (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.sin (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkn, hkj, hkp] at h
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.sin (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.sin (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.real, hkn, e2p]
    exact ⟨hTw, hB⟩
  · filter_upwards with w
    simp [rule1_nondegenerate, Defined, eval, recEnv, Interp.real, S4.integrationRec249_ivm1R, hkp, h4l, hcl]
    exact hWc
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkn, e2p]
    have hfun : (fun w => eval Interp.real (recEnv env (rule1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule1_nondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule1_nondegenerate, eval, recEnv, Interp.real, S4.integrationRec249_ivm1R, hkp]
    have hEF : eval Interp.real (Function.update env "x" t) rule1_nondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "d" + env "e" * t)) ^ k + env "c" *
        (Real.sin (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rule1_nondegenerate, eval, Interp.real, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.sin (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule1_nondegenerate_complex : rule1_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule1_nondegenerate.conditions rule1_nondegenerate.body
    rule1_nondegenerate.result rule1_nondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule1_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, S4.integrationRec249_iv2C] at h
    linear_combination h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.complex, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.complex, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.complex, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq _ _).1 hkj
    rw [hn2, (intValue?_eq _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule1_nondegenerate.body →
      (k < 0 → Complex.sin (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.sin (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rule1_nondegenerate, Defined, eval, Interp.complex, hkn, hkj, hkp] at h
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.sin (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.sin (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.sin (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.complex, hkn, e2p]
    exact ⟨hTw, hB⟩
  · filter_upwards with w
    simp [rule1_nondegenerate, Defined, eval, recEnv, Interp.complex, S4.integrationRec249_ivm1C, hkp, h4l, hcl]
    exact hWc
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkn, e2p]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule1_nondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule1_nondegenerate, eval, recEnv, Interp.complex, S4.integrationRec249_ivm1C, hkp]
    have hEF : eval Interp.complex (Function.update env "x" t) rule1_nondegenerate.body =
        (env "a" + env "b" * (Complex.sin (env "d" + env "e" * t)) ^ k + env "c" *
        (Complex.sin (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rule1_nondegenerate, eval, Interp.complex, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.sin (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.sin (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result rule2_nondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule2_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, S4.integrationRec249_iv2R] at h
    linear_combination h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq _ _).1 hkj
    rw [hn2, (intValue?_eq _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule2_nondegenerate.body →
      (k < 0 → Real.cos (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cos (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkn, hkj, hkp] at h
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cos (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.cos (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.real, hkn, e2p]
    exact ⟨hTw, hB⟩
  · filter_upwards with w
    simp [rule2_nondegenerate, Defined, eval, recEnv, Interp.real, S4.integrationRec249_ivm1R, hkp, h4l, hcl]
    exact hWc
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkn, e2p]
    have hfun : (fun w => eval Interp.real (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule2_nondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, Interp.real, S4.integrationRec249_ivm1R, hkp]
    have hEF : eval Interp.real (Function.update env "x" t) rule2_nondegenerate.body =
        (env "a" + env "b" * (Real.cos (env "d" + env "e" * t)) ^ k + env "c" *
        (Real.cos (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rule2_nondegenerate, eval, Interp.real, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.cos (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result rule2_nondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule2_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, S4.integrationRec249_iv2C] at h
    linear_combination h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq _ _).1 hkj
    rw [hn2, (intValue?_eq _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule2_nondegenerate.body →
      (k < 0 → Complex.cos (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cos (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, hkn, hkj, hkp] at h
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cos (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.cos (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.cos (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.complex, hkn, e2p]
    exact ⟨hTw, hB⟩
  · filter_upwards with w
    simp [rule2_nondegenerate, Defined, eval, recEnv, Interp.complex, S4.integrationRec249_ivm1C, hkp, h4l, hcl]
    exact hWc
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkn, e2p]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule2_nondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, Interp.complex, S4.integrationRec249_ivm1C, hkp]
    have hEF : eval Interp.complex (Function.update env "x" t) rule2_nondegenerate.body =
        (env "a" + env "b" * (Complex.cos (env "d" + env "e" * t)) ^ k + env "c" *
        (Complex.cos (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rule2_nondegenerate, eval, Interp.complex, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.cos (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.cos (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule7_nondegenerate.conditions rule7_nondegenerate.body
    rule7_nondegenerate.result rule7_nondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule7_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule7_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, S4.integrationRec251_iv2R] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.real, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.real, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.real, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.real, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq _ _).1 hkj
    rw [hn2, (intValue?_eq _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rule7_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule7_nondegenerate.body →
      (mm < 0 → Real.sin (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Real.sin (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.sin (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rule7_nondegenerate, Defined, eval, Interp.real, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.sin (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.sin (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.real, hkM, hkn, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule7_nondegenerate, Defined, eval, recEnv, Interp.real, S4.integrationRec251_ivm1R, hkp, h4l, hcl]
    exact hWc
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Real.sin (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkM, hkn, e2p]
    have hfun : (fun w => eval Interp.real (recEnv env (rule7_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule7_nondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule7_nondegenerate, eval, recEnv, Interp.real, S4.integrationRec251_ivm1R, hkp]
    have hEF : eval Interp.real (Function.update env "x" t) rule7_nondegenerate.body =
        (Real.sin (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.sin (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rule7_nondegenerate, eval, Interp.real, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.sin (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule7_nondegenerate_complex : rule7_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule7_nondegenerate.conditions rule7_nondegenerate.body
    rule7_nondegenerate.result rule7_nondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule7_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule7_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, S4.integrationRec251_iv2C] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.complex, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.complex, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.complex, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.complex, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq _ _).1 hkj
    rw [hn2, (intValue?_eq _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rule7_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule7_nondegenerate.body →
      (mm < 0 → Complex.sin (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Complex.sin (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.sin (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rule7_nondegenerate, Defined, eval, Interp.complex, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.sin (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.sin (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.sin (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.complex, hkM, hkn, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule7_nondegenerate, Defined, eval, recEnv, Interp.complex, S4.integrationRec251_ivm1C, hkp, h4l, hcl]
    exact hWc
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Complex.sin (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkM, hkn, e2p]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule7_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule7_nondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule7_nondegenerate, eval, recEnv, Interp.complex, S4.integrationRec251_ivm1C, hkp]
    have hEF : eval Interp.complex (Function.update env "x" t) rule7_nondegenerate.body =
        (Complex.sin (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Complex.sin (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.sin (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rule7_nondegenerate, eval, Interp.complex, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.sin (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.sin (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule8_nondegenerate_real : rule8_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule8_nondegenerate.conditions rule8_nondegenerate.body
    rule8_nondegenerate.result rule8_nondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule8_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule8_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, S4.integrationRec251_iv2R] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_nondegenerate, Defined, eval, Interp.real, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_nondegenerate, Defined, eval, Interp.real, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_nondegenerate, Defined, eval, Interp.real, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_nondegenerate, Defined, eval, Interp.real, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq _ _).1 hkj
    rw [hn2, (intValue?_eq _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rule8_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule8_nondegenerate.body →
      (mm < 0 → Real.cos (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Real.cos (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cos (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rule8_nondegenerate, Defined, eval, Interp.real, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cos (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule8_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.cos (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.real, hkM, hkn, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule8_nondegenerate, Defined, eval, recEnv, Interp.real, S4.integrationRec251_ivm1R, hkp, h4l, hcl]
    exact hWc
  · simp only [rule8_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Real.cos (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkM, hkn, e2p]
    have hfun : (fun w => eval Interp.real (recEnv env (rule8_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule8_nondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule8_nondegenerate, eval, recEnv, Interp.real, S4.integrationRec251_ivm1R, hkp]
    have hEF : eval Interp.real (Function.update env "x" t) rule8_nondegenerate.body =
        (Real.cos (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.cos (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rule8_nondegenerate, eval, Interp.real, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.cos (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule8_nondegenerate_complex : rule8_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule8_nondegenerate.conditions rule8_nondegenerate.body
    rule8_nondegenerate.result rule8_nondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule8_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule8_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, S4.integrationRec251_iv2C] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_nondegenerate, Defined, eval, Interp.complex, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_nondegenerate, Defined, eval, Interp.complex, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_nondegenerate, Defined, eval, Interp.complex, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_nondegenerate, Defined, eval, Interp.complex, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq _ _).1 hkj
    rw [hn2, (intValue?_eq _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rule8_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule8_nondegenerate.body →
      (mm < 0 → Complex.cos (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Complex.cos (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cos (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rule8_nondegenerate, Defined, eval, Interp.complex, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cos (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule8_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.cos (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.cos (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.complex, hkM, hkn, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule8_nondegenerate, Defined, eval, recEnv, Interp.complex, S4.integrationRec251_ivm1C, hkp, h4l, hcl]
    exact hWc
  · simp only [rule8_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Complex.cos (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkM, hkn, e2p]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule8_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule8_nondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule8_nondegenerate, eval, recEnv, Interp.complex, S4.integrationRec251_ivm1C, hkp]
    have hEF : eval Interp.complex (Function.update env "x" t) rule8_nondegenerate.body =
        (Complex.cos (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Complex.cos (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.cos (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rule8_nondegenerate, eval, Interp.complex, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.cos (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.cos (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 4.1.9 #11 fails over `ℝ` at `b = 0` and `c = 0` and `e = 0` and `n = 0` and `n2 = 0` and `p =
0`, `m = -2`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rule17_fractional_counterexample_real : ¬rule17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule17 h (by simp [rule17, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "n" then 0
      else if s = "n2" then 0 else if s = "p" then 0 else if s = "m" then -2 else 1)
    (by real_defined [rule17, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule17, h0, h0.ne', pow_pos h0 2, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats])
  real_defined [rule17, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats] at hΦ

/-- 4.1.9 #12 fails over `ℝ` at `b = 0` and `c = 0` and `e = 0` and `n = 0` and `n2 = 0` and `p =
0`, `m = -2`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rule18_fractional_counterexample_real : ¬rule18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule18 h (by simp [rule18, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "n" then 0
      else if s = "n2" then 0 else if s = "p" then 0 else if s = "m" then -2 else 1)
    (by real_defined [rule18, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule18, h0, h0.ne', pow_pos h0 2, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats])
  real_defined [rule18, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.9 #1: a perfect square, with an integer outer exponent. -/
theorem rubi419r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule1_nondegenerate.conditions
      rule1_nondegenerate.body rule1_nondegenerate.result
      rule1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, -⟩, hb2⟩ := hF
  obtain ⟨rfl, he1, ⟨k, hk⟩, ⟨h4, hc⟩, h4p, hcp⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hW (x : 𝕜) (h : P.powDefined (I.sin (d + e * x)) n) : P.pow (I.sin (d + e * x)) (2 * n) =
    P.pow (I.sin (d + e * x)) n ^ 2 := by
    have h := (al.mul_int _ _ 2 h).2
    rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h
    rw [h]
    exact zpow_ofNat _ _
  have hz (x : 𝕜) (h1 : P.powDefined (I.sin (d + e * x)) n)
      (h2 : P.powDefined (a + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin (d + e * x))
        (2 * n)) k) :
      b + 2 * c * P.pow (I.sin (d + e * x)) n ≠ 0 := by
    have h0 := K.ne_zero _ _ h2
    rw [hW x h1] at h0
    have hc0 := K.ne_zero _ _ hc
    intro h
    have h3 : (4 * c) * (a + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin (d + e * x)) n ^ 2)
      = 0 := by
      linear_combination (b + 2 * c * P.pow (I.sin (d + e * x)) n) * h - he1
    exact (mul_ne_zero (mul_ne_zero (K.ne_zero _ _ h4) hc0) h0) h3
  have e2 : (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.sin (d + e * x)) n) (2 * k) :=
    (hb1.and hb2).mono fun x h => e2 ▸ K.int_defined _ _ (hz x h.1 h.2)
  refine ⟨⟨hb1, hd1⟩, fun Φ h1 => ⟨⟨⟨h4, hc⟩, Or.inl ⟨h4p, hcp⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hsq : (b + 2 * c * P.pow (I.sin (d + e * t)) n) ^ 2 =
      4 * c * (a + b * P.pow (I.sin (d + e * t)) n + c * P.pow (I.sin (d + e * t)) n ^ 2) := by
    linear_combination he1
  rw [e2, hW t hb1.self_of_nhds]
  simp only [K.pow_int] at *
  rw [zpow_mul, zpow_ofNat, hsq, mul_zpow, mul_zpow]
  field_simp

theorem rule1_nondegenerate_fractional_real : rule1_nondegenerate.HoldsF .real :=
  rubi419r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rule1_nondegenerate_fractional_complex : rule1_nondegenerate.HoldsF .complex :=
  rubi419r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

/-- 4.1.9 #2: a perfect square, with an integer outer exponent. -/
theorem rubi419r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body rule2_nondegenerate.result
      rule2_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, -⟩, hb2⟩ := hF
  obtain ⟨rfl, he1, ⟨k, hk⟩, ⟨h4, hc⟩, h4p, hcp⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hW (x : 𝕜) (h : P.powDefined (I.cos (d + e * x)) n) : P.pow (I.cos (d + e * x)) (2 * n) =
    P.pow (I.cos (d + e * x)) n ^ 2 := by
    have h := (al.mul_int _ _ 2 h).2
    rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h
    rw [h]
    exact zpow_ofNat _ _
  have hz (x : 𝕜) (h1 : P.powDefined (I.cos (d + e * x)) n)
      (h2 : P.powDefined (a + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos (d + e * x))
        (2 * n)) k) :
      b + 2 * c * P.pow (I.cos (d + e * x)) n ≠ 0 := by
    have h0 := K.ne_zero _ _ h2
    rw [hW x h1] at h0
    have hc0 := K.ne_zero _ _ hc
    intro h
    have h3 : (4 * c) * (a + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos (d + e * x)) n ^ 2)
      = 0 := by
      linear_combination (b + 2 * c * P.pow (I.cos (d + e * x)) n) * h - he1
    exact (mul_ne_zero (mul_ne_zero (K.ne_zero _ _ h4) hc0) h0) h3
  have e2 : (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.cos (d + e * x)) n) (2 * k) :=
    (hb1.and hb2).mono fun x h => e2 ▸ K.int_defined _ _ (hz x h.1 h.2)
  refine ⟨⟨hb1, hd1⟩, fun Φ h1 => ⟨⟨⟨h4, hc⟩, Or.inl ⟨h4p, hcp⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hsq : (b + 2 * c * P.pow (I.cos (d + e * t)) n) ^ 2 =
      4 * c * (a + b * P.pow (I.cos (d + e * t)) n + c * P.pow (I.cos (d + e * t)) n ^ 2) := by
    linear_combination he1
  rw [e2, hW t hb1.self_of_nhds]
  simp only [K.pow_int] at *
  rw [zpow_mul, zpow_ofNat, hsq, mul_zpow, mul_zpow]
  field_simp

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  rubi419r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  rubi419r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

/-- 4.1.9 #5: a perfect square, with an integer outer exponent. -/
theorem rubi419r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body rule7_nondegenerate.result
      rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hbm, ⟨hb1, -⟩, hb2⟩ := hF
  obtain ⟨rfl, he1, ⟨k, hk⟩, ⟨h4, hc⟩, h4p, hcp⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hW (x : 𝕜) (h : P.powDefined (I.sin (d + e * x)) n) : P.pow (I.sin (d + e * x)) (2 * n) =
    P.pow (I.sin (d + e * x)) n ^ 2 := by
    have h := (al.mul_int _ _ 2 h).2
    rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h
    rw [h]
    exact zpow_ofNat _ _
  have hz (x : 𝕜) (h1 : P.powDefined (I.sin (d + e * x)) n)
      (h2 : P.powDefined (a + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin (d + e * x))
        (2 * n)) k) :
      b + 2 * c * P.pow (I.sin (d + e * x)) n ≠ 0 := by
    have h0 := K.ne_zero _ _ h2
    rw [hW x h1] at h0
    have hc0 := K.ne_zero _ _ hc
    intro h
    have h3 : (4 * c) * (a + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin (d + e * x)) n ^ 2)
      = 0 := by
      linear_combination (b + 2 * c * P.pow (I.sin (d + e * x)) n) * h - he1
    exact (mul_ne_zero (mul_ne_zero (K.ne_zero _ _ h4) hc0) h0) h3
  have e2 : (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.sin (d + e * x)) n) (2 * k) :=
    (hb1.and hb2).mono fun x h => e2 ▸ K.int_defined _ _ (hz x h.1 h.2)
  refine ⟨⟨hbm, hb1, hd1⟩, fun Φ h1 => ⟨⟨⟨h4, hc⟩, Or.inl ⟨h4p, hcp⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hsq : (b + 2 * c * P.pow (I.sin (d + e * t)) n) ^ 2 =
      4 * c * (a + b * P.pow (I.sin (d + e * t)) n + c * P.pow (I.sin (d + e * t)) n ^ 2) := by
    linear_combination he1
  rw [e2, hW t hb1.self_of_nhds]
  simp only [K.pow_int] at *
  rw [zpow_mul, zpow_ofNat, hsq, mul_zpow, mul_zpow]
  field_simp

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  rubi419r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  rubi419r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

/-- 4.1.9 #6: a perfect square, with an integer outer exponent. -/
theorem rubi419r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions
      rule8_nondegenerate.body rule8_nondegenerate.result
      rule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule8_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hbm, ⟨hb1, -⟩, hb2⟩ := hF
  obtain ⟨rfl, he1, ⟨k, hk⟩, ⟨h4, hc⟩, h4p, hcp⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hW (x : 𝕜) (h : P.powDefined (I.cos (d + e * x)) n) : P.pow (I.cos (d + e * x)) (2 * n) =
    P.pow (I.cos (d + e * x)) n ^ 2 := by
    have h := (al.mul_int _ _ 2 h).2
    rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h
    rw [h]
    exact zpow_ofNat _ _
  have hz (x : 𝕜) (h1 : P.powDefined (I.cos (d + e * x)) n)
      (h2 : P.powDefined (a + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos (d + e * x))
        (2 * n)) k) :
      b + 2 * c * P.pow (I.cos (d + e * x)) n ≠ 0 := by
    have h0 := K.ne_zero _ _ h2
    rw [hW x h1] at h0
    have hc0 := K.ne_zero _ _ hc
    intro h
    have h3 : (4 * c) * (a + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos (d + e * x)) n ^ 2)
      = 0 := by
      linear_combination (b + 2 * c * P.pow (I.cos (d + e * x)) n) * h - he1
    exact (mul_ne_zero (mul_ne_zero (K.ne_zero _ _ h4) hc0) h0) h3
  have e2 : (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.cos (d + e * x)) n) (2 * k) :=
    (hb1.and hb2).mono fun x h => e2 ▸ K.int_defined _ _ (hz x h.1 h.2)
  refine ⟨⟨hbm, hb1, hd1⟩, fun Φ h1 => ⟨⟨⟨h4, hc⟩, Or.inl ⟨h4p, hcp⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hsq : (b + 2 * c * P.pow (I.cos (d + e * t)) n) ^ 2 =
      4 * c * (a + b * P.pow (I.cos (d + e * t)) n + c * P.pow (I.cos (d + e * t)) n ^ 2) := by
    linear_combination he1
  rw [e2, hW t hb1.self_of_nhds]
  simp only [K.pow_int] at *
  rw [zpow_mul, zpow_ofNat, hsq, mul_zpow, mul_zpow]
  field_simp

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
  rubi419r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF .complex :=
  rubi419r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S4_1_9
