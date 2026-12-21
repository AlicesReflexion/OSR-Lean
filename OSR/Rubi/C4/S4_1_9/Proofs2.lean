module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.Handoff.SourceComplexWitness
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1_6.Proofs2
public import OSR.Rubi.C4.S4_1_9.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.ComplexSourcesB
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_4StatedCounterexamplesMore

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_9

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

noncomputable def env_rubi_4_1_9_r29 : String → ℂ := (fun s => if s = "n" then (1 : ℂ) else 0)

/-- complex: counterexample at x=1 with n=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_9_r29_refuted_complex). -/
theorem rule45_counterexample_complex : ¬ rule45.Holds .complex := by
  apply SourceComplex.badRec rule45 rfl env_rubi_4_1_9_r29 (1)
  · intro i hi
    simp only [rule45, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule45 env_rubi_4_1_9_r29
  · source_complex_near rule45 env_rubi_4_1_9_r29
  · intro Φ
    cnorm rule45 env_rubi_4_1_9_r29

noncomputable def env_rubi_4_1_9_r30 : String → ℂ := (fun s => if s = "n" then (1 : ℂ) else 0)

/-- complex: counterexample at x=1 with n=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_9_r30_refuted_complex). -/
theorem rule46_counterexample_complex : ¬ rule46.Holds .complex := by
  apply SourceComplex.badRec rule46 rfl env_rubi_4_1_9_r30 (1)
  · intro i hi
    simp only [rule46, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule46 env_rubi_4_1_9_r30
  · source_complex_near rule46 env_rubi_4_1_9_r30
  · intro Φ
    cnorm rule46 env_rubi_4_1_9_r30

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_9_r29 with non-degeneracy conditions (numerically checked) -/
def rule45_nondegenerate : CRule where
  id := "integration.rubi_4_1_9_r29_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0)]
  priority := 13004
  description := "RUBI 4.1.9 #29"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:29" "4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p.m#29"

/-- integration.rubi_4_1_9_r30 with non-degeneracy conditions (numerically checked) -/
def rule46_nondegenerate : CRule where
  id := "integration.rubi_4_1_9_r30_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0)]
  priority := 13095
  description := "RUBI 4.1.9 #30"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:30" "4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p.m#30"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at n = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi419r29_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule45_counterexample_real : ¬ rule45.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule45.conditions rule45.body rule45.result rule45.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "n" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule45, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule45, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule45.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "n" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule45, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule45, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule45, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at n = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi419r30_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule46_counterexample_real : ¬ rule46.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule46.conditions rule46.body rule46.result rule46.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "n" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule46, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule46, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule46.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "n" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule46, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule46, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule46, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule45_nondegenerate_real : rule45_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule45_nondegenerate.conditions rule45_nondegenerate.body
    rule45_nondegenerate.result rule45_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule45_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, S4.integrationRec251_iv2R] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule45_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rule45_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule45_nondegenerate.body →
      (l < 0 → env "a" + env "b" * Real.sin (env "d" + env "e" * w) + env "c" *
          Real.sin (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rule45_nondegenerate, Defined, eval, Interp.real, hkp, S4.integrationRec251_iv2R] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Real.sin (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Real.sin (env "d" + env "e" * w) + env "c" *
          Real.sin (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule45_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hQw := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Real.sin (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Real.sin (env "d" + env "e" * w) + env "c" *
            Real.sin (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.real, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule45_nondegenerate, Defined, eval, recEnv, Interp.real, S4.integrationRec251_ivm1R, hkp, h4l, hcl]
    exact hWc
  · simp only [rule45_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Real.sin (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Real.sin (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, e2p]
    have hfun : (fun w => eval Interp.real (recEnv env (rule45_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule45_nondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule45_nondegenerate, eval, recEnv, Interp.real, S4.integrationRec251_ivm1R, hkp]
    have hEF : eval Interp.real (Function.update env "x" t) rule45_nondegenerate.body =
        (env "A" + env "B" * Real.sin (env "d" + env "e" * t)) *
            (env "a" + env "b" * Real.sin (env "d" + env "e" * t) + env "c" *
            Real.sin (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rule45_nondegenerate, eval, Interp.real, hkp, S4.integrationRec251_iv2R]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Real.sin (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Real.sin (env "d" + env "e" * t) + env "c" *
            Real.sin (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule45_nondegenerate_complex : rule45_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule45_nondegenerate.conditions rule45_nondegenerate.body
    rule45_nondegenerate.result rule45_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule45_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, S4.integrationRec251_iv2C] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule45_nondegenerate, Defined, eval, Interp.complex, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rule45_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule45_nondegenerate.body →
      (l < 0 → env "a" + env "b" * Complex.sin (env "d" + env "e" * w) + env "c" *
          Complex.sin (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rule45_nondegenerate, Defined, eval, Interp.complex, hkp, S4.integrationRec251_iv2C] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Complex.sin (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Complex.sin (env "d" + env "e" * w) + env "c" *
          Complex.sin (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule45_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hQw := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Complex.sin (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Complex.sin (env "d" + env "e" * w) + env "c" *
            Complex.sin (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.complex, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule45_nondegenerate, Defined, eval, recEnv, Interp.complex, S4.integrationRec251_ivm1C, hkp, h4l, hcl]
    exact hWc
  · simp only [rule45_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Complex.sin (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Complex.sin (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, e2p]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule45_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule45_nondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule45_nondegenerate, eval, recEnv, Interp.complex, S4.integrationRec251_ivm1C, hkp]
    have hEF : eval Interp.complex (Function.update env "x" t) rule45_nondegenerate.body =
        (env "A" + env "B" * Complex.sin (env "d" + env "e" * t)) *
            (env "a" + env "b" * Complex.sin (env "d" + env "e" * t) + env "c" *
            Complex.sin (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rule45_nondegenerate, eval, Interp.complex, hkp, S4.integrationRec251_iv2C]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Complex.sin (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Complex.sin (env "d" + env "e" * t) + env "c" *
            Complex.sin (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule46_nondegenerate_real : rule46_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule46_nondegenerate.conditions rule46_nondegenerate.body
    rule46_nondegenerate.result rule46_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule46_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, S4.integrationRec251_iv2R] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule46_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rule46_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule46_nondegenerate.body →
      (l < 0 → env "a" + env "b" * Real.cos (env "d" + env "e" * w) + env "c" *
          Real.cos (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rule46_nondegenerate, Defined, eval, Interp.real, hkp, S4.integrationRec251_iv2R] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Real.cos (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Real.cos (env "d" + env "e" * w) + env "c" *
          Real.cos (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule46_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hQw := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Real.cos (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Real.cos (env "d" + env "e" * w) + env "c" *
            Real.cos (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.real, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule46_nondegenerate, Defined, eval, recEnv, Interp.real, S4.integrationRec251_ivm1R, hkp, h4l, hcl]
    exact hWc
  · simp only [rule46_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Real.cos (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Real.cos (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, e2p]
    have hfun : (fun w => eval Interp.real (recEnv env (rule46_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule46_nondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule46_nondegenerate, eval, recEnv, Interp.real, S4.integrationRec251_ivm1R, hkp]
    have hEF : eval Interp.real (Function.update env "x" t) rule46_nondegenerate.body =
        (env "A" + env "B" * Real.cos (env "d" + env "e" * t)) *
            (env "a" + env "b" * Real.cos (env "d" + env "e" * t) + env "c" *
            Real.cos (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rule46_nondegenerate, eval, Interp.real, hkp, S4.integrationRec251_iv2R]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Real.cos (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Real.cos (env "d" + env "e" * t) + env "c" *
            Real.cos (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule46_nondegenerate_complex : rule46_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule46_nondegenerate.conditions rule46_nondegenerate.body
    rule46_nondegenerate.result rule46_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule46_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, S4.integrationRec251_iv2C] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule46_nondegenerate, Defined, eval, Interp.complex, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rule46_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule46_nondegenerate.body →
      (l < 0 → env "a" + env "b" * Complex.cos (env "d" + env "e" * w) + env "c" *
          Complex.cos (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rule46_nondegenerate, Defined, eval, Interp.complex, hkp, S4.integrationRec251_iv2C] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Complex.cos (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Complex.cos (env "d" + env "e" * w) + env "c" *
          Complex.cos (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule46_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hQw := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Complex.cos (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Complex.cos (env "d" + env "e" * w) + env "c" *
            Complex.cos (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.complex, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule46_nondegenerate, Defined, eval, recEnv, Interp.complex, S4.integrationRec251_ivm1C, hkp, h4l, hcl]
    exact hWc
  · simp only [rule46_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Complex.cos (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Complex.cos (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, e2p]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule46_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule46_nondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule46_nondegenerate, eval, recEnv, Interp.complex, S4.integrationRec251_ivm1C, hkp]
    have hEF : eval Interp.complex (Function.update env "x" t) rule46_nondegenerate.body =
        (env "A" + env "B" * Complex.cos (env "d" + env "e" * t)) *
            (env "a" + env "b" * Complex.cos (env "d" + env "e" * t) + env "c" *
            Complex.cos (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rule46_nondegenerate, eval, Interp.complex, hkp, S4.integrationRec251_iv2C]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Complex.cos (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Complex.cos (env "d" + env "e" * t) + env "c" *
            Complex.cos (env "d" + env "e" * t) ^ 2)) ^ l := by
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

/-- 4.1.9 #17 fails over `ℝ` at `b = 0` and `c = 0` and `e = 0` and `n = 0` and `n2 = 0` and `p =
0`, `m = -2`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rule27_fractional_counterexample_real : ¬rule27.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule27 h (by simp [rule27, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "n" then 0
      else if s = "n2" then 0 else if s = "p" then 0 else if s = "m" then -2 else 1)
    (by real_defined [rule27, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule27, h0, h0.ne', pow_pos h0 2, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats])
  real_defined [rule27, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats] at hΦ

/-- 4.1.9 #18 fails over `ℝ` at `b = 0` and `c = 0` and `e = 0` and `n = 0` and `n2 = 0` and `p =
0`, `m = -2`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rule28_fractional_counterexample_real : ¬rule28.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule28 h (by simp [rule28, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "n" then 0
      else if s = "n2" then 0 else if s = "p" then 0 else if s = "m" then -2 else 1)
    (by real_defined [rule28, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule28, h0, h0.ne', pow_pos h0 2, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats])
  real_defined [rule28, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats] at hΦ

/-- 4.1.9 #23 fails over `ℝ` at `b = 0` and `c = 0` and `e = 0` and `n = 0` and `n2 = 0` and `p =
0`, `m = -2`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rule37_fractional_counterexample_real : ¬rule37.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule37 h (by simp [rule37, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "n" then 0
      else if s = "n2" then 0 else if s = "p" then 0 else if s = "m" then -2 else 1)
    (by real_defined [rule37, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule37, h0, h0.ne', pow_pos h0 2, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats])
  real_defined [rule37, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats] at hΦ

/-- 4.1.9 #24 fails over `ℝ` at `b = 0` and `c = 0` and `e = 0` and `n = 0` and `n2 = 0` and `p =
0`, `m = -2`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rule38_fractional_counterexample_real : ¬rule38.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule38 h (by simp [rule38, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "n" then 0
      else if s = "n2" then 0 else if s = "p" then 0 else if s = "m" then -2 else 1)
    (by real_defined [rule38, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule38, h0, h0.ne', pow_pos h0 2, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats])
  real_defined [rule38, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats] at hΦ

end

end OSR.Rubi.S4_1_9
