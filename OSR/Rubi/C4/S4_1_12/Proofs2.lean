module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Decide
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.FinalSubst
public import OSR.Handoff.SourceComplexWitness
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_12.Lemmas
public import OSR.Rubi.C4.S4_1_12.Stated
public import OSR.Rubi.C4.S4_7_8.Proofs1
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec
public import OSR.Toolkit.IntegrationRec100
public import OSR.Toolkit.IntegrationRec14
public import OSR.Toolkit.IntegrationRec3
public import OSR.Toolkit.IntegrationRec68
public import OSR.Toolkit.IntegrationRec7
public import OSR.Toolkit.IntegrationRec8
public import OSR.Toolkit.IntegrationRec82
public import OSR.Toolkit.LocalSimp.ComplexSourcesC
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_12

section
attribute [local simp] _root_.OSR.Toolkit.complexSourcesC_intAtP9 _root_.OSR.Toolkit.complexSourcesC_intAtP8 _root_.OSR.Toolkit.complexSourcesC_intAtP7 _root_.OSR.Toolkit.complexSourcesC_intAtP6 _root_.OSR.Toolkit.complexSourcesC_intAtP5 _root_.OSR.Toolkit.complexSourcesC_intAtP4 _root_.OSR.Toolkit.complexSourcesC_intAtP3 _root_.OSR.Toolkit.complexSourcesC_intAtP2 _root_.OSR.Toolkit.complexSourcesC_intAtP14 _root_.OSR.Toolkit.complexSourcesC_intAtP13 _root_.OSR.Toolkit.complexSourcesC_intAtP12 _root_.OSR.Toolkit.complexSourcesC_intAtP11 _root_.OSR.Toolkit.complexSourcesC_intAtP10 _root_.OSR.Toolkit.complexSourcesC_intAtP1 _root_.OSR.Toolkit.complexSourcesC_intAtP0 _root_.OSR.Toolkit.complexSourcesC_intAtN9 _root_.OSR.Toolkit.complexSourcesC_intAtN8 _root_.OSR.Toolkit.complexSourcesC_intAtN7 _root_.OSR.Toolkit.complexSourcesC_intAtN6 _root_.OSR.Toolkit.complexSourcesC_intAtN5 _root_.OSR.Toolkit.complexSourcesC_intAtN4 _root_.OSR.Toolkit.complexSourcesC_intAtN3 _root_.OSR.Toolkit.complexSourcesC_intAtN2 _root_.OSR.Toolkit.complexSourcesC_intAtN14 _root_.OSR.Toolkit.complexSourcesC_intAtN13 _root_.OSR.Toolkit.complexSourcesC_intAtN12 _root_.OSR.Toolkit.complexSourcesC_intAtN11 _root_.OSR.Toolkit.complexSourcesC_intAtN10 _root_.OSR.Toolkit.complexSourcesC_intAtN1 _root_.OSR.Toolkit.complexSourcesC_add_sinh_one_ne _root_.OSR.Toolkit.complexSourcesC_add_sin_one_ne _root_.OSR.Toolkit.complexSourcesC_add_cosh_one_ne _root_.OSR.Toolkit.complexSourcesC_add_cos_one_ne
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
       all_goals first | (apply _root_.OSR.Rubi.S4_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

noncomputable def env_rubi_4_1_12_r32 : String → ℂ := (fun s => if s = "m" then (-1 : ℂ) else 0)

/-- complex: counterexample at x=1 with m=-1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The substituted result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_12_r32_refuted_complex). -/
theorem rule34_counterexample_complex : ¬ rule34.Holds .complex := by
  apply SourceComplex.badSubst rule34 rfl env_rubi_4_1_12_r32 (1)
  · intro i hi
    simp only [rule34, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule34 env_rubi_4_1_12_r32
  · source_complex_near rule34 env_rubi_4_1_12_r32
  · intro Φ
    cnorm rule34 env_rubi_4_1_12_r32

noncomputable def env_rubi_4_1_12_r31_b : String → ℂ := (fun s => if s = "m" then (-1 : ℂ) else 0)

/-- complex: counterexample at x=1 with m=-1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The substituted result is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_12_r31_b_refuted_complex). -/
theorem rule33_b_counterexample_complex : ¬ rule33_b.Holds .complex := by
  apply SourceComplex.badSubst rule33_b rfl env_rubi_4_1_12_r31_b (1)
  · intro i hi
    simp only [rule33_b, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule33_b env_rubi_4_1_12_r31_b
  · source_complex_near rule33_b env_rubi_4_1_12_r31_b
  · intro Φ
    cnorm rule33_b env_rubi_4_1_12_r31_b

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_12_r31_b with non-degeneracy conditions (numerically checked) -/
def rule33_bNondegenerate : CRule where
  id := "integration.rubi_4_1_12_r31_b_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "n") (.int 0)]
  priority := 19614
  description := "RUBI 4.1.12 #31"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:31" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#31"

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi4112r31yNondeg_field {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (I : Interp 𝕜) :
    AntiderivSubstHolds I "x" rule33_bNondegenerate.conditions rule33_bNondegenerate.body rule33_bNondegenerate.result rule33_bNondegenerate.integrals rule33_bNondegenerate.substs := by
  apply chain rule33_bNondegenerate.body (rule33_bNondegenerate.integrals[0]!).2 (rule33_bNondegenerate.substs[0]!).2
    (coefficient rule33_bNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:𝕜) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rule33_bNondegenerate.conditions[0]! ∈ rule33_bNondegenerate.conditions by simp [rule33_bNondegenerate])
  have g1 := hc _ (show rule33_bNondegenerate.conditions[1]! ∈ rule33_bNondegenerate.conditions by simp [rule33_bNondegenerate])
  rnorm [rule33_bNondegenerate, Cond.Holds, Defined, eval, im, i2] at g0 g1
  have hf := hF.self_of_nhds
  rnorm [rule33_bNondegenerate, Defined, eval] at hf
  obtain ⟨⟨m,hm,dm⟩,⟨n,hn,dn⟩⟩ := hf
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have eh : env "n"*2⁻¹ = ((m+1:ℤ):𝕜) := by push_cast; linear_combination -g0 + em
  have ih := (I.toInt?_eq _ _).2 eh
  have twice : n=(m+1)*2 := by exact_mod_cast (show (n:𝕜)=((m+1:ℤ):𝕜)*2 by rw [←en,←eh]; ring)
  have hmt : m+1 < 0 → t≠0 := fun h => dm (by omega)
  have near : m+1<0 → ∀ᶠ w in 𝓝 t, w≠0 := fun h => continuousAt_id.eventually_ne (hmt h)
  have pow2 : t^n=(t^(m+1))^2 := by rw [twice,zpow_mul]; norm_num
  have hd := hasDerivAt_zpow (m+1) t (or_iff_not_imp_left.2 (fun hh => by by_contra! h; exact hh (hmt h)))
  rnorm [rule33_bNondegenerate, coefficient, Defined, eval, im, i2, hm, hn, ih]
  simp only [one_div, ih, Option.some.injEq, exists_eq_left']
  refine ⟨g1, ?_, _, hd, ?_⟩
  · by_cases h : m+1<0
    · exact (near h).mono fun _ hw _ => hw
    · exact Filter.Eventually.of_forall fun _ q => (h q).elim
  rw [pow2]
  push_cast
  simp only [add_sub_cancel_right]
  have factor : (2:𝕜)*(env "n")⁻¹*((m:𝕜)+1) = 1 := by field_simp [g1]; push_cast at eh; linear_combination -2*eh
  linear_combination - (t^m * I.sin (env "a"+env "b"*(t^(m+1))^2)) * (factor)

theorem rule33_bNondegenerate_real : rule33_bNondegenerate.Holds .real := rubi4112r31yNondeg_field Interp.real

theorem rule33_bNondegenerate_complex : rule33_bNondegenerate.Holds .complex := rubi4112r31yNondeg_field Interp.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_12_r32 with non-degeneracy conditions (numerically checked) -/
def rule34_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r32_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "n") (.int 0)]
  priority := 19358
  description := "RUBI 4.1.12 #32"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:32" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#32"

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi4112r32Nondeg_field {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (I : Interp 𝕜) :
    AntiderivSubstHolds I "x" rule34_nondegenerate.conditions rule34_nondegenerate.body rule34_nondegenerate.result rule34_nondegenerate.integrals rule34_nondegenerate.substs := by
  apply chain rule34_nondegenerate.body (rule34_nondegenerate.integrals[0]!).2 (rule34_nondegenerate.substs[0]!).2
    (coefficient rule34_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:𝕜) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rule34_nondegenerate.conditions[0]! ∈ rule34_nondegenerate.conditions by simp [rule34_nondegenerate])
  have g1 := hc _ (show rule34_nondegenerate.conditions[1]! ∈ rule34_nondegenerate.conditions by simp [rule34_nondegenerate])
  rnorm [rule34_nondegenerate, Cond.Holds, Defined, eval, im, i2] at g0 g1
  have hf := hF.self_of_nhds
  rnorm [rule34_nondegenerate, Defined, eval] at hf
  obtain ⟨⟨m,hm,dm⟩,⟨n,hn,dn⟩⟩ := hf
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have eh : env "n"*2⁻¹ = ((m+1:ℤ):𝕜) := by push_cast; linear_combination -g0 + em
  have ih := (I.toInt?_eq _ _).2 eh
  have twice : n=(m+1)*2 := by exact_mod_cast (show (n:𝕜)=((m+1:ℤ):𝕜)*2 by rw [←en,←eh]; ring)
  have hmt : m+1 < 0 → t≠0 := fun h => dm (by omega)
  have near : m+1<0 → ∀ᶠ w in 𝓝 t, w≠0 := fun h => continuousAt_id.eventually_ne (hmt h)
  have pow2 : t^n=(t^(m+1))^2 := by rw [twice,zpow_mul]; norm_num
  have hd := hasDerivAt_zpow (m+1) t (or_iff_not_imp_left.2 (fun hh => by by_contra! h; exact hh (hmt h)))
  rnorm [rule34_nondegenerate, coefficient, Defined, eval, im, i2, hm, hn, ih]
  simp only [one_div, ih, Option.some.injEq, exists_eq_left']
  refine ⟨g1, ?_, _, hd, ?_⟩
  · by_cases h : m+1<0
    · exact (near h).mono fun _ hw _ => hw
    · exact Filter.Eventually.of_forall fun _ q => (h q).elim
  rw [pow2]
  push_cast
  simp only [add_sub_cancel_right]
  have factor : (2:𝕜)*(env "n")⁻¹*((m:𝕜)+1) = 1 := by field_simp [g1]; push_cast at eh; linear_combination -2*eh
  linear_combination - (t^m * I.cos (env "a"+env "b"*(t^(m+1))^2)) * (factor)

theorem rule34_nondegenerate_real : rule34_nondegenerate.Holds .real := rubi4112r32Nondeg_field Interp.real

theorem rule34_nondegenerate_complex : rule34_nondegenerate.Holds .complex := rubi4112r32Nondeg_field Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with m = 1, n = 1 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR1.r109_counterexample_real). -/
theorem rule36_counterexample_real : ¬ rule36.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule36.conditions rule36.body rule36.result rule36.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "m" then (1 : ℝ) else if s = "n" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule36, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule36, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule36.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" then (1 : ℝ) else if s = "n" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule36, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule36, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule36, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: with m = 3, n = 1, p = 2 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR1.r114_counterexample_real). -/
theorem rule47_counterexample_real : ¬ rule47.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule47.conditions rule47.body rule47.result rule47.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "m" then (3 : ℝ) else if s = "n" then (1 : ℝ) else if s = "p" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule47, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule47, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule47.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" then (3 : ℝ) else if s = "n" then (1 : ℝ) else if s = "p" then (2 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule47, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule47, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule47, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: with m = 3, n = 1, p = 3 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR1.r115_counterexample_real). -/
theorem rule48_counterexample_real : ¬ rule48.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule48.conditions rule48.body rule48.result rule48.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "m" then (3 : ℝ) else if s = "n" then (1 : ℝ) else if s = "p" then (3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule48, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule48, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule48.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" then (3 : ℝ) else if s = "n" then (1 : ℝ) else if s = "p" then (3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule48, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule48, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule48, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx1.r109_counterexample_complex). -/
theorem rule36_counterexample_complex : ¬ rule36.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule36.conditions rule36.body rule36.result rule36.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "m" then (1 : ℂ) else if s = "n" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "m" then (1 : ℂ) else if s = "n" then (1 : ℂ) else 0) (1 : ℂ) rule36.body (by simp [rule36, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule36, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule36.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "m" then (1 : ℂ) else if s = "n" then (1 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule36, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule36, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule36, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx1.r114_counterexample_complex). -/
theorem rule47_counterexample_complex : ¬ rule47.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule47.conditions rule47.body rule47.result rule47.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "m" then (3 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (2 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "m" then (3 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (2 : ℂ) else 0) (1 : ℂ) rule47.body (by simp [rule47, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule47, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule47.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "m" then (3 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (2 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule47, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule47, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule47, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx1.r115_counterexample_complex). -/
theorem rule48_counterexample_complex : ¬ rule48.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule48.conditions rule48.body rule48.result rule48.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "m" then (3 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (3 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "m" then (3 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (3 : ℂ) else 0) (1 : ℂ) rule48.body (by simp [rule48, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule48, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule48.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "m" then (3 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (3 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule48, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule48, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule48, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp62Cx1_cx_sqrt_eq_zero, S4_1.lp62Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp62Cx1_cx_sqrt_2, S4_1.lp62Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp62Cx1_cx_sqrt_3, S4_1.lp62Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp62Cx1_cx_sqrt_4, S4_1.lp62Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp62Cx1_cx_sqrt_5, S4_1.lp62Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp62Cx1_cx_sqrt_6, S4_1.lp62Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp62Cx1_cx_sqrt_7, S4_1.lp62Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp62Cx1_cx_sqrt_8, S4_1.lp62Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp62Cx1_cx_sqrt_9, S4_1.lp62Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp62Cx1_cx_sqrt_10, S4_1.lp62Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp62Cx1_cx_sqrt_11, S4_1.lp62Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp62Cx1_cx_sqrt_12, S4_1.lp62Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_4_1_12_r43 with NeQ[Multiply[Power[b, 2], Power[n, 2], Power[p, 2]], 0]; NeQ[Multiply[b, n, p], 0]; NeQ[p, 0] (numerically checked) -/
def rule45_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r43_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "n") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "n"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.var "p") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9051
  description := "rubi_4_1_12_r43 with NeQ[Multiply[Power[b, 2], Power[n, 2], Power[p, 2]], 0]; NeQ[Multiply[b, n, p], 0]; NeQ[p, 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:43" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#43"

/-- rubi_4_1_12_r44 with NeQ[Multiply[Power[b, 2], Power[n, 2], Power[p, 2]], 0]; NeQ[Multiply[b, n, p], 0]; NeQ[p, 0] (numerically checked) -/
def rule46_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r44_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "n") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.var "p") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9069
  description := "rubi_4_1_12_r44 with NeQ[Multiply[Power[b, 2], Power[n, 2], Power[p, 2]], 0]; NeQ[Multiply[b, n, p], 0]; NeQ[p, 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:44" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#44"

/-- rubi_4_1_12_r33 with NeQ[Multiply[d, n], 0] (numerically checked) -/
def rule35_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r33_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "n")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.app2 .add (.var "m") (.int 1)) (.var "n"),
    .ne (.app2 .mul (.var "d") (.var "n")) (.int 0)]
  priority := 9084
  description := "rubi_4_1_12_r33 with NeQ[Multiply[d, n], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:33" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#33"

/-- rubi_4_1_12_r34 with NeQ[Multiply[d, n], 0] (numerically checked) -/
def rule36_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r34_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.var "n"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.app2 .add (.var "m") (.int 1)) (.var "n"),
    .ne (.app2 .mul (.var "d") (.var "n")) (.int 0)]
  priority := 9097
  description := "rubi_4_1_12_r34 with NeQ[Multiply[d, n], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:34" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#34"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The addition formula proves `rule27`. -/
theorem sinAddPowOverX_holds (I : Interp 𝕜)
    (hadd : ∀ a b : 𝕜, I.sin (a + b) = I.sin a * I.cos b + I.cos a * I.sin b) :
    AntiderivRecHolds I "x" rule27.conditions rule27.body
      rule27.result rule27.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule27, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simpa [rule27, Defined, eval, Toolkit.integrationRec_toInt?_neg_one] using hw
  · exact Eventually.of_forall fun _ => by simp [rule27, Defined]
  · simp only [rule27, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule27.integrals.map (·.1)) Φ "x" w)
        rule27.result) =
        fun w => I.sin (env "c") * Φ "I1" w + I.cos (env "c") * Φ "I2" w := by
      funext w
      simp [rule27, eval, recEnv]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule27, eval, Toolkit.integrationRec_toInt?_neg_one, hadd]
    ring

theorem rule27_real : rule27.Holds .real :=
  sinAddPowOverX_holds Interp.real Real.sin_add

theorem rule27_complex : rule27.Holds .complex :=
  sinAddPowOverX_holds Interp.complex Complex.sin_add

/-- The addition formula proves `rule28`. -/
theorem cosAddPowOverX_holds (I : Interp 𝕜)
    (hadd : ∀ a b : 𝕜, I.cos (a + b) = I.cos a * I.cos b - I.sin a * I.sin b) :
    AntiderivRecHolds I "x" rule28.conditions rule28.body
      rule28.result rule28.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule28, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simpa [rule28, Defined, eval, Toolkit.integrationRec_toInt?_neg_one] using hw
  · exact Eventually.of_forall fun _ => by simp [rule28, Defined]
  · simp only [rule28, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule28.integrals.map (·.1)) Φ "x" w)
        rule28.result) =
        fun w => I.cos (env "c") * Φ "I1" w + -1 * I.sin (env "c") * Φ "I2" w := by
      funext w
      simp [rule28, eval, recEnv]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp only [rule28, eval, Interp.toInt?_cast, Function.update_self,
      Function.update_apply]
    simp [hadd]
    ring

theorem rule28_real : rule28.Holds .real :=
  cosAddPowOverX_holds Interp.real Real.cos_add

theorem rule28_complex : rule28.Holds .complex :=
  cosAddPowOverX_holds Interp.complex Complex.cos_add

/-- The half-angle formula proves `rule41`. -/
theorem powSinSq_holds (I : Interp 𝕜) (h2 : (2 : 𝕜) ≠ 0)
    (hsq : ∀ a y : 𝕜, I.sin (a + y * 2⁻¹) ^ 2 = 2⁻¹ - 2⁻¹ * I.cos (2 * a + y)) :
    AntiderivRecHolds I "x" rule41.conditions rule41.body rule41.result
      rule41.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule41, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rule41, Defined, eval, Toolkit.integrationRec_toInt?_two, Toolkit.integrationRec_toInt?_neg_one] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [rule41, Defined, eval, Toolkit.integrationRec_toInt?_neg_one, h2]
  · simp only [rule41, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule41.integrals.map (·.1)) Φ "x" w)
        rule41.result) = fun w => 1 * 2⁻¹ * Φ "I1" w + -1 * 1 * 2⁻¹ * Φ "I2" w := by
      funext w
      simp [rule41, eval, recEnv, Toolkit.integrationRec_toInt?_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule41, eval, Toolkit.integrationRec_toInt?_two, Toolkit.integrationRec_toInt?_neg_one, hsq]
    ring

theorem rule41_real : rule41.Holds .real := by
  refine powSinSq_holds Interp.real two_ne_zero fun a y => ?_
  simp only [Interp.real]
  rw [Real.sin_sq, Real.cos_sq, show 2 * (a + y * 2⁻¹) = 2 * a + y by ring]
  ring

theorem rule41_complex : rule41.Holds .complex := by
  refine powSinSq_holds Interp.complex two_ne_zero fun a y => ?_
  simp only [Interp.complex]
  rw [Complex.sin_sq, Complex.cos_sq, show 2 * (a + y * 2⁻¹) = 2 * a + y by ring]
  ring

/-- The half-angle formula proves `rule42`. -/
theorem powCosSq_holds (I : Interp 𝕜) (h2 : (2 : 𝕜) ≠ 0)
    (hsq : ∀ a y : 𝕜, I.cos (a + y * 2⁻¹) ^ 2 = 2⁻¹ + 2⁻¹ * I.cos (2 * a + y)) :
    AntiderivRecHolds I "x" rule42.conditions rule42.body rule42.result
      rule42.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule42, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rule42, Defined, eval, Toolkit.integrationRec_toInt?_two, Toolkit.integrationRec_toInt?_neg_one] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [rule42, Defined, eval, Toolkit.integrationRec_toInt?_neg_one, h2]
  · simp only [rule42, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule42.integrals.map (·.1)) Φ "x" w)
        rule42.result) = fun w => 1 * 2⁻¹ * Φ "I1" w + 1 * 2⁻¹ * Φ "I2" w := by
      funext w
      simp [rule42, eval, recEnv, Toolkit.integrationRec_toInt?_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule42, eval, Toolkit.integrationRec_toInt?_two, Toolkit.integrationRec_toInt?_neg_one, hsq]
    ring

theorem rule42_real : rule42.Holds .real := by
  refine powCosSq_holds Interp.real two_ne_zero fun a y => ?_
  simp only [Interp.real]
  rw [Real.cos_sq, show 2 * (a + y * 2⁻¹) = 2 * a + y by ring]
  ring

theorem rule42_complex : rule42.Holds .complex := by
  refine powCosSq_holds Interp.complex two_ne_zero fun a y => ?_
  simp only [Interp.complex]
  rw [Complex.cos_sq, show 2 * (a + y * 2⁻¹) = 2 * a + y by ring]
  ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi_4_1_12_r45 with the non-degeneracy conditions of its result -/
def rule47_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r45_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.var "p") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))), ("I2", .app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.gt (.var "p") (.int 1), .int (.var "n"), .gt (.var "n") (.int 0), .int (.var "m"), .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9181
  description := "rubi_4_1_12_r45 with the non-degeneracy conditions of its result"
  provenance := Helpers.integrationRec100_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:45" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#45"

/-- rubi_4_1_12_r46 with the non-degeneracy conditions of its result -/
def rule48_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r46_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.var "p") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))), ("I2", .app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.gt (.var "p") (.int 1), .int (.var "n"), .gt (.var "n") (.int 0), .int (.var "m"), .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9182
  description := "rubi_4_1_12_r46 with the non-degeneracy conditions of its result"
  provenance := Helpers.integrationRec100_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:46" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#46"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi4112r45Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    AntiderivRecHolds I "x" rule47_nondegenerate.conditions rule47_nondegenerate.body rule47_nondegenerate.result rule47_nondegenerate.integrals := by
  intro env hc t hF
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)) (by simp [rule47_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec100_toInt?_two] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)) (by simp [rule47_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec100_toInt?_two] at hA1
  have hA2 := hc (.ne (.var "p") (.int 0)) (by simp [rule47_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec100_toInt?_two] at hA2
  have gp := hc (.gt (.var "p") (.int 1)) (by simp [rule47_nondegenerate])
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rule47_nondegenerate])
  have gm := hc (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule47_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule47_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule47_nondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rule47_nondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hqq : 1 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at gp
    rw [h_p] at gp
    exact ord _ _ (by simpa using gp)
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn
    rw [h_n] at gn
    exact ord _ _ (by simpa using gn)
  have hk : 2 * j - 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm
    rw [h_n, h_m] at gm
    have := ord (2 * j - 1) k (by push_cast; simpa [sub_eq_add_neg] using gm)
    exact this

  have hq0 : ¬ q < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hj0 : ¬ j < 0 := by omega
  have hkj : ¬ k - 2 * j < 0 := by omega
  have hkj1 : ¬ k - 2 * j + 1 < 0 := by omega
  have hkj2 : ¬ k - j + 1 < 0 := by omega
  have ea : I.toInt? (env "m" + -1 * 2 * env "n" + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ea' : I.toInt? (env "m" + -(2 * env "n") + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have eb : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have eb' : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ec : I.toInt? (env "m" + -1 * 2 * env "n") = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ec' : I.toInt? (env "m" + -(2 * env "n")) = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : I.toInt? (env "p" + -1 * 2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2' : I.toInt? (env "p" + -2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq2 : I.toInt? (env "p" + 2) = some (q + 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule47_nondegenerate.body → (q < 0 → I.sin (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [rule47_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, hk0, hj0] at h
    first | exact h | exact fun h' => h h' | tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule47_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hM := hBody w hw
      simp [Defined, eval, hk_m, hk_n, hk_p, ea, ea', eb, eb', ec, ec', ep1, ep1', ep2, ep2', eq1, eq2, hk0, hj0, hkj, hkj1, hkj2, hq0, hq1, hq2]
      first | done | exact hM hq0 | exact fun h => hM (by omega) | exact ⟨hM hq0, hM hq0⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hM := hBody w hw
    simp [rule47_nondegenerate, Defined, eval, recEnv, hk_m, hk_n, hk_p, ea, ea', eb, eb', ec, ec', ep1, ep1', ep2, ep2', eq1, eq2, hk0, hj0, hkj, hkj1, hkj2, hq0, hq1, hq2, Toolkit.integrationRec100_toInt?_neg_one, Toolkit.integrationRec100_toInt?_two, hA0, hA1, hA2]
    first | done | exact hM hq0 | exact ⟨hM hq0, hM hq0⟩ | exact fun h => hM (by omega) | exact ⟨fun h => hM (by omega), fun h => hM (by omega)⟩ | (trace_state; sorry)
  · simp only [rule47_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hM0' := hBody t hF.self_of_nhds

    have hΦ1' : HasDerivAt (Φ "I1") (t ^ k * I.sin (env "a" + env "b" * t ^ j) ^ (q - 2)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, ep2, ep2', eq2, ec, ec']
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ (k - 2 * j) * I.sin (env "a" + env "b" * t ^ j) ^ q) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, ep2, ep2', eq2, ec, ec']
    have hEF : eval I (Function.update env "x" t) rule47_nondegenerate.body = t ^ k * I.sin (env "a" + env "b" * t ^ j) ^ q := by
      simp [rule47_nondegenerate, eval, hk_m, hk_n, hk_p]
    set W2 := (env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2)⁻¹ with hW2_def
    set W1 := (env "b" * env "n" * env "p")⁻¹ with hW1_def
    set Pv := (env "p")⁻¹ with hPv_def
    have hU2 : (env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2) * W2 = 1 := by rw [hW2_def]; exact mul_inv_cancel₀ (by simp_all)
    have hW1e : W1 = env "b" * env "n" * env "p" * W2 := by
      rw [hW1_def, hW2_def]
      simp only [h_n, h_p] at hA0 hA1 hA2 ⊢
      casesm* _ ∧ _
      first | (field_simp; done) | (field_simp; ring)
    have hPve : Pv = env "b" ^ 2 * env "n" ^ 2 * env "p" * W2 := by
      rw [hPv_def, hW2_def]
      simp only [h_n, h_p] at hA0 hA1 hA2 ⊢
      casesm* _ ∧ _
      first | (field_simp; done) | (field_simp; ring)
    have hfun : (fun w => eval I (recEnv env (rule47_nondegenerate.integrals.map (·.1)) Φ "x" w) rule47_nondegenerate.result) =
        fun w => (env "m" + -1 * env "n" + 1) * w ^ (k - 2 * j + 1) * I.sin (env "a" + env "b" * w ^ j) ^ q * W2 + -1 * w ^ (k - j + 1) * I.cos (env "a" + env "b" * w ^ j) * I.sin (env "a" + env "b" * w ^ j) ^ (q - 1) * W1 + (env "p" + -1) * Pv * Φ "I1" w + -1 * (env "m" + -1 * env "n" + 1) * (env "m" + -1 * 2 * env "n" + 1) * W2 * Φ "I2" w := by
      funext w
      simp [rule47_nondegenerate, eval, recEnv, hk_m, hk_n, hk_p, ea, ea', eb, eb', ep1, ep1', eq1, eq2, Toolkit.integrationRec100_toInt?_neg_one, Toolkit.integrationRec100_toInt?_two, hW2_def, hW1_def, hPv_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inr (by omega))).const_mul _).const_add _
    have hMd := HasDerivAt.comp t (hs _) hin
    have hNd := HasDerivAt.comp t (hcs _) hin
    have hX1 := hasDerivAt_zpow (k - 2 * j + 1) t (Or.inr (by omega))
    have hX2 := hasDerivAt_zpow (k - j + 1) t (Or.inr (by omega))
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine ((((((hX1.const_mul _).mul hMq).mul_const W2).add ((((hX2.const_mul (-1)).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [show q - 1 - 1 = q - 2 by ring]
    have rM0 : I.sin (env "a" + env "b" * t ^ j) ^ q = I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) * I.sin (env "a" + env "b" * t ^ j) * I.sin (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.integrationRec100_zpow_succ_of _ _ (Or.inr (by omega)), ← Toolkit.integrationRec100_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
    have rM1 : I.sin (env "a" + env "b" * t ^ j) ^ (q - 1) = I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) * I.sin (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.integrationRec100_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [rM0, rM1]
    generalize I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) = Rm
    have za : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → t ^ (a + b) = t ^ a * t ^ b := by
      intro a b ha hb
      lift a to ℕ using ha
      lift b to ℕ using hb
      rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
    have r1 : t ^ (k - 2 * j + 1) = t ^ (k - 2 * j) * t := Toolkit.integrationRec100_zpow_succ_of _ _ (Or.inr (by omega))
    have r2 : t ^ (k - j) = t ^ (k - 2 * j) * t ^ j := by
      rw [← za _ _ (by omega) (by omega)]; congr 1; ring
    have r3 : t ^ (k - j + 1) = t ^ (k - 2 * j) * t ^ j * t := by
      rw [Toolkit.integrationRec100_zpow_succ_of _ _ (Or.inr (by omega)), r2]
    have r4 : t ^ k = t ^ (k - 2 * j) * t ^ j * t ^ j := by
      rw [← za _ _ (by omega) (by omega), ← za _ _ (by omega) (by omega)]; congr 1; ring
    have k1 : t ^ (j - 1) * t = t ^ j := by
      rw [← Toolkit.integrationRec100_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [r4, r3, r1, r2]
    have hpt := hp (env "a" + env "b" * t ^ j)
    generalize I.sin (env "a" + env "b" * t ^ j) = S at hpt ⊢
    generalize I.cos (env "a" + env "b" * t ^ j) = C at hpt ⊢
    generalize t ^ (k - 2 * j) = P0
    generalize t ^ (j - 1) = N1 at k1 ⊢
    generalize t ^ j = Xn at k1 ⊢
    rw [hW1e, hPve]
    clear_value W2 W1 Pv
    simp only [h_m, h_n, h_p] at hU2 ⊢
    push_cast
    linear_combination (-C^2*N1*P0*Rm*Xn*t + P0*Rm*Xn^2) * hU2 + (N1*P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜)*t - N1*P0*Rm*Xn*t) * hpt + (C*P0*Rm*S*W2*env "b"*(k : 𝕜)*(j : 𝕜)*(q : 𝕜) - C*P0*Rm*S*W2*env "b"*(j : 𝕜)^2*(q : 𝕜) + C*P0*Rm*S*W2*env "b"*(j : 𝕜)*(q : 𝕜) + P0*Rm*S^2*Xn + P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜) - P0*Rm*Xn) * k1

theorem rubi4112r46Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    AntiderivRecHolds I "x" rule48_nondegenerate.conditions rule48_nondegenerate.body rule48_nondegenerate.result rule48_nondegenerate.integrals := by
  intro env hc t hF
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)) (by simp [rule48_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec100_toInt?_two] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)) (by simp [rule48_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec100_toInt?_two] at hA1
  have hA2 := hc (.ne (.var "p") (.int 0)) (by simp [rule48_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec100_toInt?_two] at hA2
  have gp := hc (.gt (.var "p") (.int 1)) (by simp [rule48_nondegenerate])
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rule48_nondegenerate])
  have gm := hc (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule48_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule48_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule48_nondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rule48_nondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hqq : 1 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at gp
    rw [h_p] at gp
    exact ord _ _ (by simpa using gp)
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn
    rw [h_n] at gn
    exact ord _ _ (by simpa using gn)
  have hk : 2 * j - 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm
    rw [h_n, h_m] at gm
    have := ord (2 * j - 1) k (by push_cast; simpa [sub_eq_add_neg] using gm)
    exact this

  have hq0 : ¬ q < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hj0 : ¬ j < 0 := by omega
  have hkj : ¬ k - 2 * j < 0 := by omega
  have hkj1 : ¬ k - 2 * j + 1 < 0 := by omega
  have hkj2 : ¬ k - j + 1 < 0 := by omega
  have ea : I.toInt? (env "m" + -1 * 2 * env "n" + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ea' : I.toInt? (env "m" + -(2 * env "n") + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have eb : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have eb' : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ec : I.toInt? (env "m" + -1 * 2 * env "n") = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ec' : I.toInt? (env "m" + -(2 * env "n")) = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : I.toInt? (env "p" + -1 * 2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2' : I.toInt? (env "p" + -2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq2 : I.toInt? (env "p" + 2) = some (q + 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule48_nondegenerate.body → (q < 0 → I.cos (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [rule48_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, hk0, hj0] at h
    first | exact h | exact fun h' => h h' | tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule48_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hM := hBody w hw
      simp [Defined, eval, hk_m, hk_n, hk_p, ea, ea', eb, eb', ec, ec', ep1, ep1', ep2, ep2', eq1, eq2, hk0, hj0, hkj, hkj1, hkj2, hq0, hq1, hq2]
      first | done | exact hM hq0 | exact fun h => hM (by omega) | exact ⟨hM hq0, hM hq0⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hM := hBody w hw
    simp [rule48_nondegenerate, Defined, eval, recEnv, hk_m, hk_n, hk_p, ea, ea', eb, eb', ec, ec', ep1, ep1', ep2, ep2', eq1, eq2, hk0, hj0, hkj, hkj1, hkj2, hq0, hq1, hq2, Toolkit.integrationRec100_toInt?_neg_one, Toolkit.integrationRec100_toInt?_two, hA0, hA1, hA2]
    first | done | exact hM hq0 | exact ⟨hM hq0, hM hq0⟩ | exact fun h => hM (by omega) | exact ⟨fun h => hM (by omega), fun h => hM (by omega)⟩ | (trace_state; sorry)
  · simp only [rule48_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hM0' := hBody t hF.self_of_nhds

    have hΦ1' : HasDerivAt (Φ "I1") (t ^ k * I.cos (env "a" + env "b" * t ^ j) ^ (q - 2)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, ep2, ep2', eq2, ec, ec']
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ (k - 2 * j) * I.cos (env "a" + env "b" * t ^ j) ^ q) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, ep2, ep2', eq2, ec, ec']
    have hEF : eval I (Function.update env "x" t) rule48_nondegenerate.body = t ^ k * I.cos (env "a" + env "b" * t ^ j) ^ q := by
      simp [rule48_nondegenerate, eval, hk_m, hk_n, hk_p]
    set W2 := (env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2)⁻¹ with hW2_def
    set W1 := (env "b" * env "n" * env "p")⁻¹ with hW1_def
    set Pv := (env "p")⁻¹ with hPv_def
    have hU2 : (env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2) * W2 = 1 := by rw [hW2_def]; exact mul_inv_cancel₀ (by simp_all)
    have hW1e : W1 = env "b" * env "n" * env "p" * W2 := by
      rw [hW1_def, hW2_def]
      simp only [h_n, h_p] at hA0 hA1 hA2 ⊢
      casesm* _ ∧ _
      first | (field_simp; done) | (field_simp; ring)
    have hPve : Pv = env "b" ^ 2 * env "n" ^ 2 * env "p" * W2 := by
      rw [hPv_def, hW2_def]
      simp only [h_n, h_p] at hA0 hA1 hA2 ⊢
      casesm* _ ∧ _
      first | (field_simp; done) | (field_simp; ring)
    have hfun : (fun w => eval I (recEnv env (rule48_nondegenerate.integrals.map (·.1)) Φ "x" w) rule48_nondegenerate.result) =
        fun w => (env "m" + -1 * env "n" + 1) * w ^ (k - 2 * j + 1) * I.cos (env "a" + env "b" * w ^ j) ^ q * W2 + 1 * w ^ (k - j + 1) * I.sin (env "a" + env "b" * w ^ j) * I.cos (env "a" + env "b" * w ^ j) ^ (q - 1) * W1 + (env "p" + -1) * Pv * Φ "I1" w + -1 * (env "m" + -1 * env "n" + 1) * (env "m" + -1 * 2 * env "n" + 1) * W2 * Φ "I2" w := by
      funext w
      simp [rule48_nondegenerate, eval, recEnv, hk_m, hk_n, hk_p, ea, ea', eb, eb', ep1, ep1', eq1, eq2, Toolkit.integrationRec100_toInt?_neg_one, Toolkit.integrationRec100_toInt?_two, hW2_def, hW1_def, hPv_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inr (by omega))).const_mul _).const_add _
    have hMd := HasDerivAt.comp t (hcs _) hin
    have hNd := HasDerivAt.comp t (hs _) hin
    have hX1 := hasDerivAt_zpow (k - 2 * j + 1) t (Or.inr (by omega))
    have hX2 := hasDerivAt_zpow (k - j + 1) t (Or.inr (by omega))
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine ((((((hX1.const_mul _).mul hMq).mul_const W2).add ((((hX2.const_mul (1)).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [show q - 1 - 1 = q - 2 by ring]
    have rM0 : I.cos (env "a" + env "b" * t ^ j) ^ q = I.cos (env "a" + env "b" * t ^ j) ^ (q - 2) * I.cos (env "a" + env "b" * t ^ j) * I.cos (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.integrationRec100_zpow_succ_of _ _ (Or.inr (by omega)), ← Toolkit.integrationRec100_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
    have rM1 : I.cos (env "a" + env "b" * t ^ j) ^ (q - 1) = I.cos (env "a" + env "b" * t ^ j) ^ (q - 2) * I.cos (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.integrationRec100_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [rM0, rM1]
    generalize I.cos (env "a" + env "b" * t ^ j) ^ (q - 2) = Rm
    have za : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → t ^ (a + b) = t ^ a * t ^ b := by
      intro a b ha hb
      lift a to ℕ using ha
      lift b to ℕ using hb
      rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
    have r1 : t ^ (k - 2 * j + 1) = t ^ (k - 2 * j) * t := Toolkit.integrationRec100_zpow_succ_of _ _ (Or.inr (by omega))
    have r2 : t ^ (k - j) = t ^ (k - 2 * j) * t ^ j := by
      rw [← za _ _ (by omega) (by omega)]; congr 1; ring
    have r3 : t ^ (k - j + 1) = t ^ (k - 2 * j) * t ^ j * t := by
      rw [Toolkit.integrationRec100_zpow_succ_of _ _ (Or.inr (by omega)), r2]
    have r4 : t ^ k = t ^ (k - 2 * j) * t ^ j * t ^ j := by
      rw [← za _ _ (by omega) (by omega), ← za _ _ (by omega) (by omega)]; congr 1; ring
    have k1 : t ^ (j - 1) * t = t ^ j := by
      rw [← Toolkit.integrationRec100_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [r4, r3, r1, r2]
    have hpt := hp (env "a" + env "b" * t ^ j)
    generalize I.sin (env "a" + env "b" * t ^ j) = S at hpt ⊢
    generalize I.cos (env "a" + env "b" * t ^ j) = C at hpt ⊢
    generalize t ^ (k - 2 * j) = P0
    generalize t ^ (j - 1) = N1 at k1 ⊢
    generalize t ^ j = Xn at k1 ⊢
    rw [hW1e, hPve]
    clear_value W2 W1 Pv
    simp only [h_m, h_n, h_p] at hU2 ⊢
    push_cast
    linear_combination (-N1*P0*Rm*S^2*Xn*t + P0*Rm*Xn^2) * hU2 + (N1*P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜)*t - P0*Rm*Xn^2) * hpt + (-C*P0*Rm*S*W2*env "b"*(k : 𝕜)*(j : 𝕜)*(q : 𝕜) + C*P0*Rm*S*W2*env "b"*(j : 𝕜)^2*(q : 𝕜) - C*P0*Rm*S*W2*env "b"*(j : 𝕜)*(q : 𝕜) - P0*Rm*S^2*Xn + P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜)) * k1

theorem rule47_nondegenerate_real : rule47_nondegenerate.Holds .real :=
  rubi4112r45Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq

theorem rule47_nondegenerate_complex : rule47_nondegenerate.Holds .complex :=
  rubi4112r45Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

theorem rule48_nondegenerate_real : rule48_nondegenerate.Holds .real :=
  rubi4112r46Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq

theorem rule48_nondegenerate_complex : rule48_nondegenerate.Holds .complex :=
  rubi4112r46Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at m = 1, n = 1, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r43_counterexample_real and rubi4112r43_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule45_counterexample_real : ¬ rule45.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule45.conditions rule45.body rule45.result rule45.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "m" ∨ s = "n" then 1 else if s = "p" then 2 else 0) (1 : ℝ) (by simp [rule45, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (Eventually.of_forall fun w => by simp [rule45, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (fun h w => w * (((rule45.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" ∨ s = "n" then 1 else if s = "p" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule45, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule45, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at m = 1, n = 1, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r43_counterexample_real and rubi4112r43_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule45_counterexample_complex : ¬ rule45.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule45.conditions rule45.body rule45.result rule45.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "m" ∨ s = "n" then 1 else if s = "p" then 2 else 0) (1 : ℂ) (by simp [rule45, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (Eventually.of_forall fun w => by simp [rule45, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (fun h w => w * (((rule45.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "m" ∨ s = "n" then 1 else if s = "p" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule45, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule45, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at m = 1, n = 1, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r44_counterexample_real and rubi4112r44_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule46_counterexample_real : ¬ rule46.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule46.conditions rule46.body rule46.result rule46.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "m" ∨ s = "n" then 1 else if s = "p" then 2 else 0) (1 : ℝ) (by simp [rule46, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (Eventually.of_forall fun w => by simp [rule46, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (fun h w => w * (((rule46.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" ∨ s = "n" then 1 else if s = "p" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule46, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule46, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at m = 1, n = 1, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r44_counterexample_real and rubi4112r44_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule46_counterexample_complex : ¬ rule46.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule46.conditions rule46.body rule46.result rule46.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "m" ∨ s = "n" then 1 else if s = "p" then 2 else 0) (1 : ℂ) (by simp [rule46, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (Eventually.of_forall fun w => by simp [rule46, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (fun h w => w * (((rule46.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "m" ∨ s = "n" then 1 else if s = "p" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule46, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule46, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule43_real : rule43.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule43.conditions rule43.body rule43.result rule43.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule43, Defined, eval, Interp.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule43, Defined, eval, Interp.real, hk_m, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule43, Defined, eval, Interp.real, hk_m, hk_n, hk_p] at h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hk_m
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq _ _).2 (by rw [hkm]; push_cast; ring)
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p1' : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 1 < kp := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rule43])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkp] at h; simp [Interp.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hmn : km + kn = 0 := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rule43])
    simp [Cond.Holds, Defined, eval, hkm, hkn] at h
    exact_mod_cast (show ((km + kn : ℤ) : ℝ) = 0 by push_cast; linear_combination h)
  have hn1 : kn ≠ 1 := by
    have h := hc (.ne (.var "n") (.int 1)) (by simp [rule43])
    simp [Cond.Holds, Defined, eval, hkn] at h
    intro h1; apply h; simp [h1]
  have hm1 : (km : ℝ) + 1 ≠ 0 := by norm_cast; omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule43, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule43, Defined, eval, Interp.real, hk_m, hk_n, hk_p, p1, p1'] at hw ⊢
    have : ¬ kp - 1 < 0 := by omega
    have : ¬ kp < 1 := by omega
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule43, Defined, eval, recEnv, Interp.real, hk_m, hk_n, hk_p, m1, im1] at hw ⊢
    have : ¬ km + 1 < 0 → True := fun _ => trivial
    have hm' : ¬ env "m" + 1 = 0 := by rw [hkm]; exact hm1
    exact ⟨⟨fun h => hw.1 (by omega), hw.2⟩, hm'⟩
  · simp only [rule43, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule43, Defined, eval, Interp.real, hk_m, hk_n, hk_p] at ht
    simp [rule43, eval, Interp.real, hk_m, hk_n, hk_p, p1, p1'] at hΦ
    have hor : t ≠ 0 ∨ kn = 0 := by
      rcases eq_or_ne t 0 with h | h
      · right; by_contra hk
        rcases lt_or_gt_of_ne hk with hk | hk
        · exact (ht.2.1 hk) h
        · exact (ht.1 (by omega)) h
      · exact Or.inl h
    have hkey : (kn : ℝ) * (t ^ (km + 1) * t ^ (kn - 1)) = kn := by
      rcases hor with h | h
      · rw [← zpow_add₀ h, show km + 1 + (kn - 1) = 0 by omega, zpow_zero, mul_one]
      · subst h; simp
    have hX := hasDerivAt_zpow (km + 1) t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hu := ((hasDerivAt_zpow kn t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))).const_mul (env "b")).const_add (env "a")
    have hSp := (hasDerivAt_zpow kp _ (Or.inr (by omega))).comp t ((Real.hasDerivAt_sin _).comp t hu)
    have hF0 := ((hX.mul hSp).mul_const (env "m" + 1)⁻¹).add
      (hΦ.const_mul (-(env "b" * env "n" * env "p") * (env "m" + 1)⁻¹))
    convert hF0 using 1
    · funext v; simp [rule43, eval, recEnv, Interp.real, hk_m, hk_n, hk_p, m1, p1, p1', im1, Function.comp_def]; try ring
    · simp [rule43, eval, Interp.real, hk_m, hk_n, hk_p, Function.comp_def]
      rw [hkm, hkn, hkp]
      generalize Real.sin (env "a" + env "b" * t ^ kn) ^ (kp - 1) = Q
      generalize Real.sin (env "a" + env "b" * t ^ kn) ^ kp = P
      generalize Real.cos (env "a" + env "b" * t ^ kn) = C
      generalize Real.sin (env "a" + env "b" * t ^ kn) = S
      field_simp
      linear_combination (-((kp : _) * Q * C * env "b")) * hkey

theorem rule43_complex : rule43.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule43.conditions rule43.body rule43.result rule43.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule43, Defined, eval, Interp.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule43, Defined, eval, Interp.complex, hk_m, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule43, Defined, eval, Interp.complex, hk_m, hk_n, hk_p] at h
  have hkm : env "m" = (km : ℂ) := (intValue?_eq _ _).1 hk_m
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq _ _).1 hk_p
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq _ _).2 (by rw [hkm]; push_cast; ring)
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p1' : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 1 < kp := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rule43])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkp] at h; simp [Interp.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hmn : km + kn = 0 := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rule43])
    simp [Cond.Holds, Defined, eval, hkm, hkn] at h
    exact_mod_cast (show ((km + kn : ℤ) : ℂ) = 0 by push_cast; linear_combination h)
  have hn1 : kn ≠ 1 := by
    have h := hc (.ne (.var "n") (.int 1)) (by simp [rule43])
    simp [Cond.Holds, Defined, eval, hkn] at h
    intro h1; apply h; simp [h1]
  have hm1 : (km : ℂ) + 1 ≠ 0 := by norm_cast; omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule43, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule43, Defined, eval, Interp.complex, hk_m, hk_n, hk_p, p1, p1'] at hw ⊢
    have : ¬ kp - 1 < 0 := by omega
    have : ¬ kp < 1 := by omega
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule43, Defined, eval, recEnv, Interp.complex, hk_m, hk_n, hk_p, m1, im1] at hw ⊢
    have : ¬ km + 1 < 0 → True := fun _ => trivial
    have hm' : ¬ env "m" + 1 = 0 := by rw [hkm]; exact hm1
    exact ⟨⟨fun h => hw.1 (by omega), hw.2⟩, hm'⟩
  · simp only [rule43, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule43, Defined, eval, Interp.complex, hk_m, hk_n, hk_p] at ht
    simp [rule43, eval, Interp.complex, hk_m, hk_n, hk_p, p1, p1'] at hΦ
    have hor : t ≠ 0 ∨ kn = 0 := by
      rcases eq_or_ne t 0 with h | h
      · right; by_contra hk
        rcases lt_or_gt_of_ne hk with hk | hk
        · exact (ht.2.1 hk) h
        · exact (ht.1 (by omega)) h
      · exact Or.inl h
    have hkey : (kn : ℂ) * (t ^ (km + 1) * t ^ (kn - 1)) = kn := by
      rcases hor with h | h
      · rw [← zpow_add₀ h, show km + 1 + (kn - 1) = 0 by omega, zpow_zero, mul_one]
      · subst h; simp
    have hX := hasDerivAt_zpow (km + 1) t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hu := ((hasDerivAt_zpow kn t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))).const_mul (env "b")).const_add (env "a")
    have hSp := (hasDerivAt_zpow kp _ (Or.inr (by omega))).comp t ((Complex.hasDerivAt_sin _).comp t hu)
    have hF0 := ((hX.mul hSp).mul_const (env "m" + 1)⁻¹).add
      (hΦ.const_mul (-(env "b" * env "n" * env "p") * (env "m" + 1)⁻¹))
    convert hF0 using 1
    · funext v; simp [rule43, eval, recEnv, Interp.complex, hk_m, hk_n, hk_p, m1, p1, p1', im1, Function.comp_def]; try ring
    · simp [rule43, eval, Interp.complex, hk_m, hk_n, hk_p, Function.comp_def]
      rw [hkm, hkn, hkp]
      generalize Complex.sin (env "a" + env "b" * t ^ kn) ^ (kp - 1) = Q
      generalize Complex.sin (env "a" + env "b" * t ^ kn) ^ kp = P
      generalize Complex.cos (env "a" + env "b" * t ^ kn) = C
      generalize Complex.sin (env "a" + env "b" * t ^ kn) = S
      field_simp
      linear_combination (-((kp : _) * Q * C * env "b")) * hkey

theorem rule44_real : rule44.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule44.conditions rule44.body rule44.result rule44.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule44, Defined, eval, Interp.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule44, Defined, eval, Interp.real, hk_m, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule44, Defined, eval, Interp.real, hk_m, hk_n, hk_p] at h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hk_m
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq _ _).2 (by rw [hkm]; push_cast; ring)
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p1' : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 1 < kp := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rule44])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkp] at h; simp [Interp.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hmn : km + kn = 0 := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rule44])
    simp [Cond.Holds, Defined, eval, hkm, hkn] at h
    exact_mod_cast (show ((km + kn : ℤ) : ℝ) = 0 by push_cast; linear_combination h)
  have hn1 : kn ≠ 1 := by
    have h := hc (.ne (.var "n") (.int 1)) (by simp [rule44])
    simp [Cond.Holds, Defined, eval, hkn] at h
    intro h1; apply h; simp [h1]
  have hm1 : (km : ℝ) + 1 ≠ 0 := by norm_cast; omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule44, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule44, Defined, eval, Interp.real, hk_m, hk_n, hk_p, p1, p1'] at hw ⊢
    have : ¬ kp - 1 < 0 := by omega
    have : ¬ kp < 1 := by omega
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule44, Defined, eval, recEnv, Interp.real, hk_m, hk_n, hk_p, m1, im1] at hw ⊢
    have : ¬ km + 1 < 0 → True := fun _ => trivial
    have hm' : ¬ env "m" + 1 = 0 := by rw [hkm]; exact hm1
    exact ⟨⟨fun h => hw.1 (by omega), hw.2⟩, hm'⟩
  · simp only [rule44, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule44, Defined, eval, Interp.real, hk_m, hk_n, hk_p] at ht
    simp [rule44, eval, Interp.real, hk_m, hk_n, hk_p, p1, p1'] at hΦ
    have hor : t ≠ 0 ∨ kn = 0 := by
      rcases eq_or_ne t 0 with h | h
      · right; by_contra hk
        rcases lt_or_gt_of_ne hk with hk | hk
        · exact (ht.2.1 hk) h
        · exact (ht.1 (by omega)) h
      · exact Or.inl h
    have hkey : (kn : ℝ) * (t ^ (km + 1) * t ^ (kn - 1)) = kn := by
      rcases hor with h | h
      · rw [← zpow_add₀ h, show km + 1 + (kn - 1) = 0 by omega, zpow_zero, mul_one]
      · subst h; simp
    have hX := hasDerivAt_zpow (km + 1) t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hu := ((hasDerivAt_zpow kn t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))).const_mul (env "b")).const_add (env "a")
    have hSp := (hasDerivAt_zpow kp _ (Or.inr (by omega))).comp t ((Real.hasDerivAt_cos _).comp t hu)
    have hF0 := ((hX.mul hSp).mul_const (env "m" + 1)⁻¹).add
      (hΦ.const_mul ((env "b" * env "n" * env "p") * (env "m" + 1)⁻¹))
    convert hF0 using 1
    · funext v; simp [rule44, eval, recEnv, Interp.real, hk_m, hk_n, hk_p, m1, p1, p1', im1, Function.comp_def]; try ring
    · simp [rule44, eval, Interp.real, hk_m, hk_n, hk_p, Function.comp_def]
      rw [hkm, hkn, hkp]
      generalize Real.cos (env "a" + env "b" * t ^ kn) ^ (kp - 1) = Q
      generalize Real.cos (env "a" + env "b" * t ^ kn) ^ kp = P
      generalize Real.sin (env "a" + env "b" * t ^ kn) = C
      generalize Real.sin (env "a" + env "b" * t ^ kn) = S
      field_simp
      linear_combination (((kp : _) * Q * C * env "b")) * hkey

theorem rule44_complex : rule44.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule44.conditions rule44.body rule44.result rule44.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule44, Defined, eval, Interp.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule44, Defined, eval, Interp.complex, hk_m, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule44, Defined, eval, Interp.complex, hk_m, hk_n, hk_p] at h
  have hkm : env "m" = (km : ℂ) := (intValue?_eq _ _).1 hk_m
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq _ _).1 hk_p
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq _ _).2 (by rw [hkm]; push_cast; ring)
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have p1' : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 1 < kp := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rule44])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkp] at h; simp [Interp.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hmn : km + kn = 0 := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rule44])
    simp [Cond.Holds, Defined, eval, hkm, hkn] at h
    exact_mod_cast (show ((km + kn : ℤ) : ℂ) = 0 by push_cast; linear_combination h)
  have hn1 : kn ≠ 1 := by
    have h := hc (.ne (.var "n") (.int 1)) (by simp [rule44])
    simp [Cond.Holds, Defined, eval, hkn] at h
    intro h1; apply h; simp [h1]
  have hm1 : (km : ℂ) + 1 ≠ 0 := by norm_cast; omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule44, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule44, Defined, eval, Interp.complex, hk_m, hk_n, hk_p, p1, p1'] at hw ⊢
    have : ¬ kp - 1 < 0 := by omega
    have : ¬ kp < 1 := by omega
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule44, Defined, eval, recEnv, Interp.complex, hk_m, hk_n, hk_p, m1, im1] at hw ⊢
    have : ¬ km + 1 < 0 → True := fun _ => trivial
    have hm' : ¬ env "m" + 1 = 0 := by rw [hkm]; exact hm1
    exact ⟨⟨fun h => hw.1 (by omega), hw.2⟩, hm'⟩
  · simp only [rule44, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule44, Defined, eval, Interp.complex, hk_m, hk_n, hk_p] at ht
    simp [rule44, eval, Interp.complex, hk_m, hk_n, hk_p, p1, p1'] at hΦ
    have hor : t ≠ 0 ∨ kn = 0 := by
      rcases eq_or_ne t 0 with h | h
      · right; by_contra hk
        rcases lt_or_gt_of_ne hk with hk | hk
        · exact (ht.2.1 hk) h
        · exact (ht.1 (by omega)) h
      · exact Or.inl h
    have hkey : (kn : ℂ) * (t ^ (km + 1) * t ^ (kn - 1)) = kn := by
      rcases hor with h | h
      · rw [← zpow_add₀ h, show km + 1 + (kn - 1) = 0 by omega, zpow_zero, mul_one]
      · subst h; simp
    have hX := hasDerivAt_zpow (km + 1) t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hu := ((hasDerivAt_zpow kn t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))).const_mul (env "b")).const_add (env "a")
    have hSp := (hasDerivAt_zpow kp _ (Or.inr (by omega))).comp t ((Complex.hasDerivAt_cos _).comp t hu)
    have hF0 := ((hX.mul hSp).mul_const (env "m" + 1)⁻¹).add
      (hΦ.const_mul ((env "b" * env "n" * env "p") * (env "m" + 1)⁻¹))
    convert hF0 using 1
    · funext v; simp [rule44, eval, recEnv, Interp.complex, hk_m, hk_n, hk_p, m1, p1, p1', im1, Function.comp_def]; try ring
    · simp [rule44, eval, Interp.complex, hk_m, hk_n, hk_p, Function.comp_def]
      rw [hkm, hkn, hkp]
      generalize Complex.cos (env "a" + env "b" * t ^ kn) ^ (kp - 1) = Q
      generalize Complex.cos (env "a" + env "b" * t ^ kn) ^ kp = P
      generalize Complex.sin (env "a" + env "b" * t ^ kn) = C
      generalize Complex.sin (env "a" + env "b" * t ^ kn) = S
      field_simp
      linear_combination (((kp : _) * Q * C * env "b")) * hkey

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at m = -1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi4112r32_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule34_counterexample_real : ¬ rule34.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule34.conditions rule34.body rule34.result rule34.integrals rule34.substs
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
  refine not_antiderivSubstHolds_result (fun s => if s = "m" then (-1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule34, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule34, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule34.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" then (-1 : ℝ) else 0) "x"
      (substAt Interp.real (fun s => if s = "m" then (-1 : ℝ) else 0) rule34.substs "x" h (1 : ℝ))))).getD 0)) ?_ ?_
  · simp [rule34, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule34, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule34, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, substEnv, substAt, List.lookup] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at m = -1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi4112r31y_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule33_b_counterexample_real : ¬ rule33_b.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule33_b.conditions rule33_b.body rule33_b.result rule33_b.integrals rule33_b.substs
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
  refine not_antiderivSubstHolds_result (fun s => if s = "m" then (-1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule33_b, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule33_b, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule33_b.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" then (-1 : ℝ) else 0) "x"
      (substAt Interp.real (fun s => if s = "m" then (-1 : ℝ) else 0) rule33_b.substs "x" h (1 : ℝ))))).getD 0)) ?_ ?_
  · simp [rule33_b, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule33_b, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule33_b, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, substEnv, substAt, List.lookup] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at m = 1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r33_counterexample_real and rubi4112r33_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule35_counterexample_real : ¬ rule35.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule35.conditions rule35.body rule35.result rule35.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "m" ∨ s = "n" then 1 else 0) (1 : ℝ) (by simp [rule35, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule35, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rule35.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule35, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule35, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at m = 1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r33_counterexample_real and rubi4112r33_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule35_counterexample_complex : ¬ rule35.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule35.conditions rule35.body rule35.result rule35.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "m" ∨ s = "n" then 1 else 0) (1 : ℂ) (by simp [rule35, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule35, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rule35.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule35, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule35, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at m = 1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r34_counterexample_real and rubi4112r34_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule36_listRule34_counterexample_real : ¬ rule36_listRule34.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule36_listRule34.conditions rule36_listRule34.body rule36_listRule34.result rule36_listRule34.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "m" ∨ s = "n" then 1 else 0) (1 : ℝ) (by simp [rule36_listRule34, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule36_listRule34, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rule36_listRule34.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule36_listRule34, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule36_listRule34, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at m = 1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r34_counterexample_real and rubi4112r34_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule36_listRule34_counterexample_complex : ¬ rule36_listRule34.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule36_listRule34.conditions rule36_listRule34.body rule36_listRule34.result rule36_listRule34.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "m" ∨ s = "n" then 1 else 0) (1 : ℂ) (by simp [rule36_listRule34, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule36_listRule34, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rule36_listRule34.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule36_listRule34, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule36_listRule34, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, m = 2, n = 1, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r45_counterexample_real and rubi4112r45_counterexample_complex). The isolated converted rule needs an additional condition that this migration does not add. -/
theorem rule47_listRule45_counterexample_real : ¬ rule47_listRule45.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule47_listRule45.conditions rule47_listRule45.body rule47_listRule45.result rule47_listRule45.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "n" then 1 else if s = "m" ∨ s = "p" then 2 else 0) (1 : ℝ) (by simp [rule47_listRule45, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule47_listRule45, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rule47_listRule45.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "n" then 1 else if s = "m" ∨ s = "p" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule47_listRule45, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule47_listRule45, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, m = 2, n = 1, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r45_counterexample_real and rubi4112r45_counterexample_complex). The isolated converted rule needs an additional condition that this migration does not add. -/
theorem rule47_listRule45_counterexample_complex : ¬ rule47_listRule45.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule47_listRule45.conditions rule47_listRule45.body rule47_listRule45.result rule47_listRule45.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "n" then 1 else if s = "m" ∨ s = "p" then 2 else 0) (1 : ℂ) (by simp [rule47_listRule45, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule47_listRule45, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rule47_listRule45.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "n" then 1 else if s = "m" ∨ s = "p" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule47_listRule45, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule47_listRule45, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, m = 2, n = 1, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r46_counterexample_real and rubi4112r46_counterexample_complex). The isolated converted rule needs an additional condition that this migration does not add. -/
theorem rule48_listRule46_counterexample_real : ¬ rule48_listRule46.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule48_listRule46.conditions rule48_listRule46.body rule48_listRule46.result rule48_listRule46.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "n" then 1 else if s = "m" ∨ s = "p" then 2 else 0) (1 : ℝ) (by simp [rule48_listRule46, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule48_listRule46, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rule48_listRule46.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "n" then 1 else if s = "m" ∨ s = "p" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule48_listRule46, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule48_listRule46, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, m = 2, n = 1, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r46_counterexample_real and rubi4112r46_counterexample_complex). The isolated converted rule needs an additional condition that this migration does not add. -/
theorem rule48_listRule46_counterexample_complex : ¬ rule48_listRule46.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule48_listRule46.conditions rule48_listRule46.body rule48_listRule46.result rule48_listRule46.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "n" then 1 else if s = "m" ∨ s = "p" then 2 else 0) (1 : ℂ) (by simp [rule48_listRule46, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule48_listRule46, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rule48_listRule46.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "n" then 1 else if s = "m" ∨ s = "p" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule48_listRule46, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule48_listRule46, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem toInt?_two (I : Interp 𝕜) : I.toInt? (2 : 𝕜) = some 2 :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec68_toInt?_four (I : Interp 𝕜) : I.toInt? (4 : 𝕜) = some 4 :=
  (I.toInt?_eq _ _).2 (by simp)

/-- **4.1.12 #33** with `d n ≠ 0`, `n > 0` and `m + 1 > n`: integration by parts, `e^(n-1) (e x)^(m-n+1) x^(n-1) = (e x)^m`. -/
theorem rubi4112r33Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule35_nondegenerate.conditions rule35_nondegenerate.body rule35_nondegenerate.result rule35_nondegenerate.integrals := by
  intro env hc t hF
  have hW : env "d" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.var "n")) (.int 0)) (by simp [rule35_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg1 := hc (.gt (.var "n") (.int 0)) (by simp [rule35_nondegenerate])
  have hg2 := hc (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rule35_nondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule35_nondegenerate, Defined, eval, hk_n] at h
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule35_nondegenerate, Defined, eval, hk_n, hk_m] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg1
    rw [h_n] at hg1
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg1
    exact_mod_cast (hlt _ _).1 h'
  have hjk : j < k + 1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg2
    rw [h_n, h_m] at hg2
    have h' : I.lt ((j : ℚ) : 𝕜) ((((k + 1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; push_cast; simpa using hg2
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1 * env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e3 : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2' : I.toInt? (env "m" + -env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e3' : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule35_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, hk_n, e2, e2']
      first | done | (refine ⟨?_, ?_⟩ <;> intro h <;> omega) | (intro h; omega) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule35_nondegenerate, Defined, eval, recEnv, hk_n, e1, e3, e1', e3', Toolkit.integrationRec68_toInt?_neg_one]
      exact ⟨⟨⟨⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩, fun h => absurd h (by omega)⟩, hW'⟩,
        fun h => absurd h (by omega), hW'⟩
  · simp only [rule35_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ (k - j) * I.cos (env "c" + env "d" * t ^ j)) t := by
      convert hΦ using 1
      simp [eval, hk_n, e2, e2']
    have hEF : eval I (Function.update env "x" t) rule35_nondegenerate.body = (env "e" * t) ^ k * I.sin (env "c" + env "d" * t ^ j) := by
      simp [rule35_nondegenerate, eval, hk_n, hk_m]
    set u := (env "d" * env "n")⁻¹ with hu_def
    have hU : env "d" * env "n" * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (rule35_nondegenerate.integrals.map (·.1)) Φ "x" w) rule35_nondegenerate.result) =
        fun w => -1 * env "e" ^ (j - 1) * (env "e" * w) ^ (k - j + 1) * I.cos (env "c" + env "d" * w ^ j) * u + env "e" ^ j * (env "m" + -1 * env "n" + 1) * u * Φ "I1" w := by
      funext w
      simp [rule35_nondegenerate, eval, recEnv, hk_n, e1, e3, e1', e3', Toolkit.integrationRec68_toInt?_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "c" + env "d" * w ^ j)) (env "d" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inr hj.le)).const_mul (env "d")).const_add (env "c")
    have hGd := HasDerivAt.comp t (hcs _) hin
    have hpow : HasDerivAt (fun w => (env "e" * w) ^ (k - j + 1)) (((k - j + 1 : ℤ) : 𝕜) * (env "e" * t) ^ (k - j + 1 - 1) * (env "e" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k - j + 1) _ (Or.inr (by omega))) ((hasDerivAt_id' t).const_mul (env "e"))
    refine ((((hpow.const_mul (-1 * env "e" ^ (j - 1))).mul hGd).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEk : (env "e" * t) ^ k = (env "e" * t) ^ (k - j) * (env "e" * t) * (env "e" ^ (j - 1) * t ^ (j - 1)) := by
      rw [← mul_zpow, ← Toolkit.integrationRec68_zpow_succ_of _ _ (Or.inr (by omega)), ← zpow_add' (Or.inr (Or.inl (by omega)))]
      congr 1; ring
    have hE1 : (env "e" * t) ^ (k - j + 1) = (env "e" * t) ^ (k - j) * (env "e" * t) := Toolkit.integrationRec68_zpow_succ_of _ _ (Or.inr (by omega))
    have hej : env "e" ^ j = env "e" ^ (j - 1) * env "e" := by
      rw [← Toolkit.integrationRec68_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hEk, hE1, hej]
    generalize (env "e" * t) ^ (k - j) = R
    generalize env "e" ^ (j - 1) = ej1
    generalize t ^ (j - 1) = tj1
    clear_value u
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (R * env "e" * t * ej1 * tj1 * I.sin (env "c" + env "d" * t ^ j)) * hU

theorem rule35_nondegenerate_real : rule35_nondegenerate.Holds .real :=
  rubi4112r33Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule35_nondegenerate_complex : rule35_nondegenerate.Holds .complex :=
  rubi4112r33Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.12 #34** with `d n ≠ 0`, `n > 0` and `m + 1 > n`: integration by parts, `e^(n-1) (e x)^(m-n+1) x^(n-1) = (e x)^m`. -/
theorem rubi4112r34Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule36_nondegenerate.conditions rule36_nondegenerate.body rule36_nondegenerate.result rule36_nondegenerate.integrals := by
  intro env hc t hF
  have hW : env "d" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.var "n")) (.int 0)) (by simp [rule36_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg1 := hc (.gt (.var "n") (.int 0)) (by simp [rule36_nondegenerate])
  have hg2 := hc (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rule36_nondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule36_nondegenerate, Defined, eval, hk_n] at h
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule36_nondegenerate, Defined, eval, hk_n, hk_m] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg1
    rw [h_n] at hg1
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg1
    exact_mod_cast (hlt _ _).1 h'
  have hjk : j < k + 1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg2
    rw [h_n, h_m] at hg2
    have h' : I.lt ((j : ℚ) : 𝕜) ((((k + 1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; push_cast; simpa using hg2
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1 * env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e3 : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2' : I.toInt? (env "m" + -env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e3' : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule36_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, hk_n, e2, e2']
      first | done | (refine ⟨?_, ?_⟩ <;> intro h <;> omega) | (intro h; omega) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule36_nondegenerate, Defined, eval, recEnv, hk_n, e1, e3, e1', e3', Toolkit.integrationRec68_toInt?_neg_one]
      exact ⟨⟨⟨⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩, fun h => absurd h (by omega)⟩, hW'⟩,
        fun h => absurd h (by omega), hW'⟩
  · simp only [rule36_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ (k - j) * I.sin (env "c" + env "d" * t ^ j)) t := by
      convert hΦ using 1
      simp [eval, hk_n, e2, e2']
    have hEF : eval I (Function.update env "x" t) rule36_nondegenerate.body = (env "e" * t) ^ k * I.cos (env "c" + env "d" * t ^ j) := by
      simp [rule36_nondegenerate, eval, hk_n, hk_m]
    set u := (env "d" * env "n")⁻¹ with hu_def
    have hU : env "d" * env "n" * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (rule36_nondegenerate.integrals.map (·.1)) Φ "x" w) rule36_nondegenerate.result) =
        fun w => env "e" ^ (j - 1) * (env "e" * w) ^ (k - j + 1) * I.sin (env "c" + env "d" * w ^ j) * u + -1 * env "e" ^ j * (env "m" + -1 * env "n" + 1) * u * Φ "I1" w := by
      funext w
      simp [rule36_nondegenerate, eval, recEnv, hk_n, e1, e3, e1', e3', Toolkit.integrationRec68_toInt?_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "c" + env "d" * w ^ j)) (env "d" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inr hj.le)).const_mul (env "d")).const_add (env "c")
    have hGd := HasDerivAt.comp t (hs _) hin
    have hpow : HasDerivAt (fun w => (env "e" * w) ^ (k - j + 1)) (((k - j + 1 : ℤ) : 𝕜) * (env "e" * t) ^ (k - j + 1 - 1) * (env "e" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k - j + 1) _ (Or.inr (by omega))) ((hasDerivAt_id' t).const_mul (env "e"))
    refine ((((hpow.const_mul (env "e" ^ (j - 1))).mul hGd).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEk : (env "e" * t) ^ k = (env "e" * t) ^ (k - j) * (env "e" * t) * (env "e" ^ (j - 1) * t ^ (j - 1)) := by
      rw [← mul_zpow, ← Toolkit.integrationRec68_zpow_succ_of _ _ (Or.inr (by omega)), ← zpow_add' (Or.inr (Or.inl (by omega)))]
      congr 1; ring
    have hE1 : (env "e" * t) ^ (k - j + 1) = (env "e" * t) ^ (k - j) * (env "e" * t) := Toolkit.integrationRec68_zpow_succ_of _ _ (Or.inr (by omega))
    have hej : env "e" ^ j = env "e" ^ (j - 1) * env "e" := by
      rw [← Toolkit.integrationRec68_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hEk, hE1, hej]
    generalize (env "e" * t) ^ (k - j) = R
    generalize env "e" ^ (j - 1) = ej1
    generalize t ^ (j - 1) = tj1
    clear_value u
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (R * env "e" * t * ej1 * tj1 * I.cos (env "c" + env "d" * t ^ j)) * hU

theorem rule36_nondegenerate_real : rule36_nondegenerate.Holds .real :=
  rubi4112r34Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule36_nondegenerate_complex : rule36_nondegenerate.Holds .complex :=
  rubi4112r34Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Integration by parts: `∫ (e x)^m sin(c + d xⁿ)`, for `m < -1` and `n > 0`. -/
theorem powSinPowBack_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) :
    AntiderivRecHolds I "x" rule37.conditions rule37.body rule37.result
      rule37.integrals := by
  intro env hc t hF
  have hgm := hc (.gt (.int (-1)) (.var "m")) (by simp [rule37])
  have hgn := hc (.gt (.var "n") (.int 0)) (by simp [rule37])
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule37, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule37, Defined, eval, hkn] at h
  have hm := Toolkit.integrationRec7_toInt?_val hkm
  have hn := Toolkit.integrationRec7_toInt?_val hkn
  have hmlt : m < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((m : ℚ) : 𝕜) ((-1 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast]; push_cast; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hnpos : 0 < n := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgn
    rw [hn] at hgn
    have h' : I.lt ((0 : ℚ) : 𝕜) ((n : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgn
    exact_mod_cast (hlt _ _).1 h'
  have hm1 : I.toInt? (env "m" + 1) = some (m + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hmn : I.toInt? (env "m" + env "n") = some (m + n) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hn]; push_cast; ring)
  have hm1c : I.toInt? ((m : 𝕜) + 1) = some (m + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hnc : I.toInt? (n : 𝕜) = some n := I.toInt?_cast n
  have hmc : I.toInt? (m : 𝕜) = some m := I.toInt?_cast m
  have hmnc : I.toInt? ((m : 𝕜) + (n : 𝕜)) = some (m + n) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule37.body →
      env "e" ≠ 0 ∧ w ≠ 0 := by
    intro w h
    simp [rule37, Defined, eval, hkm, hkn] at h
    exact h.1 (by omega)
  obtain ⟨he, ht0⟩ := hD t hF.self_of_nhds
  have hm1' : (m : 𝕜) + 1 ≠ 0 := by
    have : (m : 𝕜) + 1 = ((m + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show m + 1 ≠ 0 by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule37, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨he', hw0⟩ := hD w hw
    simp [Defined, eval, hm, hn, hmnc, hnc, he', hw0]
  · filter_upwards [hF] with w hw
    obtain ⟨he', hw0⟩ := hD w hw
    simp [rule37, Defined, eval, recEnv, Toolkit.integrationRec7_toInt?_m1 I, he', hw0, hm, hn, hm1c, hnc, hm1',
      zpow_ne_zero]
  · simp only [rule37, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule37.integrals.map (·.1)) Φ "x" w)
        rule37.result) = fun w =>
          (env "e" * w) ^ (m + 1) * I.sin (env "c" + env "d" * w ^ n) * (env "e" * ((m : 𝕜) + 1))⁻¹ +
          -1 * env "d" * (n : 𝕜) * (env "e" ^ n * ((m : 𝕜) + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule37, eval, recEnv, Toolkit.integrationRec7_toInt?_m1 I, hm, hn, hm1c, hnc]
    rw [hfun]
    have hew : env "e" * t ≠ 0 := mul_ne_zero he ht0
    have hA : HasDerivAt (fun w => (env "e" * w) ^ (m + 1))
        (((m : 𝕜) + 1) * (env "e" * t) ^ m * env "e") t := by
      have := (hasDerivAt_zpow (m + 1) (env "e" * t) (Or.inl hew)).comp t
        ((hasDerivAt_id t).const_mul (env "e"))
      simp only [mul_one, add_sub_cancel_right] at this
      convert this using 1 <;> first | rfl | (push_cast; ring)
    have hB : HasDerivAt (fun w => I.sin (env "c" + env "d" * w ^ n))
        (I.cos (env "c" + env "d" * t ^ n) * (env "d" * ((n : 𝕜) * t ^ (n - 1)))) t := by
      have := (hs (env "c" + env "d" * t ^ n)).comp t
        (((hasDerivAt_zpow n t (Or.inl ht0)).const_mul (env "d")).const_add (env "c"))
      convert this using 1 <;> first | rfl | (push_cast; ring)
    refine (((hA.mul hB).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rule37, eval, hm, hn, hmnc, hnc, hmc]
    simp only [zpow_add₀ hew, mul_zpow, zpow_sub_one₀ ht0, zpow_one]
    field_simp
    ring

theorem rule37_real : rule37.Holds .real :=
  powSinPowBack_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin

theorem rule37_complex : rule37.Holds .complex :=
  powSinPowBack_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin

/-- Integration by parts: `∫ (e x)^m cos(c + d xⁿ)`, for `m < -1` and `n > 0`. -/
theorem powCosPowBack_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule38.conditions rule38.body rule38.result
      rule38.integrals := by
  intro env hc t hF
  have hgm := hc (.gt (.int (-1)) (.var "m")) (by simp [rule38])
  have hgn := hc (.gt (.var "n") (.int 0)) (by simp [rule38])
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule38, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule38, Defined, eval, hkn] at h
  have hm := Toolkit.integrationRec7_toInt?_val hkm
  have hn := Toolkit.integrationRec7_toInt?_val hkn
  have hmlt : m < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((m : ℚ) : 𝕜) ((-1 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast]; push_cast; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hnpos : 0 < n := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgn
    rw [hn] at hgn
    have h' : I.lt ((0 : ℚ) : 𝕜) ((n : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgn
    exact_mod_cast (hlt _ _).1 h'
  have hm1 : I.toInt? (env "m" + 1) = some (m + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hmn : I.toInt? (env "m" + env "n") = some (m + n) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hn]; push_cast; ring)
  have hm1c : I.toInt? ((m : 𝕜) + 1) = some (m + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hnc : I.toInt? (n : 𝕜) = some n := I.toInt?_cast n
  have hmc : I.toInt? (m : 𝕜) = some m := I.toInt?_cast m
  have hmnc : I.toInt? ((m : 𝕜) + (n : 𝕜)) = some (m + n) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule38.body →
      env "e" ≠ 0 ∧ w ≠ 0 := by
    intro w h
    simp [rule38, Defined, eval, hkm, hkn] at h
    exact h.1 (by omega)
  obtain ⟨he, ht0⟩ := hD t hF.self_of_nhds
  have hm1' : (m : 𝕜) + 1 ≠ 0 := by
    have : (m : 𝕜) + 1 = ((m + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show m + 1 ≠ 0 by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule38, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨he', hw0⟩ := hD w hw
    simp [Defined, eval, hm, hn, hmnc, hnc, he', hw0]
  · filter_upwards [hF] with w hw
    obtain ⟨he', hw0⟩ := hD w hw
    simp [rule38, Defined, eval, recEnv, Toolkit.integrationRec7_toInt?_m1 I, he', hw0, hm, hn, hm1c, hnc, hm1',
      zpow_ne_zero]
  · simp only [rule38, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule38.integrals.map (·.1)) Φ "x" w)
        rule38.result) = fun w =>
          (env "e" * w) ^ (m + 1) * I.cos (env "c" + env "d" * w ^ n) * (env "e" * ((m : 𝕜) + 1))⁻¹ +
          env "d" * (n : 𝕜) * (env "e" ^ n * ((m : 𝕜) + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule38, eval, recEnv, Toolkit.integrationRec7_toInt?_m1 I, hm, hn, hm1c, hnc]
    rw [hfun]
    have hew : env "e" * t ≠ 0 := mul_ne_zero he ht0
    have hA : HasDerivAt (fun w => (env "e" * w) ^ (m + 1))
        (((m : 𝕜) + 1) * (env "e" * t) ^ m * env "e") t := by
      have := (hasDerivAt_zpow (m + 1) (env "e" * t) (Or.inl hew)).comp t
        ((hasDerivAt_id t).const_mul (env "e"))
      simp only [mul_one, add_sub_cancel_right] at this
      convert this using 1 <;> first | rfl | (push_cast; ring)
    have hB : HasDerivAt (fun w => I.cos (env "c" + env "d" * w ^ n))
        (-I.sin (env "c" + env "d" * t ^ n) * (env "d" * ((n : 𝕜) * t ^ (n - 1)))) t := by
      have := (hs (env "c" + env "d" * t ^ n)).comp t
        (((hasDerivAt_zpow n t (Or.inl ht0)).const_mul (env "d")).const_add (env "c"))
      convert this using 1 <;> first | rfl | (push_cast; ring)
    refine (((hA.mul hB).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rule38, eval, hm, hn, hmnc, hnc, hmc]
    simp only [zpow_add₀ hew, mul_zpow, zpow_sub_one₀ ht0, zpow_one]
    field_simp
    ring

theorem rule38_real : rule38.Holds .real :=
  powCosPowBack_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_cos

theorem rule38_complex : rule38.Holds .complex :=
  powCosPowBack_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_cos

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `∫ x^m sinᵖ(a + b xⁿ)` integrated by parts twice, for integers `p ≥ 2`,
`n > 0`, `m < -2n + 1` and `m + n + 1 ≠ 0`. -/
theorem powSinPowReduce_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u)
    (hc : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hsc : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    AntiderivRecHolds I "x" rule49.conditions rule49.body
      rule49.result rule49.integrals := by
  intro env hcond t hF
  have hgp := hcond (.gt (.var "p") (.int 1)) (by simp [rule49])
  have hgn := hcond (.gt (.var "n") (.int 0)) (by simp [rule49])
  have hgm := hcond (.gt (.app2 .add (.app2 .mul (.int (-2)) (.var "n")) (.int 1)) (.var "m"))
    (by simp [rule49])
  have hne := hcond (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0))
    (by simp [rule49])
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule49, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule49, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule49, Defined, eval, hkp] at h
  have hm := Toolkit.integrationRec8_toInt?_val hkm
  have hn := Toolkit.integrationRec8_toInt?_val hkn
  have hp := Toolkit.integrationRec8_toInt?_val hkp
  have hplt : 1 < p := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((1 : ℚ) : 𝕜) ((p : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_one]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hnpos : 0 < n := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgn
    rw [hn] at hgn
    have h' : I.lt ((0 : ℚ) : 𝕜) ((n : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgn
    exact_mod_cast (hlt _ _).1 h'
  have hmlt : m < -2 * n + 1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgm
    rw [hm, hn] at hgm
    have h' : I.lt ((m : ℚ) : 𝕜) (((-2 * n + 1 : ℤ) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; push_cast; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hmn1' : (m : 𝕜) + n + 1 ≠ 0 := by
    have := hne.2.2
    simpa [eval, hm, hn] using this
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 2 := ⟨(p - 2).toNat, by omega⟩
  have hm1' : (m : 𝕜) + 1 ≠ 0 := by
    have : (m : 𝕜) + 1 = ((m + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show m + 1 ≠ 0 by omega)
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have e1 : I.toInt? ((m : 𝕜) + 1) = some (m + 1) := T _ _ (by push_cast; ring)
  have e2 : I.toInt? ((m : 𝕜) + n + 1) = some (m + n + 1) := T _ _ (by push_cast; ring)
  have e3 : I.toInt? ((m : 𝕜) + 2 * n) = some (m + 2 * n) := T _ _ (by push_cast; ring)
  have e4 : I.toInt? ((k : 𝕜) + 2 + -1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e5 : I.toInt? ((k : 𝕜) + 2 - 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e6 : I.toInt? ((k : 𝕜) + 2 + -2) = some k := T _ _ (by push_cast; ring)
  have e7 : I.toInt? ((k : 𝕜) + 2 - 2) = some k := T _ _ (by push_cast; ring)
  have e8 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e9 : I.toInt? (k : 𝕜) = some k := T _ _ (by push_cast; ring)
  have e10 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := T _ _ (by push_cast; ring)
  have z2 : ∀ x : 𝕜, x ^ ((k : ℤ) + 2) = x ^ (k + 2) := fun x => by
    rw [show ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have z1 : ∀ x : 𝕜, x ^ ((k : ℤ) + 1) = x ^ (k + 1) := fun x => by
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hk2 : ¬ ((k : ℤ) + 2 < 0) := by omega
  have hk1 : ¬ ((k : ℤ) + 1 < 0) := by omega
  have hD : ∀ w, Defined I (Function.update env "x" w) rule49.body → w ≠ 0 := by
    intro w h
    simp [rule49, Defined, eval, hkm, hkn, hkp] at h
    exact h.1 (by omega)
  have ht0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule49, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have hw0 := hD w hw
      simp [Defined, eval, hm, hn, hp, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, Toolkit.integrationRec8_toInt?_2 I,
        Toolkit.integrationRec8_toInt?_m1 I, hw0]
  · filter_upwards [hF] with w hw
    have hw0 := hD w hw
    simp [rule49, Defined, eval, recEnv, Toolkit.integrationRec8_toInt?_m1 I, Toolkit.integrationRec8_toInt?_2 I, hw0, hm, hn, hp,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, hm1', hmn1', zpow_ne_zero]
  · simp only [rule49, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule49.integrals.map (·.1)) Φ "x" w)
        rule49.result) = fun w =>
          w ^ (m + 1) * I.sin (env "a" + env "b" * w ^ n) ^ (k + 2) * ((m : 𝕜) + 1)⁻¹ +
          -1 * env "b" * (n : 𝕜) * ((k : 𝕜) + 2) * w ^ (m + n + 1) *
            I.cos (env "a" + env "b" * w ^ n) * I.sin (env "a" + env "b" * w ^ n) ^ (k + 1) *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ +
          -1 * env "b" ^ 2 * (n : 𝕜) ^ 2 * ((k : 𝕜) + 2) ^ 2 *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ * Φ "I1" w +
          env "b" ^ 2 * (n : 𝕜) ^ 2 * ((k : 𝕜) + 2) * ((k : 𝕜) + 2 - 1) *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ * Φ "I2" w := by
      funext w
      simp [rule49, eval, recEnv, Toolkit.integrationRec8_toInt?_m1 I, Toolkit.integrationRec8_toInt?_2 I, hm, hn, hp, e1, e2, e3, e4,
        e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, z1, z2]
      try ring_nf
      try simp
    rw [hfun]
    set u : 𝕜 → 𝕜 := fun w => env "a" + env "b" * w ^ n with hu
    have hU : HasDerivAt u (env "b" * ((n : 𝕜) * t ^ (n - 1))) t := by
      have := ((hasDerivAt_zpow n t (Or.inl ht0)).const_mul (env "b")).const_add (env "a")
      convert this using 1
    have hA : HasDerivAt (fun w : 𝕜 => w ^ (m + 1)) (((m : 𝕜) + 1) * t ^ m) t := by
      have := hasDerivAt_zpow (m + 1) t (Or.inl ht0)
      convert this using 1; push_cast; simp
    have hB : HasDerivAt (fun w : 𝕜 => w ^ (m + n + 1)) (((m : 𝕜) + n + 1) * t ^ (m + n)) t := by
      have := hasDerivAt_zpow (m + n + 1) t (Or.inl ht0)
      convert this using 1; push_cast; simp
    have hS : HasDerivAt (fun w => I.sin (u w)) (I.cos (u t) * (env "b" * ((n : 𝕜) * t ^ (n - 1)))) t :=
      (hs (u t)).comp t hU
    have hC : HasDerivAt (fun w => I.cos (u w)) (-I.sin (u t) * (env "b" * ((n : 𝕜) * t ^ (n - 1)))) t :=
      (hc (u t)).comp t hU
    have hS2 := hS.pow (k + 2)
    have hS1 := hS.pow (k + 1)
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega] at hS2 hS1
    refine (((((hA.mul hS2).mul_const _).add
      ((((hB.const_mul (-1 * env "b" * (n : 𝕜) * ((k : 𝕜) + 2))).mul hC).mul hS1).mul_const _)).add
      (hΦ1.const_mul _)).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rule49, eval, hm, hn, hp, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, z1, z2,
      Toolkit.integrationRec8_toInt?_2 I, Toolkit.integrationRec8_toInt?_m1 I, u]
    have h2n : t ^ (2 * n) = t ^ n * t ^ n := by rw [two_mul, zpow_add₀ ht0]
    simp only [zpow_add₀ ht0, zpow_sub_one₀ ht0, zpow_one, h2n]
    have h1 := mul_inv_cancel₀ hm1'
    have h2 := mul_inv_cancel₀ hmn1'
    have h3 := mul_inv_cancel₀ ht0
    have hsc' := hsc (env "a" + env "b" * t ^ n)
    set s := I.sin (env "a" + env "b" * t ^ n)
    set c := I.cos (env "a" + env "b" * t ^ n)
    set X := t ^ m
    set Y := t ^ n
    set ti := t⁻¹
    set i1 := ((m : 𝕜) + 1)⁻¹
    set i2 := ((m : 𝕜) + n + 1)⁻¹
    set K := (k : 𝕜)
    set N := (n : 𝕜)
    set M := (m : 𝕜)
    set B := env "b"
    linear_combination (-X*s ^ k*(-K^2*N*Y^2*B^2*c^2*i2*t*ti - K^2*N*Y^2*B^2*i2*s^2 + K^2*N*Y^2*B^2*i2 - 3*K*N*Y^2*B^2*c^2*i2*t*ti + K*N*Y^2*B^2*i2*s^2*t*ti - 4*K*N*Y^2*B^2*i2*s^2 + 3*K*N*Y^2*B^2*i2 - 2*N*Y^2*B^2*c^2*i2*t*ti + 2*N*Y^2*B^2*i2*s^2*t*ti - 4*N*Y^2*B^2*i2*s^2 + 2*N*Y^2*B^2*i2 - s^2)) * h1 +
      (X*Y*B*s ^ k*(K + 2)*(-K*N*Y*B*c^2*i1*t*ti - K*N*Y*B*i1*s^2 + K*N*Y*B*i1 + K*Y*B*c^2*t*ti + K*Y*B*s^2 - K*Y*B - N*Y*B*c^2*i1*t*ti + N*Y*B*i1*s^2*t*ti - 2*N*Y*B*i1*s^2 + N*Y*B*i1 - N*c*i1*s + Y*B*c^2*t*ti - Y*B*s^2*t*ti + 2*Y*B*s^2 - Y*B)) * h2 +
      (X*Y*B*s ^ k*(K + 2)*(-K*M*Y*B*c^2*i2 - K*N*Y*B*c^2*i1 - K*Y*B*c^2*i2 + K*Y*B*c^2 - M*Y*B*c^2*i2 + M*Y*B*i2*s^2 - N*Y*B*c^2*i1 + N*Y*B*i1*s^2 + N*c*i1*s - Y*B*c^2*i2 + Y*B*c^2 + Y*B*i2*s^2 - Y*B*s^2)) * h3 +
      (-X*Y^2*B^2*s ^ k*(K + 1)*(K + 2)*(M*i2 + N*i1 + i2 - 1)) * hsc'

theorem rule49_real : rule49.Holds .real :=
  powSinPowReduce_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos
    Real.sin_sq_add_cos_sq

theorem rule49_complex : rule49.Holds .complex :=
  powSinPowReduce_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin
    Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

/-- `∫ x^m cosᵖ(a + b xⁿ)` integrated by parts twice, for integers `p ≥ 2`,
`n > 0`, `m < -2n + 1` and `m + n + 1 ≠ 0`. -/
theorem powCosPowReduce_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u)
    (hc : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hsc : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    AntiderivRecHolds I "x" rule50.conditions rule50.body
      rule50.result rule50.integrals := by
  intro env hcond t hF
  have hgp := hcond (.gt (.var "p") (.int 1)) (by simp [rule50])
  have hgn := hcond (.gt (.var "n") (.int 0)) (by simp [rule50])
  have hgm := hcond (.gt (.app2 .add (.app2 .mul (.int (-2)) (.var "n")) (.int 1)) (.var "m"))
    (by simp [rule50])
  have hne := hcond (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0))
    (by simp [rule50])
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule50, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule50, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule50, Defined, eval, hkp] at h
  have hm := Toolkit.integrationRec8_toInt?_val hkm
  have hn := Toolkit.integrationRec8_toInt?_val hkn
  have hp := Toolkit.integrationRec8_toInt?_val hkp
  have hplt : 1 < p := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((1 : ℚ) : 𝕜) ((p : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_one]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hnpos : 0 < n := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgn
    rw [hn] at hgn
    have h' : I.lt ((0 : ℚ) : 𝕜) ((n : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgn
    exact_mod_cast (hlt _ _).1 h'
  have hmlt : m < -2 * n + 1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgm
    rw [hm, hn] at hgm
    have h' : I.lt ((m : ℚ) : 𝕜) (((-2 * n + 1 : ℤ) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; push_cast; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hmn1' : (m : 𝕜) + n + 1 ≠ 0 := by
    have := hne.2.2
    simpa [eval, hm, hn] using this
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 2 := ⟨(p - 2).toNat, by omega⟩
  have hm1' : (m : 𝕜) + 1 ≠ 0 := by
    have : (m : 𝕜) + 1 = ((m + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show m + 1 ≠ 0 by omega)
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have e1 : I.toInt? ((m : 𝕜) + 1) = some (m + 1) := T _ _ (by push_cast; ring)
  have e2 : I.toInt? ((m : 𝕜) + n + 1) = some (m + n + 1) := T _ _ (by push_cast; ring)
  have e3 : I.toInt? ((m : 𝕜) + 2 * n) = some (m + 2 * n) := T _ _ (by push_cast; ring)
  have e4 : I.toInt? ((k : 𝕜) + 2 + -1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e5 : I.toInt? ((k : 𝕜) + 2 - 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e6 : I.toInt? ((k : 𝕜) + 2 + -2) = some k := T _ _ (by push_cast; ring)
  have e7 : I.toInt? ((k : 𝕜) + 2 - 2) = some k := T _ _ (by push_cast; ring)
  have e8 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e9 : I.toInt? (k : 𝕜) = some k := T _ _ (by push_cast; ring)
  have e10 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := T _ _ (by push_cast; ring)
  have z2 : ∀ x : 𝕜, x ^ ((k : ℤ) + 2) = x ^ (k + 2) := fun x => by
    rw [show ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have z1 : ∀ x : 𝕜, x ^ ((k : ℤ) + 1) = x ^ (k + 1) := fun x => by
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hk2 : ¬ ((k : ℤ) + 2 < 0) := by omega
  have hk1 : ¬ ((k : ℤ) + 1 < 0) := by omega
  have hD : ∀ w, Defined I (Function.update env "x" w) rule50.body → w ≠ 0 := by
    intro w h
    simp [rule50, Defined, eval, hkm, hkn, hkp] at h
    exact h.1 (by omega)
  have ht0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule50, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have hw0 := hD w hw
      simp [Defined, eval, hm, hn, hp, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, Toolkit.integrationRec8_toInt?_2 I,
        Toolkit.integrationRec8_toInt?_m1 I, hw0]
  · filter_upwards [hF] with w hw
    have hw0 := hD w hw
    simp [rule50, Defined, eval, recEnv, Toolkit.integrationRec8_toInt?_m1 I, Toolkit.integrationRec8_toInt?_2 I, hw0, hm, hn, hp,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, hm1', hmn1', zpow_ne_zero]
  · simp only [rule50, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule50.integrals.map (·.1)) Φ "x" w)
        rule50.result) = fun w =>
          w ^ (m + 1) * I.cos (env "a" + env "b" * w ^ n) ^ (k + 2) * ((m : 𝕜) + 1)⁻¹ +
          env "b" * (n : 𝕜) * ((k : 𝕜) + 2) * w ^ (m + n + 1) *
            I.sin (env "a" + env "b" * w ^ n) * I.cos (env "a" + env "b" * w ^ n) ^ (k + 1) *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ +
          -1 * env "b" ^ 2 * (n : 𝕜) ^ 2 * ((k : 𝕜) + 2) ^ 2 *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ * Φ "I1" w +
          env "b" ^ 2 * (n : 𝕜) ^ 2 * ((k : 𝕜) + 2) * ((k : 𝕜) + 2 - 1) *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ * Φ "I2" w := by
      funext w
      simp [rule50, eval, recEnv, Toolkit.integrationRec8_toInt?_m1 I, Toolkit.integrationRec8_toInt?_2 I, hm, hn, hp, e1, e2, e3, e4,
        e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, z1, z2]
      try ring_nf
      try simp
    rw [hfun]
    set u : 𝕜 → 𝕜 := fun w => env "a" + env "b" * w ^ n with hu
    have hU : HasDerivAt u (env "b" * ((n : 𝕜) * t ^ (n - 1))) t := by
      have := ((hasDerivAt_zpow n t (Or.inl ht0)).const_mul (env "b")).const_add (env "a")
      convert this using 1
    have hA : HasDerivAt (fun w : 𝕜 => w ^ (m + 1)) (((m : 𝕜) + 1) * t ^ m) t := by
      have := hasDerivAt_zpow (m + 1) t (Or.inl ht0)
      convert this using 1; push_cast; simp
    have hB : HasDerivAt (fun w : 𝕜 => w ^ (m + n + 1)) (((m : 𝕜) + n + 1) * t ^ (m + n)) t := by
      have := hasDerivAt_zpow (m + n + 1) t (Or.inl ht0)
      convert this using 1; push_cast; simp
    have hS : HasDerivAt (fun w => I.sin (u w)) (I.cos (u t) * (env "b" * ((n : 𝕜) * t ^ (n - 1)))) t :=
      (hs (u t)).comp t hU
    have hC : HasDerivAt (fun w => I.cos (u w)) (-I.sin (u t) * (env "b" * ((n : 𝕜) * t ^ (n - 1)))) t :=
      (hc (u t)).comp t hU
    have hS2 := hC.pow (k + 2)
    have hS1 := hC.pow (k + 1)
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega] at hS2 hS1
    refine (((((hA.mul hS2).mul_const _).add
      ((((hB.const_mul (env "b" * (n : 𝕜) * ((k : 𝕜) + 2))).mul hS).mul hS1).mul_const _)).add
      (hΦ1.const_mul _)).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rule50, eval, hm, hn, hp, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, z1, z2,
      Toolkit.integrationRec8_toInt?_2 I, Toolkit.integrationRec8_toInt?_m1 I, u]
    have h2n : t ^ (2 * n) = t ^ n * t ^ n := by rw [two_mul, zpow_add₀ ht0]
    simp only [zpow_add₀ ht0, zpow_sub_one₀ ht0, zpow_one, h2n]
    have h1 := mul_inv_cancel₀ hm1'
    have h2 := mul_inv_cancel₀ hmn1'
    have h3 := mul_inv_cancel₀ ht0
    have hsc' := hsc (env "a" + env "b" * t ^ n)
    set s := I.sin (env "a" + env "b" * t ^ n)
    set c := I.cos (env "a" + env "b" * t ^ n)
    set X := t ^ m
    set Y := t ^ n
    set ti := t⁻¹
    set i1 := ((m : 𝕜) + 1)⁻¹
    set i2 := ((m : 𝕜) + n + 1)⁻¹
    set K := (k : 𝕜)
    set N := (n : 𝕜)
    set M := (m : 𝕜)
    set B := env "b"
    linear_combination (X*c ^ k*(B^2*K^2*N*Y^2*c^2*i2 + B^2*K^2*N*Y^2*i2*s^2*t*ti - B^2*K^2*N*Y^2*i2 - B^2*K*N*Y^2*c^2*i2*t*ti + 4*B^2*K*N*Y^2*c^2*i2 + 3*B^2*K*N*Y^2*i2*s^2*t*ti - 3*B^2*K*N*Y^2*i2 - 2*B^2*N*Y^2*c^2*i2*t*ti + 4*B^2*N*Y^2*c^2*i2 + 2*B^2*N*Y^2*i2*s^2*t*ti - 2*B^2*N*Y^2*i2 + c^2)) * h1 +
      (-B*X*Y*c ^ k*(K + 2)*(B*K*N*Y*c^2*i1 + B*K*N*Y*i1*s^2*t*ti - B*K*N*Y*i1 - B*K*Y*c^2 - B*K*Y*s^2*t*ti + B*K*Y - B*N*Y*c^2*i1*t*ti + 2*B*N*Y*c^2*i1 + B*N*Y*i1*s^2*t*ti - B*N*Y*i1 + B*Y*c^2*t*ti - 2*B*Y*c^2 - B*Y*s^2*t*ti + B*Y - N*c*i1*s)) * h2 +
      (-B*X*Y*c ^ k*(K + 2)*(B*K*M*Y*i2*s^2 + B*K*N*Y*i1*s^2 + B*K*Y*i2*s^2 - B*K*Y*s^2 - B*M*Y*c^2*i2 + B*M*Y*i2*s^2 - B*N*Y*c^2*i1 + B*N*Y*i1*s^2 - B*Y*c^2*i2 + B*Y*c^2 + B*Y*i2*s^2 - B*Y*s^2 + N*c*i1*s)) * h3 +
      (-B^2*X*Y^2*c ^ k*(K + 1)*(K + 2)*(M*i2 + N*i1 + i2 - 1)) * hsc'

theorem rule50_real : rule50.Holds .real :=
  powCosPowReduce_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos
    Real.sin_sq_add_cos_sq

theorem rule50_complex : rule50.Holds .complex :=
  powCosPowReduce_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin
    Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem integrationRec82_toInt?_four (I : Interp 𝕜) : I.toInt? (4 : 𝕜) = some 4 :=
  (I.toInt?_eq _ _).2 (by simp)

/-- **4.1.12 #43** with `m = 2 n - 1`, `p > 1` and `b n p ≠ 0`: the reduction of
`x^m sin(a + b xⁿ)^p`. -/
theorem rubi4112r43Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    AntiderivRecHolds I "x" rule45_nondegenerate.conditions rule45_nondegenerate.body rule45_nondegenerate.result rule45_nondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "b" * env "n" * env "p" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)) (by simp [rule45_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW1' := hW1
  simp only [ne_eq, mul_eq_zero, not_or] at hW1'
  obtain ⟨⟨hb, hn⟩, hp0⟩ := hW1'
  have hmeq : env "m" + -1 * 2 * env "n" + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rule45_nondegenerate])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    push_cast at h
    linear_combination h
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [rule45_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule45_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule45_nondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule45_nondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : 1 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have hkj : k = 2 * j - 1 := by
    have h1 : I.toInt? (env "m") = some (2 * j - 1) :=
      (I.toInt?_eq _ _).2 (by push_cast; rw [← h_n]; linear_combination hmeq)
    rw [hk_m] at h1
    exact Option.some.inj h1
  have hj0 : j ≠ 0 := by
    intro h; apply hn; rw [h_n, h]; simp
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have e1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : I.toInt? (env "p" + -1 * 2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2' : I.toInt? (env "p" + -2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule45_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule45_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, e2, e2', hq0, hq2] at hw ⊢
    first | exact hw | exact ⟨hw.1, hw.2.1⟩ | exact ⟨hw.1, hw.2⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule45_nondegenerate, Defined, eval, recEnv, hk_m, hk_n, hk_p, e1, e1', Toolkit.integrationRec82_toInt?_neg_one, Toolkit.integrationRec82_toInt?_two, hq0, hq1, hb, hn, hp0] at hw ⊢
    first | exact hw.2 | exact ⟨hw.2, hw.2⟩ | exact ⟨hw.2, hw.2, hw.2⟩ | (trace_state; sorry)
  · simp only [rule45_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hD0 := hF.self_of_nhds
    simp [rule45_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, hq0] at hD0
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (by first | exact hD0.2 h | exact hD0 h | (trace_state; sorry))
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (t ^ k * I.sin (env "a" + env "b" * t ^ j) ^ (q - 2)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_n, e2, e2']
    have hEF : eval I (Function.update env "x" t) rule45_nondegenerate.body = t ^ k * I.sin (env "a" + env "b" * t ^ j) ^ q := by
      simp [rule45_nondegenerate, eval, hk_m, hk_n, hk_p]
    set W2 := (env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2)⁻¹ with hW2_def
    set W1 := (env "b" * env "n" * env "p")⁻¹ with hW1_def
    set P := (env "p")⁻¹ with hP_def
    have hU2 : env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2 * W2 = 1 := by
      rw [hW2_def]; exact mul_inv_cancel₀ (by simp [hb, hn, hp0])
    have hU1 : env "b" * env "n" * env "p" * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hW1
    have hUp : env "p" * P = 1 := by rw [hP_def]; exact mul_inv_cancel₀ hp0
    have hfun : (fun w => eval I (recEnv env (rule45_nondegenerate.integrals.map (·.1)) Φ "x" w) rule45_nondegenerate.result) =
        fun w => env "n" * I.sin (env "a" + env "b" * w ^ j) ^ q * W2 + -1 * w ^ j * I.cos (env "a" + env "b" * w ^ j) * I.sin (env "a" + env "b" * w ^ j) ^ (q - 1) * W1 + (env "p" + -1) * P * Φ "I1" w := by
      funext w
      simp [rule45_nondegenerate, eval, recEnv, hk_m, hk_n, hk_p, e1, e1', Toolkit.integrationRec82_toInt?_neg_one, Toolkit.integrationRec82_toInt?_two, hW2_def, hW1_def, hP_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    have hMd := HasDerivAt.comp t (hs _) hin
    have hNd := HasDerivAt.comp t (hcs _) hin
    have hX := hasDerivAt_zpow j t hx
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine ((((hMq.const_mul (env "n")).mul_const W2).add ((((hX.const_mul (-1)).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ'.const_mul ((env "p" + -1) * P))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply]
    have hTk : t ^ k = t ^ j * t ^ (j - 1) := by
      rw [hkj, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring
    have hM0 : I.sin (env "a" + env "b" * t ^ j) ^ q = I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) * I.sin (env "a" + env "b" * t ^ j) * I.sin (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.integrationRec82_zpow_succ_of _ _ (Or.inr (by omega)), ← Toolkit.integrationRec82_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hM1 : I.sin (env "a" + env "b" * t ^ j) ^ (q - 1) = I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) * I.sin (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.integrationRec82_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [show q - 1 - 1 = q - 2 by ring, hTk, hM0, hM1]
    have hpt := hp (env "a" + env "b" * t ^ j)
    generalize I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) = R
    generalize I.sin (env "a" + env "b" * t ^ j) = S at hpt ⊢
    generalize I.cos (env "a" + env "b" * t ^ j) = C at hpt ⊢
    generalize t ^ (j - 1) = T1
    generalize t ^ j = Tn
    clear_value W2 W1 P
    simp only [h_n, h_p] at hU2 hU1 hUp ⊢
    push_cast
    linear_combination (S * C * R * T1 * (j : 𝕜) * W1) * hU2 + (-C ^ 2 * R * T1 * Tn - S * C * R * T1 * env "b" * (j : 𝕜) ^ 2 * (q : 𝕜) * W2 + R * T1 * Tn * P) * hU1 + (R * T1 * Tn - R * T1 * Tn * env "b" * (j : 𝕜) * W1) * hUp + (R * T1 * Tn * (W1 * env "b" * (j : 𝕜) - 1)) * hpt

theorem rule45_nondegenerate_real : rule45_nondegenerate.Holds .real :=
  rubi4112r43Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq

theorem rule45_nondegenerate_complex : rule45_nondegenerate.Holds .complex :=
  rubi4112r43Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

/-- **4.1.12 #44** with `m = 2 n - 1`, `p > 1` and `b n p ≠ 0`: the reduction of
`x^m cos(a + b xⁿ)^p`. -/
theorem rubi4112r44Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    AntiderivRecHolds I "x" rule46_nondegenerate.conditions rule46_nondegenerate.body rule46_nondegenerate.result rule46_nondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "b" * env "n" * env "p" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)) (by simp [rule46_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW1' := hW1
  simp only [ne_eq, mul_eq_zero, not_or] at hW1'
  obtain ⟨⟨hb, hn⟩, hp0⟩ := hW1'
  have hmeq : env "m" + -1 * 2 * env "n" + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rule46_nondegenerate])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    push_cast at h
    linear_combination h
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [rule46_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule46_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule46_nondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule46_nondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : 1 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have hkj : k = 2 * j - 1 := by
    have h1 : I.toInt? (env "m") = some (2 * j - 1) :=
      (I.toInt?_eq _ _).2 (by push_cast; rw [← h_n]; linear_combination hmeq)
    rw [hk_m] at h1
    exact Option.some.inj h1
  have hj0 : j ≠ 0 := by
    intro h; apply hn; rw [h_n, h]; simp
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have e1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : I.toInt? (env "p" + -1 * 2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2' : I.toInt? (env "p" + -2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule46_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule46_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, e2, e2', hq0, hq2] at hw ⊢
    first | exact hw | exact ⟨hw.1, hw.2.1⟩ | exact ⟨hw.1, hw.2⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule46_nondegenerate, Defined, eval, recEnv, hk_m, hk_n, hk_p, e1, e1', Toolkit.integrationRec82_toInt?_neg_one, Toolkit.integrationRec82_toInt?_two, hq0, hq1, hb, hn, hp0] at hw ⊢
    first | exact hw.2 | exact ⟨hw.2, hw.2⟩ | exact ⟨hw.2, hw.2, hw.2⟩ | (trace_state; sorry)
  · simp only [rule46_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hD0 := hF.self_of_nhds
    simp [rule46_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, hq0] at hD0
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (by first | exact hD0.2 h | exact hD0 h | (trace_state; sorry))
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (t ^ k * I.cos (env "a" + env "b" * t ^ j) ^ (q - 2)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_n, e2, e2']
    have hEF : eval I (Function.update env "x" t) rule46_nondegenerate.body = t ^ k * I.cos (env "a" + env "b" * t ^ j) ^ q := by
      simp [rule46_nondegenerate, eval, hk_m, hk_n, hk_p]
    set W2 := (env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2)⁻¹ with hW2_def
    set W1 := (env "b" * env "n" * env "p")⁻¹ with hW1_def
    set P := (env "p")⁻¹ with hP_def
    have hU2 : env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2 * W2 = 1 := by
      rw [hW2_def]; exact mul_inv_cancel₀ (by simp [hb, hn, hp0])
    have hU1 : env "b" * env "n" * env "p" * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hW1
    have hUp : env "p" * P = 1 := by rw [hP_def]; exact mul_inv_cancel₀ hp0
    have hfun : (fun w => eval I (recEnv env (rule46_nondegenerate.integrals.map (·.1)) Φ "x" w) rule46_nondegenerate.result) =
        fun w => env "n" * I.cos (env "a" + env "b" * w ^ j) ^ q * W2 + 1 * w ^ j * I.sin (env "a" + env "b" * w ^ j) * I.cos (env "a" + env "b" * w ^ j) ^ (q - 1) * W1 + (env "p" + -1) * P * Φ "I1" w := by
      funext w
      simp [rule46_nondegenerate, eval, recEnv, hk_m, hk_n, hk_p, e1, e1', Toolkit.integrationRec82_toInt?_neg_one, Toolkit.integrationRec82_toInt?_two, hW2_def, hW1_def, hP_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    have hMd := HasDerivAt.comp t (hcs _) hin
    have hNd := HasDerivAt.comp t (hs _) hin
    have hX := hasDerivAt_zpow j t hx
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine ((((hMq.const_mul (env "n")).mul_const W2).add ((((hX.const_mul (1)).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ'.const_mul ((env "p" + -1) * P))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply]
    have hTk : t ^ k = t ^ j * t ^ (j - 1) := by
      rw [hkj, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring
    have hM0 : I.cos (env "a" + env "b" * t ^ j) ^ q = I.cos (env "a" + env "b" * t ^ j) ^ (q - 2) * I.cos (env "a" + env "b" * t ^ j) * I.cos (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.integrationRec82_zpow_succ_of _ _ (Or.inr (by omega)), ← Toolkit.integrationRec82_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hM1 : I.cos (env "a" + env "b" * t ^ j) ^ (q - 1) = I.cos (env "a" + env "b" * t ^ j) ^ (q - 2) * I.cos (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.integrationRec82_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [show q - 1 - 1 = q - 2 by ring, hTk, hM0, hM1]
    have hpt := hp (env "a" + env "b" * t ^ j)
    generalize I.cos (env "a" + env "b" * t ^ j) ^ (q - 2) = R
    generalize I.sin (env "a" + env "b" * t ^ j) = S at hpt ⊢
    generalize I.cos (env "a" + env "b" * t ^ j) = C at hpt ⊢
    generalize t ^ (j - 1) = T1
    generalize t ^ j = Tn
    clear_value W2 W1 P
    simp only [h_n, h_p] at hU2 hU1 hUp ⊢
    push_cast
    linear_combination (-C * S * R * T1 * (j : 𝕜) * W1) * hU2 + (-S ^ 2 * R * T1 * Tn + C * S * R * T1 * env "b" * (j : 𝕜) ^ 2 * (q : 𝕜) * W2 + R * T1 * Tn * P) * hU1 + (R * T1 * Tn - R * T1 * Tn * env "b" * (j : 𝕜) * W1) * hUp + (R * T1 * Tn * (W1 * env "b" * (j : 𝕜) - 1)) * hpt

theorem rule46_nondegenerate_real : rule46_nondegenerate.Holds .real :=
  rubi4112r44Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq

theorem rule46_nondegenerate_complex : rule46_nondegenerate.Holds .complex :=
  rubi4112r44Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.12 #33: rewriting as another integral. -/
theorem rubi4112r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule35_nondegenerate.conditions
      rule35_nondegenerate.body rule35_nondegenerate.result
      rule35_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule35_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n) + 1) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n)) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hme1 : P.powDefined e (n + (-1)) := K.defined_of_eq (-1) hme (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => c + d * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp1 : P.pow (e * t) (m + (-n) + 1) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ * (e * t) := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp2 : P.pow (e * t) (m + (-n)) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow e (n + (-1)) = P.pow e n / e ^ 1 := by
    rw [K.pow_shift hme0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hme0)).symm
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hb1 hb2 hbi hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (e * t) (m + (-n) + 1) = W1 at *
  have hsc1 := fc.sq (c + d * P.pow t n)
  generalize I.sin (c + d * P.pow t n) = sn1 at *
  generalize I.cos (c + d * P.pow t n) = cs1 at *
  generalize P.pow (e * t) (m + (-n)) = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  generalize P.pow e n = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rule35_nondegenerate_fractional_real : rule35_nondegenerate.HoldsF .real :=
  rubi4112r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem rule35_nondegenerate_fractional_complex : rule35_nondegenerate.HoldsF .complex :=
  rubi4112r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 4.1.12 #34: rewriting as another integral. -/
theorem rubi4112r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule36_nondegenerate.conditions
      rule36_nondegenerate.body rule36_nondegenerate.result
      rule36_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule36_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n) + 1) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n)) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hme1 : P.powDefined e (n + (-1)) := K.defined_of_eq (-1) hme (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => c + d * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp1 : P.pow (e * t) (m + (-n) + 1) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ * (e * t) := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp2 : P.pow (e * t) (m + (-n)) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow e (n + (-1)) = P.pow e n / e ^ 1 := by
    rw [K.pow_shift hme0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hme0)).symm
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hb1 hb2 hbi hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (e * t) (m + (-n) + 1) = W1 at *
  have hsc1 := fc.sq (c + d * P.pow t n)
  generalize I.sin (c + d * P.pow t n) = sn1 at *
  generalize I.cos (c + d * P.pow t n) = cs1 at *
  generalize P.pow (e * t) (m + (-n)) = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  generalize P.pow e n = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rule36_nondegenerate_fractional_real : rule36_nondegenerate.HoldsF .real :=
  rubi4112r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem rule36_nondegenerate_fractional_complex : rule36_nondegenerate.HoldsF .complex :=
  rubi4112r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 4.1.12 #43: lowering `p` by 2. -/
theorem rubi4112r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule45_nondegenerate.conditions
      rule45_nondegenerate.body rule45_nondegenerate.result
      rule45_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule45_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hl1, ⟨⟨hn1, hn2⟩, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n)) hb3.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n))
    hd2.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  field_simp
  grind

theorem rule45_nondegenerate_fractional_real : rule45_nondegenerate.HoldsF .real :=
  rubi4112r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    S4_1.section4_1_5_real_ord

theorem rule45_nondegenerate_fractional_complex : rule45_nondegenerate.HoldsF .complex :=
  rubi4112r43Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex S4_1.section4_1_5_complex_ord

/-- 4.1.12 #44: lowering `p` by 2. -/
theorem rubi4112r44Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule46_nondegenerate.conditions
      rule46_nondegenerate.body rule46_nondegenerate.result
      rule46_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule46_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hl1, ⟨⟨hn1, hn2⟩, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n)) hb3.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_add
    ((((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n))
    hd2.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + (-1)) = P.pow (I.cos (a + b * P.pow t n)) p /
    (I.cos (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.cos (a + b * P.pow t n)) (p + (-2)) = P.pow (I.cos (a + b * P.pow t n)) p /
    (I.cos (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  field_simp
  grind

theorem rule46_nondegenerate_fractional_real : rule46_nondegenerate.HoldsF .real :=
  rubi4112r44Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    S4_1.section4_1_5_real_ord

theorem rule46_nondegenerate_fractional_complex : rule46_nondegenerate.HoldsF .complex :=
  rubi4112r44Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex S4_1.section4_1_5_complex_ord

/-- 4.1.12 #45: splitting into two integrals. -/
theorem rubi4112r45Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule47_nondegenerate.conditions
      rule47_nondegenerate.body rule47_nondegenerate.result
      rule47_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule47_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hi1, ho1, hi2, ho2, ⟨⟨hn1, hn2⟩, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n)) hb3.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add (((((K.hasDerivAt_comp' (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul (chain (f := fun v => a + b * P.pow v n)
    (fc.cos _) (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n)) hd5.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W3 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  have hsc4 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  field_simp
  grind

theorem rule47_nondegenerate_fractional_real : rule47_nondegenerate.HoldsF .real :=
  rubi4112r45Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real S4_1.section4_1_5_real_ord

theorem rule47_nondegenerate_fractional_complex : rule47_nondegenerate.HoldsF .complex :=
  rubi4112r45Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex S4_1.section4_1_5_complex_ord

/-- 4.1.12 #46: splitting into two integrals. -/
theorem rubi4112r46Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule48_nondegenerate.conditions
      rule48_nondegenerate.body rule48_nondegenerate.result
      rule48_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule48_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hi1, ho1, hi2, ho2, ⟨⟨hn1, hn2⟩, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n)) hb3.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp' (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul (chain (f := fun v => a + b * P.pow v n)
    (fc.sin _) (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n)) hd5.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + (-1)) = P.pow (I.cos (a + b * P.pow t n)) p /
    (I.cos (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.cos (a + b * P.pow t n)) (p + (-2)) = P.pow (I.cos (a + b * P.pow t n)) p /
    (I.cos (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W3 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  have hsc4 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  field_simp
  grind

theorem rule48_nondegenerate_fractional_real : rule48_nondegenerate.HoldsF .real :=
  rubi4112r46Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real S4_1.section4_1_5_real_ord

theorem rule48_nondegenerate_fractional_complex : rule48_nondegenerate.HoldsF .complex :=
  rubi4112r46Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex S4_1.section4_1_5_complex_ord

/-- 4.1.12 #31: rewriting as another integral. -/
theorem rubi4112r31yNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule33_bNondegenerate.conditions
      rule33_bNondegenerate.body rule33_bNondegenerate.result
      rule33_bNondegenerate.integrals rule33_bNondegenerate.substs := by
  intro env hcs t hF
  simp [rule33_bNondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (n * 2⁻¹) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v (n * 2⁻¹)) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hd1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hal1 : P.pow t n = P.pow t (n * 2⁻¹) ^ 2 := by
    have h := (al.mul_int t (n * 2⁻¹) 2 hd1.self_of_nhds).2
    have e : n * 2⁻¹ * ((2 : ℤ) : 𝕜) = n := by
      push_cast
      field_simp
    rw [e] at h
    rw [h]
    exact zpow_ofNat _ _
  simp only [hal1]
  have hp1 : P.pow t (n * 2⁻¹) = P.pow t (n * 2⁻¹ + (-1)) * t ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  clear hb1 hb2 hd1 h1
  have hsc0 := fc.sq (a + b * (P.pow t (n * 2⁻¹)) ^ 2)
  generalize I.sin (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = sn1 at *
  generalize I.cos (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = cs1 at *
  generalize P.pow t (n * 2⁻¹ + (-1)) = W1 at *
  generalize P.pow t (n * 2⁻¹) = W2 at *
  simp only [hp1]
  field_simp

theorem rule33_bNondegenerate_fractional_real : rule33_bNondegenerate.HoldsF .real :=
  rubi4112r31yNondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule33_bNondegenerate_fractional_complex : rule33_bNondegenerate.HoldsF .complex :=
  rubi4112r31yNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

/-- 4.1.12 #32: rewriting as another integral. -/
theorem rubi4112r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule34_nondegenerate.conditions
      rule34_nondegenerate.body rule34_nondegenerate.result
      rule34_nondegenerate.integrals rule34_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule34_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (n * 2⁻¹) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v (n * 2⁻¹)) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hd1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hal1 : P.pow t n = P.pow t (n * 2⁻¹) ^ 2 := by
    have h := (al.mul_int t (n * 2⁻¹) 2 hd1.self_of_nhds).2
    have e : n * 2⁻¹ * ((2 : ℤ) : 𝕜) = n := by
      push_cast
      field_simp
    rw [e] at h
    rw [h]
    exact zpow_ofNat _ _
  simp only [hal1]
  have hp1 : P.pow t (n * 2⁻¹) = P.pow t (n * 2⁻¹ + (-1)) * t ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  clear hb1 hb2 hd1 h1
  have hsc0 := fc.sq (a + b * (P.pow t (n * 2⁻¹)) ^ 2)
  generalize I.sin (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = sn1 at *
  generalize I.cos (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = cs1 at *
  generalize P.pow t (n * 2⁻¹ + (-1)) = W1 at *
  generalize P.pow t (n * 2⁻¹) = W2 at *
  simp only [hp1]
  field_simp

theorem rule34_nondegenerate_fractional_real : rule34_nondegenerate.HoldsF .real :=
  rubi4112r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF .complex :=
  rubi4112r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

end

end OSR.Rubi.S4_1_12
