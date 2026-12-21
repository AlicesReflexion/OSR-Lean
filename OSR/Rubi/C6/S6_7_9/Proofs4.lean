module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.HyperbolicRepairSolve
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.SourceComplexWitness
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrinomialSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C6.S6_7_8.Proofs2
public import OSR.Rubi.C6.S6_7_9.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec124
public import OSR.Toolkit.IntegrationRec261
public import OSR.Toolkit.LocalSimp.ComplexSourcesA
public import OSR.Toolkit.LocalSimp.SourceHyperbolicPoles
public import OSR.Toolkit.Lp49HyperProducts
public import OSR.Toolkit.Lp50HyperExp
public import OSR.Toolkit.Lp50HyperProducts
public import OSR.Toolkit.Lp50HyperQuotients
public import OSR.Toolkit.Lp50ProductWitnesses
public import OSR.Toolkit.Lp60Cx6
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_9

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

noncomputable def env_rubi_6_7_9_r78 : String → ℂ := (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0)

/-- complex: counterexample at x=1 with a=1, b=1, c=1, e=1, f=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_6_7_9_r78_refuted_complex). -/
theorem rule80_listRule78_counterexample_complex : ¬ rule80_listRule78.Holds .complex := by
  apply SourceComplex.badRec rule80_listRule78 rfl env_rubi_6_7_9_r78 (1)
  · intro i hi
    simp only [rule80_listRule78, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule80_listRule78 env_rubi_6_7_9_r78
  · source_complex_near rule80_listRule78 env_rubi_6_7_9_r78
  · intro Φ
    cnorm rule80_listRule78 env_rubi_6_7_9_r78

noncomputable def env_rubi_6_7_9_r79 : String → ℂ := (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0)

/-- complex: counterexample at x=1 with a=1, b=1, c=1, e=1, f=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_6_7_9_r79_refuted_complex). -/
theorem rule81_listRule79_counterexample_complex : ¬ rule81_listRule79.Holds .complex := by
  apply SourceComplex.badRec rule81_listRule79 rfl env_rubi_6_7_9_r79 (1)
  · intro i hi
    simp only [rule81_listRule79, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule81_listRule79 env_rubi_6_7_9_r79
  · source_complex_near rule81_listRule79 env_rubi_6_7_9_r79
  · intro Φ
    cnorm rule81_listRule79 env_rubi_6_7_9_r79

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem to_exp (I : Interp K)
    (plus : ∀ t, I.fn .cosh t+I.fn .sinh t=I.exp t)
    (minus : ∀ t, I.fn .cosh t-I.fn .sinh t=I.exp (-t)) :
    WeightedStep I Toolkit.lp50HyperProducts_repaired.conditions Toolkit.lp50HyperProducts_repaired.body Toolkit.lp50HyperProducts_repaired.integrals[0].2 (.int 1) := by
  intro env gs x u src
  have det := gs Toolkit.sameSquare (by simp [Toolkit.lp50HyperProducts_repaired,Toolkit.expReduce,Toolkit.mkRule])
  have hb := gs (.ne (Toolkit.lp50HyperProducts_v "b") (.int 0)) (by simp [Toolkit.lp50HyperProducts_repaired])
  have ie : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have it : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  simp [Cond.Holds,Defined,eval,it] at det hb
  have base := Toolkit.exp_base _ _ _ plus minus (env "a") (env "b") (env "v") (by linear_combination det) hb
  rcases hn : I.toInt? (env "n") with _|n
  · simp [Toolkit.lp50HyperProducts_repaired,Toolkit.expReduce,Toolkit.mkRule,weightedEnv,Defined,eval,hn] at src
  simp [Toolkit.lp50HyperProducts_repaired,Toolkit.expReduce,Toolkit.mkRule,weightedEnv,Defined,eval,hn,base] at src
  simpa [Toolkit.lp50HyperProducts_repaired,Toolkit.expReduce,Toolkit.mkRule,weightedEnv,Defined,eval,hn,base,ie,hb] using src.2

/-- `S6_7_9.rule92_nondegenerate`, stated through its shared definition. -/
def rule92_nondegenerate : CRule := Toolkit.lp50HyperProducts_repaired

theorem rule92_nondegenerate_real : rule92_nondegenerate.Holds .real := by
  show Toolkit.lp50HyperProducts_repaired.Holds .real
  exact single (to_exp .real Real.cosh_add_sinh Real.cosh_sub_sinh)

theorem rule92_nondegenerate_complex : rule92_nondegenerate.Holds .complex := by
  show Toolkit.lp50HyperProducts_repaired.Holds .complex
  exact single (to_exp .complex Complex.cosh_add_sinh Complex.cosh_sub_sinh)

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted

theorem sechStep : WeightedStep .real Toolkit.guards Toolkit.sechReduce.body Toolkit.sechReduce.integrals[0].2 (.int 1) := by
  intro env gs x u src
  have eq := gs Toolkit.guards[1] (by exact List.getElem_mem ..)
  simp [Toolkit.guards,Cond.Holds,Defined,eval] at eq
  rcases hm : intValue? (env "m") with _|i
  · simp [Toolkit.sechReduce,Toolkit.mkRule,weightedEnv,Defined,eval,Interp.real,hm] at src
  rcases hn : intValue? (env "n") with _|j
  · simp [Toolkit.sechReduce,Toolkit.mkRule,weightedEnv,Defined,eval,Interp.real,hn] at src
  have nz := (Real.cosh_pos (env "v")).ne'
  simp [Toolkit.sechReduce,Toolkit.mkRule,weightedEnv,Defined,eval,Interp.real,Fn.sech,Real.tanh_eq_sinh_div_cosh,hm,hn,nz] at src
  have law := Toolkit.quotient_law (env "a") (env "b") (Real.cosh (env "v")) (Real.sinh (env "v")) i j nz (Toolkit.indices _ _ _ _ hm hn eq) (by tauto)
  simpa [Toolkit.sechReduce,Toolkit.mkRule,weightedEnv,Defined,eval,Interp.real,Fn.sech,Real.tanh_eq_sinh_div_cosh,hm,hn] using law

theorem cschStep : WeightedStep .real Toolkit.guards Toolkit.cschReduce.body Toolkit.cschReduce.integrals[0].2 (.int 1) := by
  intro env gs x u src
  have eq := gs Toolkit.guards[1] (by exact List.getElem_mem ..)
  simp [Toolkit.guards,Cond.Holds,Defined,eval] at eq
  rcases hm : intValue? (env "m") with _|i
  · simp [Toolkit.cschReduce,Toolkit.mkRule,weightedEnv,Defined,eval,Interp.real,hm] at src
  rcases hn : intValue? (env "n") with _|j
  · simp [Toolkit.cschReduce,Toolkit.mkRule,weightedEnv,Defined,eval,Interp.real,hn] at src
  simp [Toolkit.cschReduce,Toolkit.mkRule,weightedEnv,Defined,eval,Interp.real,Fn.csch,Fn.coth,Real.tanh_eq_sinh_div_cosh,hm,hn] at src
  have nz : Real.sinh (env "v")≠0 := by simpa using src.1.1
  have law := Toolkit.quotient_law (env "a") (env "b") (Real.sinh (env "v")) (Real.cosh (env "v")) i j nz (Toolkit.indices _ _ _ _ hm hn eq) (by simpa using src.2.2)
  rw [add_comm (env "a"*Real.sinh _)] at law
  simpa [Toolkit.cschReduce,Toolkit.mkRule,weightedEnv,Defined,eval,Interp.real,Fn.csch,Fn.coth,Real.tanh_eq_sinh_div_cosh,hm,hn] using law

/-- `S6_7_9.rule84`, stated through its shared definition. -/
def rule84 : CRule := Toolkit.sechReduce

theorem rule84_real : rule84.Holds .real := by
  show Toolkit.sechReduce.Holds .real
  exact single sechStep

/-- `S6_7_9.rule85`, stated through its shared definition. -/
def rule85 : CRule := Toolkit.cschReduce

theorem rule85_real : rule85.Holds .real := by
  show Toolkit.cschReduce.Holds .real
  exact single cschStep

end

section
attribute [-simp] _root_.OSR.FractionalPower.toInt?_ofNat _root_.OSR.FractionalPower.toInt?_neg_ofNat _root_.OSR.FractionalPower.toInt?_one _root_.OSR.FractionalPower.toInt?_neg_one _root_.OSR.FractionalPower.toInt?_zero _root_.OSR.TrinomialProofs.readNegOne _root_.OSR.TrinomialProofs.readTwo _root_.OSR.TrinomialProofs.readNegTwo
open OSR OSR.Calculus Filter Topology

theorem active_quotients : Toolkit.lp50ProductWitnesses_Active .real Toolkit.sechReduce ∧ Toolkit.lp50ProductWitnesses_Active .real Toolkit.cschReduce := by
  have intc (n : ℤ) := (Interp.real.toInt?_eq (n:ℝ) n).2 rfl
  have one : intValue? (1:ℝ)=some 1 := by simpa [Interp.real] using intc 1
  have minus : intValue? (-1:ℝ)=some (-1) := by simpa [Interp.real] using intc (-1)
  have zero : intValue? (0:ℝ)=some 0 := by simpa [Interp.real] using intc 0
  have ch := (Real.cosh_pos 1).ne'
  have sh := (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1)).ne'
  constructor
  all_goals
    refine ⟨Toolkit.qenv,?_,?_,?_⟩
    · norm_num [Toolkit.sechReduce,Toolkit.cschReduce,Toolkit.mkRule,Toolkit.guards,Toolkit.qenv,Cond.Holds,Defined,eval,Interp.real,zero,minus]
    · filter_upwards with z
      simp_all [Toolkit.sechReduce,Toolkit.cschReduce,Toolkit.mkRule,Toolkit.qenv,Defined,eval,Interp.real]
    · simp [Toolkit.sechReduce,Toolkit.cschReduce,Toolkit.mkRule,Toolkit.qenv,eval,Interp.real,Fn.sech,Fn.csch,one,minus,ch,sh]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem false_at (I : Interp K) (ok : I.fnDefined .sinh 1 ∧ I.fnDefined .cosh 1) :
    ¬ AntiderivRecHolds I "x" Toolkit.expReduce.conditions Toolkit.expReduce.body Toolkit.expReduce.result Toolkit.expReduce.integrals := by
  intro valid
  have it : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  have gs : ∀ c∈Toolkit.expReduce.conditions, c.Holds I (Toolkit.lp50ProductWitnesses_sample 0 1) := by
    simp [Toolkit.expReduce,Toolkit.mkRule,Cond.Holds,Defined,eval,Toolkit.lp50ProductWitnesses_sample,it]
  have dom : ∀ᶠ z in 𝓝 (0:K), Defined I (Function.update (Toolkit.lp50ProductWitnesses_sample 0 1) "x" z) Toolkit.expReduce.body := by
    filter_upwards with z
    simp [Toolkit.expReduce,Toolkit.mkRule,Toolkit.lp50ProductWitnesses_sample,Defined,eval,ok.1,ok.2,one]
  have h := (valid _ gs 0 dom).1 ("I1",Toolkit.lp50HyperProducts_residual) (by simp [Toolkit.expReduce,Toolkit.mkRule])
  simpa [Toolkit.lp50ProductWitnesses_sample] using Toolkit.lp50HyperExp_necessary I _ 0 h.self_of_nhds

/-- `S6_7_9.rule92`, stated through its shared definition. -/
def rule92 : CRule := Toolkit.expReduce

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule92_counterexample_real : ¬ rule92.Holds .real := by
  show ¬ Toolkit.expReduce.Holds .real
  exact false_at .real ⟨trivial,trivial⟩

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule92_counterexample_complex : ¬ rule92.Holds .complex := by
  show ¬ Toolkit.expReduce.Holds .complex
  exact false_at .complex ⟨trivial,trivial⟩

theorem active_exp (I : Interp K) (ok : I.fnDefined .sinh 1 ∧ I.fnDefined .cosh 1) :
    Toolkit.lp50ProductWitnesses_Active I Toolkit.lp50HyperProducts_repaired := by
  have it : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  refine ⟨Toolkit.lp50ProductWitnesses_sample 1 0,?_,?_,?_⟩
  · simp [Toolkit.lp50HyperProducts_repaired,Toolkit.expReduce,Toolkit.mkRule,Cond.Holds,Defined,eval,Toolkit.lp50ProductWitnesses_sample,it]
  · filter_upwards with z
    simp [Toolkit.lp50HyperProducts_repaired,Toolkit.expReduce,Toolkit.mkRule,Defined,eval,Toolkit.lp50ProductWitnesses_sample,ok.1,ok.2,zero]
  · simp [Toolkit.lp50HyperProducts_repaired,Toolkit.expReduce,Toolkit.mkRule,eval,Toolkit.lp50ProductWitnesses_sample,zero]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with a = 3, b = 3 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR7.r73_counterexample_real). -/
theorem rule80_counterexample_real : ¬ rule80.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule80.conditions rule80.body rule80.result rule80.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (3 : ℝ) else if s = "b" then (3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule80, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule80, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule80.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (3 : ℝ) else if s = "b" then (3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule80, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule80, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule80, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: with b = 3, e = 1 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR7.r74_counterexample_real). -/
theorem rule81_counterexample_real : ¬ rule81.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule81.conditions rule81.body rule81.result rule81.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (3 : ℝ) else if s = "e" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule81, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule81, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule81.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then (3 : ℝ) else if s = "e" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule81, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule81, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule81, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx6.r73_counterexample_complex). -/
theorem rule80_counterexample_complex : ¬ rule80.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule80.conditions rule80.body rule80.result rule80.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (3 : ℂ) else if s = "b" then (3 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (3 : ℂ) else if s = "b" then (3 : ℂ) else 0) (1 : ℂ) rule80.body (by simp [rule80, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule80, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule80.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" then (3 : ℂ) else if s = "b" then (3 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule80, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule80, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule80, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx6.r74_counterexample_complex). -/
theorem rule81_counterexample_complex : ¬ rule81.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule81.conditions rule81.body rule81.result rule81.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (3 : ℂ) else if s = "e" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" then (3 : ℂ) else if s = "e" then (1 : ℂ) else 0) (1 : ℂ) rule81.body (by simp [rule81, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule81, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule81.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" then (3 : ℂ) else if s = "e" then (1 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule81, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule81, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule81, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
attribute [local simp] _root_.OSR.Toolkit.sourceHyperbolicPoles_readTwo _root_.OSR.Toolkit.sourceHyperbolicPoles_readNegOne
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

/-- **One residual integral times a constant** `K I₁`: the integrand is pointwise `K H`. -/
theorem residualScale {cs : List Cond} (F H K : Expr)
    (hK : "x" ∉ K.varList ∧ ∀ h ∈ ["osrIntegral1"], h ∉ K.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) H) ∧
      eval I (Function.update env "x" t) F =
        eval I env K * eval I (Function.update env "x" t) H) :
    AntiderivRecHolds I "x" cs F (.app2 .mul K (.var "osrIntegral1")) [("osrIntegral1", H)] := by
  intro env hcs t hF
  obtain ⟨hk, hd, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact hd
  · have hΦ₁ : HasDerivAt (Φ "osrIntegral1") (eval I (Function.update env "x" t) H) t := hΦ ("osrIntegral1", H) (by simp)
    refine ⟨Filter.Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, Defined, (eval_recEnv_const hK.1 hK.2 env Φ v).2,
        hk, true_and]
    · have hfun : (fun v => eval I (recEnv env (([("osrIntegral1", H)] : List (String × Expr)).map (·.1))
          Φ "x" v) (.app2 .mul K (.var "osrIntegral1"))) = fun v => eval I env K * Φ "osrIntegral1" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_recEnv_const hK.1 hK.2 env Φ v).1]
        simp [recEnv]
      rw [hfun, heq]
      exact hΦ₁.const_mul _

end

section
attribute [local simp] _root_.OSR.Toolkit.sourceHyperbolicPoles_readTwo _root_.OSR.Toolkit.sourceHyperbolicPoles_readNegOne
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def coefficient : Expr → Expr
  | .app2 .mul k _ => k
  | e => e

theorem quot74 (b c S C : ℝ) (circle : C^2-S^2=1) (hc : C ≠ 0)
    (hd : b+c*(S/C)^2 ≠ 0) : b + -c + (b+c)*(C^2+S^2) ≠ 0 ∧
       C⁻¹^2*(b+c*(S/C)^2)⁻¹ = 2*(b + -c + (b+c)*(C^2+S^2))⁻¹ := by
  have eq : b + -c + (b+c)*(C^2+S^2) = 2*C^2*(b+c*(S/C)^2) := by
    field_simp [hc]
    grobner
  rw [eq]
  generalize hq : b+c*(S/C)^2 = Q at hd ⊢
  refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) hd, ?_⟩
  field_simp

theorem quot77 (a b c S C : ℝ) (circle : C^2-S^2=1) (hs : S ≠ 0)
    (hd : c+b*(C/S)^2+a*S⁻¹^2 ≠ 0) : 2*a+b + -c + (b+c)*(C^2+S^2) ≠ 0 ∧
       S⁻¹^2*(c+b*(C/S)^2+a*S⁻¹^2)⁻¹ = 2*(2*a+b + -c + (b+c)*(C^2+S^2))⁻¹ := by
  have eq : 2*a+b + -c + (b+c)*(C^2+S^2) = 2*S^2*(c+b*(C/S)^2+a*S⁻¹^2) := by
    field_simp [hs]
    grobner
  rw [eq]
  generalize hq : c+b*(C/S)^2+a*S⁻¹^2 = Q at hd ⊢
  refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hs)) hd, ?_⟩
  field_simp

theorem rule76_source_real : rule76_source.Holds .real := by
  apply residualScale rule76_source.body (rule76_source.integrals[0]!).2 (coefficient rule76_source.result) (by decide)
  intro env guards t source
  have gm := guards _ (show rule76_source.conditions[0]! ∈ rule76_source.conditions by simp [rule76_source])
  normalise [rule76_source,Cond.Holds, Defined, eval, Interp.real] at gm
  obtain ⟨k,hk⟩ := gm
  have dbl (w : ℝ) : 2*env "d" + 2*env "e"*w = 2*(env "d"+env "e"*w) := by ring
  have point (w : ℝ) (hw : Defined Interp.real (Function.update env "x" w) rule76_source.body) :
      Defined Interp.real (Function.update env "x" w) (rule76_source.integrals[0]!).2 ∧
      eval Interp.real (Function.update env "x" w) rule76_source.body =
        2*eval Interp.real (Function.update env "x" w) (rule76_source.integrals[0]!).2 := by
    normalise [rule76_source,coefficient,Defined,eval,Interp.real,Fn.sech,Fn.csch,Fn.coth,Real.tanh_eq_sinh_div_cosh, dbl,Real.cosh_two_mul,hk] at hw ⊢
    have q := quot74 (env "b") (env "c") _ _ (Real.cosh_sq_sub_sinh_sq (env "d"+env "e"*w))
      (Real.cosh_pos _).ne' (by tauto)
    constructor
    · tauto
    · linear_combination (env "f"+env "g"*w)^k*q.2
  exact ⟨by normalise [rule76_source,coefficient,Defined],source.mono fun z hz => (point z hz).1,(point t source.self_of_nhds).2⟩

theorem rule79_source_real : rule79_source.Holds .real := by
  apply residualScale rule79_source.body (rule79_source.integrals[0]!).2 (coefficient rule79_source.result) (by decide)
  intro env guards t source
  have gm := guards _ (show rule79_source.conditions[0]! ∈ rule79_source.conditions by simp [rule79_source])
  normalise [rule79_source,Cond.Holds, Defined, eval, Interp.real] at gm
  obtain ⟨k,hk⟩ := gm
  have dbl (w : ℝ) : 2*env "d" + 2*env "e"*w = 2*(env "d"+env "e"*w) := by ring
  have point (w : ℝ) (hw : Defined Interp.real (Function.update env "x" w) rule79_source.body) :
      Defined Interp.real (Function.update env "x" w) (rule79_source.integrals[0]!).2 ∧
      eval Interp.real (Function.update env "x" w) rule79_source.body =
        2*eval Interp.real (Function.update env "x" w) (rule79_source.integrals[0]!).2 := by
    normalise [rule79_source,coefficient,Defined,eval,Interp.real,Fn.sech,Fn.csch,Fn.coth,Real.tanh_eq_sinh_div_cosh, dbl,Real.cosh_two_mul,hk] at hw ⊢
    have q := quot77 (env "a") (env "b") (env "c") _ _ (Real.cosh_sq_sub_sinh_sq (env "d"+env "e"*w))
      (by simpa using hw.2.1) (by simpa only [inv_pow] using hw.2.2)
    simp only [inv_pow] at q
    constructor
    · tauto
    · linear_combination (env "f"+env "g"*w)^k*q.2
  exact ⟨by normalise [rule79_source,coefficient,Defined],source.mono fun z hz => (point z hz).1,(point t source.self_of_nhds).2⟩

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_9_r78 with non-degeneracy conditions (numerically checked) -/
def rule80_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r78_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:78"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.var "b") (.var "B"))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "d")) (.int 0)]
  priority := 9919
  description := "RUBI 6.7.9 #78"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:78" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#78"

/-- integration.rubi_6_7_9_r79 with non-degeneracy conditions (numerically checked) -/
def rule81_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r79_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:79"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "d")) (.int 0)]
  priority := 9920
  description := "RUBI 6.7.9 #79"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:79" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#79"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, b = 1, c = 1, e = 1, f = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi679r78_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule80_listRule78_counterexample_real : ¬ rule80_listRule78.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule80_listRule78.conditions rule80_listRule78.body rule80_listRule78.result rule80_listRule78.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0) (1 : ℝ) (by simp [rule80_listRule78, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec124_iv0, Toolkit.integrationRec124_iv1, Toolkit.integrationRec124_iv2, Toolkit.integrationRec124_iv3, Toolkit.integrationRec124_iv4, Toolkit.integrationRec124_ivm1, Toolkit.integrationRec124_ivm2, Toolkit.integrationRec124_ivm3, Toolkit.integrationRec124_ivm4, Toolkit.integrationRec124_ivm5, Toolkit.integrationRec124_ivm6, Toolkit.integrationRec124_ivm7, Toolkit.integrationRec124_ivm8, Toolkit.integrationRec124_ivm9, Toolkit.integrationRec124_ivm10, Toolkit.integrationRec124_ivm11, Toolkit.integrationRec124_ivm12, Toolkit.integrationRec124_ivnat, Toolkit.integrationRec124_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec124_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec124_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec124_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec124_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule80_listRule78, Defined, eval, Interp.real, Toolkit.integrationRec124_iv0, Toolkit.integrationRec124_iv1, Toolkit.integrationRec124_iv2, Toolkit.integrationRec124_iv3, Toolkit.integrationRec124_iv4, Toolkit.integrationRec124_ivm1, Toolkit.integrationRec124_ivm2, Toolkit.integrationRec124_ivm3, Toolkit.integrationRec124_ivm4, Toolkit.integrationRec124_ivm5, Toolkit.integrationRec124_ivm6, Toolkit.integrationRec124_ivm7, Toolkit.integrationRec124_ivm8, Toolkit.integrationRec124_ivm9, Toolkit.integrationRec124_ivm10, Toolkit.integrationRec124_ivm11, Toolkit.integrationRec124_ivm12, Toolkit.integrationRec124_ivnat, Toolkit.integrationRec124_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec124_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec124_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec124_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec124_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule80_listRule78.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule80_listRule78, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule80_listRule78, Defined, eval, Interp.real, Toolkit.integrationRec124_iv0, Toolkit.integrationRec124_iv1, Toolkit.integrationRec124_iv2, Toolkit.integrationRec124_iv3, Toolkit.integrationRec124_iv4, Toolkit.integrationRec124_ivm1, Toolkit.integrationRec124_ivm2, Toolkit.integrationRec124_ivm3, Toolkit.integrationRec124_ivm4, Toolkit.integrationRec124_ivm5, Toolkit.integrationRec124_ivm6, Toolkit.integrationRec124_ivm7, Toolkit.integrationRec124_ivm8, Toolkit.integrationRec124_ivm9, Toolkit.integrationRec124_ivm10, Toolkit.integrationRec124_ivm11, Toolkit.integrationRec124_ivm12, Toolkit.integrationRec124_ivnat, Toolkit.integrationRec124_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, b = 1, c = 1, e = 1, f = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi679r79_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule81_listRule79_counterexample_real : ¬ rule81_listRule79.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule81_listRule79.conditions rule81_listRule79.body rule81_listRule79.result rule81_listRule79.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0) (1 : ℝ) (by simp [rule81_listRule79, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec124_iv0, Toolkit.integrationRec124_iv1, Toolkit.integrationRec124_iv2, Toolkit.integrationRec124_iv3, Toolkit.integrationRec124_iv4, Toolkit.integrationRec124_ivm1, Toolkit.integrationRec124_ivm2, Toolkit.integrationRec124_ivm3, Toolkit.integrationRec124_ivm4, Toolkit.integrationRec124_ivm5, Toolkit.integrationRec124_ivm6, Toolkit.integrationRec124_ivm7, Toolkit.integrationRec124_ivm8, Toolkit.integrationRec124_ivm9, Toolkit.integrationRec124_ivm10, Toolkit.integrationRec124_ivm11, Toolkit.integrationRec124_ivm12, Toolkit.integrationRec124_ivnat, Toolkit.integrationRec124_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec124_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec124_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec124_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec124_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule81_listRule79, Defined, eval, Interp.real, Toolkit.integrationRec124_iv0, Toolkit.integrationRec124_iv1, Toolkit.integrationRec124_iv2, Toolkit.integrationRec124_iv3, Toolkit.integrationRec124_iv4, Toolkit.integrationRec124_ivm1, Toolkit.integrationRec124_ivm2, Toolkit.integrationRec124_ivm3, Toolkit.integrationRec124_ivm4, Toolkit.integrationRec124_ivm5, Toolkit.integrationRec124_ivm6, Toolkit.integrationRec124_ivm7, Toolkit.integrationRec124_ivm8, Toolkit.integrationRec124_ivm9, Toolkit.integrationRec124_ivm10, Toolkit.integrationRec124_ivm11, Toolkit.integrationRec124_ivm12, Toolkit.integrationRec124_ivnat, Toolkit.integrationRec124_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec124_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec124_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec124_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec124_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule81_listRule79.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule81_listRule79, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule81_listRule79, Defined, eval, Interp.real, Toolkit.integrationRec124_iv0, Toolkit.integrationRec124_iv1, Toolkit.integrationRec124_iv2, Toolkit.integrationRec124_iv3, Toolkit.integrationRec124_iv4, Toolkit.integrationRec124_ivm1, Toolkit.integrationRec124_ivm2, Toolkit.integrationRec124_ivm3, Toolkit.integrationRec124_ivm4, Toolkit.integrationRec124_ivm5, Toolkit.integrationRec124_ivm6, Toolkit.integrationRec124_ivm7, Toolkit.integrationRec124_ivm8, Toolkit.integrationRec124_ivm9, Toolkit.integrationRec124_ivm10, Toolkit.integrationRec124_ivm11, Toolkit.integrationRec124_ivm12, Toolkit.integrationRec124_ivnat, Toolkit.integrationRec124_ivneg, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule88_real : rule88.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule88.conditions rule88.body rule88.result rule88.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hbd : env "b" ^ 2 = env "d" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule88])
    simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at h; linear_combination h
  have hne : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule88])
    simp [Cond.Holds, Defined, eval, Interp.real] at h
    intro h0; apply h; linear_combination h0
  have hb0 : env "b" ≠ 0 := by
    intro h0; apply hne; rw [h0] at hbd ⊢; have : env "d" = 0 := by nlinarith
    rw [this]; ring
  have hd0 : env "d" ≠ 0 := by
    intro h0; apply hne; rw [h0] at hbd ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hK1 : (env "b" * env "c" + -(env "a" * env "d")) * (env "d")⁻¹ ≠ 0 :=
    mul_ne_zero (by intro h; apply hne; linear_combination h) (inv_ne_zero hd0)
  have hK2 : (env "b" * env "c" + -(env "a" * env "d")) * (env "b")⁻¹ ≠ 0 :=
    mul_ne_zero (by intro h; apply hne; linear_combination h) (inv_ne_zero hb0)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule88, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule88, Defined, eval, Interp.real, i2, im1, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢ <;>
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule88, Defined, eval, recEnv, Interp.real, i2, im1, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rule88, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule88, Defined, eval, recEnv, Interp.real, i2, im1, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)) ?_
    have hdb : env "d" = env "b" ∨ env "d" = -env "b" := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hbd with h | h
      · exact Or.inl h.symm
      · right; linear_combination h
    rcases hdb with hdb | hdb
    · try rw [hdb] at ht
      rw [hdb]
      have hδ : env "c" - env "a" ≠ 0 := by intro h; apply hne; rw [hdb]; linear_combination env "b" * h
      try rw [show (env "b" * env "c" + -(env "a" * env "b")) * (env "b")⁻¹ = env "c" - env "a" by field_simp; ring]
      rw [show env "c" + env "b" * t = (env "a" + env "b" * t) + (env "c" - env "a") by ring] at *
      have nC : Real.cosh (env "a" + env "b" * t) ≠ 0 := (Real.cosh_pos _).ne'
      have nCv : Real.cosh ((env "a" + env "b" * t) + (env "c" - env "a")) ≠ 0 := (Real.cosh_pos _).ne'
      have nD : Real.sinh (env "c" - env "a") ≠ 0 := by
        first | (intro h; rw [Real.sinh_eq_zero] at h; exact hδ h) | (intro h; exact absurd h (by tauto)) | exact fun _ => trivial | skip
      simp only [Real.sinh_add (env "a" + env "b" * t) (env "c" - env "a"), Real.cosh_add (env "a" + env "b" * t) (env "c" - env "a")] at *
      have hr := Real.cosh_sq_sub_sinh_sq (env "a" + env "b" * t)
      have hrD := Real.cosh_sq_sub_sinh_sq (env "c" - env "a")
      generalize Real.sinh (env "a" + env "b" * t) = S at *
      generalize Real.cosh (env "a" + env "b" * t) = C at *
      generalize Real.sinh (env "c" - env "a") = SD at *
      generalize Real.cosh (env "c" - env "a") = CD at *
      have hD0 : C * CD + SD * S ≠ 0 := by
        intro h; first | exact nCv (by linear_combination h) | exact nSv (by linear_combination h) | exact nCv (by linear_combination -h) | exact nSv (by linear_combination -h)
      field_simp
      linear_combination (SD) * hr + (0) * hrD
    · try rw [hdb] at ht
      rw [hdb]
      have hσ : env "a" + env "c" ≠ 0 := by intro h; apply hne; rw [hdb]; linear_combination env "b" * h
      try rw [show (env "b" * env "c" + -(env "a" * -env "b")) * (-env "b")⁻¹ = -(env "a" + env "c") by field_simp; ring]
      try rw [show (env "b" * env "c" + -(env "a" * -env "b")) * (env "b")⁻¹ = env "a" + env "c" by field_simp; ring]
      rw [show env "c" + -env "b" * t = (env "a" + env "c") - (env "a" + env "b" * t) by ring] at *
      have nC : Real.cosh (env "a" + env "b" * t) ≠ 0 := (Real.cosh_pos _).ne'
      have nCv : Real.cosh ((env "a" + env "c") - (env "a" + env "b" * t)) ≠ 0 := (Real.cosh_pos _).ne'
      have nD : Real.sinh (env "a" + env "c") ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; exact hσ h
      simp only [Real.sinh_sub (env "a" + env "c") (env "a" + env "b" * t), Real.cosh_sub (env "a" + env "c") (env "a" + env "b" * t), Real.sinh_neg, Real.cosh_neg] at *
      have hr := Real.cosh_sq_sub_sinh_sq (env "a" + env "b" * t)
      have hrD := Real.cosh_sq_sub_sinh_sq (env "a" + env "c")
      generalize Real.sinh (env "a" + env "b" * t) = S at *
      generalize Real.cosh (env "a" + env "b" * t) = C at *
      generalize Real.sinh (env "a" + env "c") = SD at *
      generalize Real.cosh (env "a" + env "c") = CD at *
      have hD0 : C * CD - SD * S ≠ 0 := by
        intro h; first | exact nCv (by linear_combination h) | exact nSv (by linear_combination h) | exact nCv (by linear_combination -h) | exact nSv (by linear_combination -h)
      field_simp
      linear_combination (SD) * hr + (0) * hrD

theorem rule89_real : rule89.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule89.conditions rule89.body rule89.result rule89.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hbd : env "b" ^ 2 = env "d" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule89])
    simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at h; linear_combination h
  have hne : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule89])
    simp [Cond.Holds, Defined, eval, Interp.real] at h
    intro h0; apply h; linear_combination h0
  have hb0 : env "b" ≠ 0 := by
    intro h0; apply hne; rw [h0] at hbd ⊢; have : env "d" = 0 := by nlinarith
    rw [this]; ring
  have hd0 : env "d" ≠ 0 := by
    intro h0; apply hne; rw [h0] at hbd ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hK1 : (env "b" * env "c" + -(env "a" * env "d")) * (env "d")⁻¹ ≠ 0 :=
    mul_ne_zero (by intro h; apply hne; linear_combination h) (inv_ne_zero hd0)
  have hK2 : (env "b" * env "c" + -(env "a" * env "d")) * (env "b")⁻¹ ≠ 0 :=
    mul_ne_zero (by intro h; apply hne; linear_combination h) (inv_ne_zero hb0)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule89, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule89, Defined, eval, Interp.real, i2, im1, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢ <;>
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule89, Defined, eval, recEnv, Interp.real, i2, im1, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rule89, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule89, Defined, eval, recEnv, Interp.real, i2, im1, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)) ?_
    have hdb : env "d" = env "b" ∨ env "d" = -env "b" := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hbd with h | h
      · exact Or.inl h.symm
      · right; linear_combination h
    rcases hdb with hdb | hdb
    · try rw [hdb] at ht
      rw [hdb]
      have hδ : env "c" - env "a" ≠ 0 := by intro h; apply hne; rw [hdb]; linear_combination env "b" * h
      try rw [show (env "b" * env "c" + -(env "a" * env "b")) * (env "b")⁻¹ = env "c" - env "a" by field_simp; ring]
      rw [show env "c" + env "b" * t = (env "a" + env "b" * t) + (env "c" - env "a") by ring] at *
      have nC : Real.cosh (env "a" + env "b" * t) ≠ 0 := (Real.cosh_pos _).ne'
      have nCv : Real.cosh ((env "a" + env "b" * t) + (env "c" - env "a")) ≠ 0 := (Real.cosh_pos _).ne'
      have nS : Real.sinh (env "a" + env "b" * t) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; tauto
      have nSv : Real.sinh ((env "a" + env "b" * t) + (env "c" - env "a")) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; apply ht.2; linear_combination h
      have nD : Real.sinh (env "c" - env "a") ≠ 0 := by
        first | (intro h; rw [Real.sinh_eq_zero] at h; exact hδ h) | (intro h; exact absurd h (by tauto)) | exact fun _ => trivial | skip
      simp only [Real.sinh_add (env "a" + env "b" * t) (env "c" - env "a"), Real.cosh_add (env "a" + env "b" * t) (env "c" - env "a")] at *
      have hr := Real.cosh_sq_sub_sinh_sq (env "a" + env "b" * t)
      have hrD := Real.cosh_sq_sub_sinh_sq (env "c" - env "a")
      generalize Real.sinh (env "a" + env "b" * t) = S at *
      generalize Real.cosh (env "a" + env "b" * t) = C at *
      generalize Real.sinh (env "c" - env "a") = SD at *
      generalize Real.cosh (env "c" - env "a") = CD at *
      have hD0 : S * CD + SD * C ≠ 0 := by
        intro h; first | exact nCv (by linear_combination h) | exact nSv (by linear_combination h) | exact nCv (by linear_combination -h) | exact nSv (by linear_combination -h)
      field_simp
      linear_combination (SD) * hr + (0) * hrD
    · try rw [hdb] at ht
      rw [hdb]
      have hσ : env "a" + env "c" ≠ 0 := by intro h; apply hne; rw [hdb]; linear_combination env "b" * h
      try rw [show (env "b" * env "c" + -(env "a" * -env "b")) * (-env "b")⁻¹ = -(env "a" + env "c") by field_simp; ring]
      try rw [show (env "b" * env "c" + -(env "a" * -env "b")) * (env "b")⁻¹ = env "a" + env "c" by field_simp; ring]
      rw [show env "c" + -env "b" * t = (env "a" + env "c") - (env "a" + env "b" * t) by ring] at *
      have nC : Real.cosh (env "a" + env "b" * t) ≠ 0 := (Real.cosh_pos _).ne'
      have nCv : Real.cosh ((env "a" + env "c") - (env "a" + env "b" * t)) ≠ 0 := (Real.cosh_pos _).ne'
      have nS : Real.sinh (env "a" + env "b" * t) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; tauto
      have nSv : Real.sinh ((env "a" + env "c") - (env "a" + env "b" * t)) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; apply ht.2; linear_combination h
      have nD : Real.sinh (env "a" + env "c") ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; exact hσ h
      simp only [Real.sinh_sub (env "a" + env "c") (env "a" + env "b" * t), Real.cosh_sub (env "a" + env "c") (env "a" + env "b" * t), Real.sinh_neg, Real.cosh_neg] at *
      have hr := Real.cosh_sq_sub_sinh_sq (env "a" + env "b" * t)
      have hrD := Real.cosh_sq_sub_sinh_sq (env "a" + env "c")
      generalize Real.sinh (env "a" + env "b" * t) = S at *
      generalize Real.cosh (env "a" + env "b" * t) = C at *
      generalize Real.sinh (env "a" + env "c") = SD at *
      generalize Real.cosh (env "a" + env "c") = CD at *
      have hD0 : SD * C - S * CD ≠ 0 := by
        intro h; first | exact nCv (by linear_combination h) | exact nSv (by linear_combination h) | exact nCv (by linear_combination -h) | exact nSv (by linear_combination -h)
      field_simp
      linear_combination (SD) * hr + (0) * hrD

theorem rule90_real : rule90.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule90.conditions rule90.body rule90.result rule90.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hbd : env "b" ^ 2 = env "d" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule90])
    simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at h; linear_combination h
  have hne : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule90])
    simp [Cond.Holds, Defined, eval, Interp.real] at h
    intro h0; apply h; linear_combination h0
  have hb0 : env "b" ≠ 0 := by
    intro h0; apply hne; rw [h0] at hbd ⊢; have : env "d" = 0 := by nlinarith
    rw [this]; ring
  have hd0 : env "d" ≠ 0 := by
    intro h0; apply hne; rw [h0] at hbd ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hK1 : (env "b" * env "c" + -(env "a" * env "d")) * (env "d")⁻¹ ≠ 0 :=
    mul_ne_zero (by intro h; apply hne; linear_combination h) (inv_ne_zero hd0)
  have hK2 : (env "b" * env "c" + -(env "a" * env "d")) * (env "b")⁻¹ ≠ 0 :=
    mul_ne_zero (by intro h; apply hne; linear_combination h) (inv_ne_zero hb0)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule90, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule90, Defined, eval, Interp.real, i2, im1, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢ <;>
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule90, Defined, eval, recEnv, Interp.real, i2, im1, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rule90, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule90, Defined, eval, recEnv, Interp.real, i2, im1, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at ht hΦ ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (((hasDerivAt_id t).const_mul _).mul_const _).add ((hΦ.const_mul _).neg)
        | exact (((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ.const_mul _)
        | exact ((((hasDerivAt_id t).const_mul _).mul_const _).neg).add (hΦ.const_mul _)) ?_
    have hdb : env "d" = env "b" ∨ env "d" = -env "b" := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hbd with h | h
      · exact Or.inl h.symm
      · right; linear_combination h
    rcases hdb with hdb | hdb
    · try rw [hdb] at ht
      rw [hdb]
      have hδ : env "c" - env "a" ≠ 0 := by intro h; apply hne; rw [hdb]; linear_combination env "b" * h
      try rw [show (env "b" * env "c" + -(env "a" * env "b")) * (env "b")⁻¹ = env "c" - env "a" by field_simp; ring]
      rw [show env "c" + env "b" * t = (env "a" + env "b" * t) + (env "c" - env "a") by ring] at *
      have nC : Real.cosh (env "a" + env "b" * t) ≠ 0 := (Real.cosh_pos _).ne'
      have nCv : Real.cosh ((env "a" + env "b" * t) + (env "c" - env "a")) ≠ 0 := (Real.cosh_pos _).ne'
      have nD : Real.sinh (env "c" - env "a") ≠ 0 := by
        first | (intro h; rw [Real.sinh_eq_zero] at h; exact hδ h) | (intro h; exact absurd h (by tauto)) | exact fun _ => trivial | skip
      simp only [Real.sinh_add (env "a" + env "b" * t) (env "c" - env "a"), Real.cosh_add (env "a" + env "b" * t) (env "c" - env "a")] at *
      have hr := Real.cosh_sq_sub_sinh_sq (env "a" + env "b" * t)
      have hrD := Real.cosh_sq_sub_sinh_sq (env "c" - env "a")
      generalize Real.sinh (env "a" + env "b" * t) = S at *
      generalize Real.cosh (env "a" + env "b" * t) = C at *
      generalize Real.sinh (env "c" - env "a") = SD at *
      generalize Real.cosh (env "c" - env "a") = CD at *
      have hD0 : CD * C + S * SD ≠ 0 := by
        intro h; first | exact nCv (by linear_combination h) | exact nSv (by linear_combination h) | exact nCv (by linear_combination -h) | exact nSv (by linear_combination -h)
      field_simp
      linear_combination (CD) * hr + (0) * hrD
    · try rw [hdb] at ht
      rw [hdb]
      have hσ : env "a" + env "c" ≠ 0 := by intro h; apply hne; rw [hdb]; linear_combination env "b" * h
      try rw [show (env "b" * env "c" + -(env "a" * -env "b")) * (-env "b")⁻¹ = -(env "a" + env "c") by field_simp; ring]
      try rw [show (env "b" * env "c" + -(env "a" * -env "b")) * (env "b")⁻¹ = env "a" + env "c" by field_simp; ring]
      rw [show env "c" + -env "b" * t = (env "a" + env "c") - (env "a" + env "b" * t) by ring] at *
      have nC : Real.cosh (env "a" + env "b" * t) ≠ 0 := (Real.cosh_pos _).ne'
      have nCv : Real.cosh ((env "a" + env "c") - (env "a" + env "b" * t)) ≠ 0 := (Real.cosh_pos _).ne'
      have nD : Real.sinh (env "a" + env "c") ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; exact hσ h
      simp only [Real.sinh_sub (env "a" + env "c") (env "a" + env "b" * t), Real.cosh_sub (env "a" + env "c") (env "a" + env "b" * t), Real.sinh_neg, Real.cosh_neg] at *
      have hr := Real.cosh_sq_sub_sinh_sq (env "a" + env "b" * t)
      have hrD := Real.cosh_sq_sub_sinh_sq (env "a" + env "c")
      generalize Real.sinh (env "a" + env "b" * t) = S at *
      generalize Real.cosh (env "a" + env "b" * t) = C at *
      generalize Real.sinh (env "a" + env "c") = SD at *
      generalize Real.cosh (env "a" + env "c") = CD at *
      field_simp
      linear_combination (-CD) * hr + (0) * hrD

theorem rule91_real : rule91.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule91.conditions rule91.body rule91.result rule91.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hbd : env "b" ^ 2 = env "d" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule91])
    simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at h; linear_combination h
  have hne : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule91])
    simp [Cond.Holds, Defined, eval, Interp.real] at h
    intro h0; apply h; linear_combination h0
  have hb0 : env "b" ≠ 0 := by
    intro h0; apply hne; rw [h0] at hbd ⊢; have : env "d" = 0 := by nlinarith
    rw [this]; ring
  have hd0 : env "d" ≠ 0 := by
    intro h0; apply hne; rw [h0] at hbd ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hK1 : (env "b" * env "c" + -(env "a" * env "d")) * (env "d")⁻¹ ≠ 0 :=
    mul_ne_zero (by intro h; apply hne; linear_combination h) (inv_ne_zero hd0)
  have hK2 : (env "b" * env "c" + -(env "a" * env "d")) * (env "b")⁻¹ ≠ 0 :=
    mul_ne_zero (by intro h; apply hne; linear_combination h) (inv_ne_zero hb0)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule91, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule91, Defined, eval, Interp.real, i2, im1, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢ <;>
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule91, Defined, eval, recEnv, Interp.real, i2, im1, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rule91, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule91, Defined, eval, recEnv, Interp.real, i2, im1, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at ht hΦ ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (((hasDerivAt_id t).const_mul _).mul_const _).add ((hΦ.const_mul _).neg)
        | exact (((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ.const_mul _)
        | exact ((((hasDerivAt_id t).const_mul _).mul_const _).neg).add (hΦ.const_mul _)) ?_
    have hdb : env "d" = env "b" ∨ env "d" = -env "b" := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hbd with h | h
      · exact Or.inl h.symm
      · right; linear_combination h
    rcases hdb with hdb | hdb
    · try rw [hdb] at ht
      rw [hdb]
      have hδ : env "c" - env "a" ≠ 0 := by intro h; apply hne; rw [hdb]; linear_combination env "b" * h
      try rw [show (env "b" * env "c" + -(env "a" * env "b")) * (env "b")⁻¹ = env "c" - env "a" by field_simp; ring]
      rw [show env "c" + env "b" * t = (env "a" + env "b" * t) + (env "c" - env "a") by ring] at *
      have nC : Real.cosh (env "a" + env "b" * t) ≠ 0 := (Real.cosh_pos _).ne'
      have nCv : Real.cosh ((env "a" + env "b" * t) + (env "c" - env "a")) ≠ 0 := (Real.cosh_pos _).ne'
      have nS : Real.sinh (env "a" + env "b" * t) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; tauto
      have nSv : Real.sinh ((env "a" + env "b" * t) + (env "c" - env "a")) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; apply ht.2; linear_combination h
      have nD : Real.sinh (env "c" - env "a") ≠ 0 := by
        first | (intro h; rw [Real.sinh_eq_zero] at h; exact hδ h) | (intro h; exact absurd h (by tauto)) | exact fun _ => trivial | skip
      simp only [Real.sinh_add (env "a" + env "b" * t) (env "c" - env "a"), Real.cosh_add (env "a" + env "b" * t) (env "c" - env "a")] at *
      have hr := Real.cosh_sq_sub_sinh_sq (env "a" + env "b" * t)
      have hrD := Real.cosh_sq_sub_sinh_sq (env "c" - env "a")
      generalize Real.sinh (env "a" + env "b" * t) = S at *
      generalize Real.cosh (env "a" + env "b" * t) = C at *
      generalize Real.sinh (env "c" - env "a") = SD at *
      generalize Real.cosh (env "c" - env "a") = CD at *
      have hD0 : CD * S + C * SD ≠ 0 := by
        intro h; first | exact nCv (by linear_combination h) | exact nSv (by linear_combination h) | exact nCv (by linear_combination -h) | exact nSv (by linear_combination -h)
      field_simp
      linear_combination (-CD) * hr + (0) * hrD
    · try rw [hdb] at ht
      rw [hdb]
      have hσ : env "a" + env "c" ≠ 0 := by intro h; apply hne; rw [hdb]; linear_combination env "b" * h
      try rw [show (env "b" * env "c" + -(env "a" * -env "b")) * (-env "b")⁻¹ = -(env "a" + env "c") by field_simp; ring]
      try rw [show (env "b" * env "c" + -(env "a" * -env "b")) * (env "b")⁻¹ = env "a" + env "c" by field_simp; ring]
      rw [show env "c" + -env "b" * t = (env "a" + env "c") - (env "a" + env "b" * t) by ring] at *
      have nC : Real.cosh (env "a" + env "b" * t) ≠ 0 := (Real.cosh_pos _).ne'
      have nCv : Real.cosh ((env "a" + env "c") - (env "a" + env "b" * t)) ≠ 0 := (Real.cosh_pos _).ne'
      have nS : Real.sinh (env "a" + env "b" * t) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; tauto
      have nSv : Real.sinh ((env "a" + env "c") - (env "a" + env "b" * t)) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; apply ht.2; linear_combination h
      have nD : Real.sinh (env "a" + env "c") ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; exact hσ h
      simp only [Real.sinh_sub (env "a" + env "c") (env "a" + env "b" * t), Real.cosh_sub (env "a" + env "c") (env "a" + env "b" * t), Real.sinh_neg, Real.cosh_neg] at *
      have hr := Real.cosh_sq_sub_sinh_sq (env "a" + env "b" * t)
      have hrD := Real.cosh_sq_sub_sinh_sq (env "a" + env "c")
      generalize Real.sinh (env "a" + env "b" * t) = S at *
      generalize Real.cosh (env "a" + env "b" * t) = C at *
      generalize Real.sinh (env "a" + env "c") = SD at *
      generalize Real.cosh (env "a" + env "c") = CD at *
      field_simp
      linear_combination (-CD) * hr + (0) * hrD

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule77_real : rule77.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule77.conditions rule77.body rule77.result rule77.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule77, Defined, eval, Interp.real, hk_m] at h
  have hc2 : ∀ w : ℝ, Real.cosh (2 * env "d" + 2 * env "e" * w) = 2 * Real.cosh (env "d" + env "e" * w) ^ 2 - 1 := by
    intro w; rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, Real.cosh_two_mul]
    linear_combination -Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * w)
  have ht := hF.self_of_nhds
  simp [rule77, Defined, eval, Interp.real, i2, im1, hk_m] at ht
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule77, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule77, Defined, eval, Interp.real, i2, im1, hk_m, hc2, Fn.sech, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * w)
    have hC0 : Real.cosh (env "d" + env "e" * w) ≠ 0 := (Real.cosh_pos _).ne'
    generalize Real.sinh (env "d" + env "e" * w) = S at *
    generalize Real.cosh (env "d" + env "e" * w) = C at *
    refine ⟨hw.1, ?_⟩
    intro hN; apply hw.2; field_simp; linear_combination (1 / 2 : ℝ) * hN - env "c" * hr
  · filter_upwards [hF] with w hw
    simp [rule77, Defined, eval, recEnv, Interp.real, i2, im1, hk_m, hc2, Fn.sech, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    try tauto
  · simp only [rule77, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    refine (hΦ.const_mul 2).congr_deriv ?_
    simp [rule77, Defined, eval, Interp.real, i2, im1, hk_m, hc2, Fn.sech, Real.tanh_eq_sinh_div_cosh] at ht ⊢
    obtain ⟨-, hX⟩ := ht
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    have hC0 : Real.cosh (env "d" + env "e" * t) ≠ 0 := (Real.cosh_pos _).ne'
    generalize Real.sinh (env "d" + env "e" * t) = S at *
    generalize Real.cosh (env "d" + env "e" * t) = C at *
    have hN : 2 * env "a" + env "b" + -env "c" + (env "b" + env "c") * (2 * C ^ 2 - 1) ≠ 0 := by
      intro hN; apply hX; field_simp; linear_combination (1 / 2 : ℝ) * hN - env "c" * hr
    have hX' : env "b" * C ^ 2 + env "a" + env "c" * S ^ 2 ≠ 0 := by intro h; apply hX; field_simp; linear_combination h
    field_simp
    linear_combination (-2 * env "c" * (env "f" + env "g" * t) ^ km) * hr

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule78_real : rule78.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule78.conditions rule78.body rule78.result rule78.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule78, Defined, eval, Interp.real, hk_m] at h
  have hc2 : ∀ w : ℝ, Real.cosh (2 * env "d" + 2 * env "e" * w) = 2 * Real.cosh (env "d" + env "e" * w) ^ 2 - 1 := by
    intro w; rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, Real.cosh_two_mul]
    linear_combination -Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * w)
  have ht := hF.self_of_nhds
  simp [rule78, Defined, eval, Interp.real, i2, im1, hk_m] at ht
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule78, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule78, Defined, eval, Interp.real, i2, im1, hk_m, hc2, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * w)
    have hC0 : Real.cosh (env "d" + env "e" * w) ≠ 0 := (Real.cosh_pos _).ne'
    have hS0 : Real.sinh (env "d" + env "e" * w) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; exact hw.2.1 h
    generalize Real.sinh (env "d" + env "e" * w) = S at *
    generalize Real.cosh (env "d" + env "e" * w) = C at *
    refine ⟨hw.1.1, ?_⟩
    intro hN; apply hw.2.2; field_simp; linear_combination (1 / 2 : ℝ) * hN - env "c" * hr
  · filter_upwards [hF] with w hw
    simp [rule78, Defined, eval, recEnv, Interp.real, i2, im1, hk_m, hc2, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    try tauto
  · simp only [rule78, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    refine (hΦ.const_mul 2).congr_deriv ?_
    simp [rule78, Defined, eval, Interp.real, i2, im1, hk_m, hc2, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at ht ⊢
    obtain ⟨-, hX⟩ := ht
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    have hC0 : Real.cosh (env "d" + env "e" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hS0 : Real.sinh (env "d" + env "e" * t) ≠ 0 := by intro h; rw [Real.sinh_eq_zero] at h; exact hX.1 h
    generalize Real.sinh (env "d" + env "e" * t) = S at *
    generalize Real.cosh (env "d" + env "e" * t) = C at *
    have hN : env "b" + -env "c" + (env "b" + env "c") * (2 * C ^ 2 - 1) ≠ 0 := by
      intro hN; apply hX.2; field_simp; linear_combination (1 / 2 : ℝ) * hN - env "c" * hr
    have hX' : env "c" * S ^ 2 + env "b" * C ^ 2 ≠ 0 := by intro h; apply hX.2; field_simp; linear_combination h
    field_simp
    first
      | linear_combination (-2 * env "c" * (env "f" + env "g" * t) ^ km) * hr
      | linear_combination (2 * env "c" * (env "f" + env "g" * t) ^ km) * hr
      | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule93_real : rule93.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule93.conditions rule93.body rule93.result rule93.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule93, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule93, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule93, Defined, eval, recEnv, Interp.real, i2, im1]
  · simp only [rule93, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule93, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rule93_complex : rule93.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule93.conditions rule93.body rule93.result rule93.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule93, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule93, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule93, Defined, eval, recEnv, Interp.complex, i2, im1]
  · simp only [rule93, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule93, eval, recEnv, Interp.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rule94_real : rule94.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule94.conditions rule94.body rule94.result rule94.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule94, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule94, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule94, Defined, eval, recEnv, Interp.real, i2, im1]
  · simp only [rule94, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule94, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rule94_complex : rule94.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule94.conditions rule94.body rule94.result rule94.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule94, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule94, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule94, Defined, eval, recEnv, Interp.complex, i2, im1]
  · simp only [rule94, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule94, eval, recEnv, Interp.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rule95_real : rule95.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule95.conditions rule95.body rule95.result rule95.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule95, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule95, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule95, Defined, eval, recEnv, Interp.real, i2, im1]
  · simp only [rule95, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule95, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rule95_complex : rule95.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule95.conditions rule95.body rule95.result rule95.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule95, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule95, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule95, Defined, eval, recEnv, Interp.complex, i2, im1]
  · simp only [rule95, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule95, eval, recEnv, Interp.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rule96_real : rule96.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule96.conditions rule96.body rule96.result rule96.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule96, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule96, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule96, Defined, eval, recEnv, Interp.real, i2, im1]
  · simp only [rule96, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule96, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rule96_complex : rule96.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule96.conditions rule96.body rule96.result rule96.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule96, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule96, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule96, Defined, eval, recEnv, Interp.complex, i2, im1]
  · simp only [rule96, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule96, eval, recEnv, Interp.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule80_nondegenerate_real : rule80_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule80_nondegenerate.conditions rule80_nondegenerate.body
    rule80_nondegenerate.result rule80_nondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rule80_nondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" + env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.var "b") (.var "B"))) (.int 0)) (by simp [rule80_nondegenerate])
    simpa [Cond.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule80_nondegenerate.body →
      env "a" + env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule80_nondegenerate, Defined, eval, Interp.real, Toolkit.integrationRec261_ivm1R, Toolkit.integrationRec261_iv2R] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule80_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, Toolkit.integrationRec261_ivm1R] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule80_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.integrationRec261_ivm1R] at h ⊢
    try tauto
  · simp only [rule80_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule80_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule80_nondegenerate.result) = fun w => env "B" * (env "e" + env "f" * w) *
            Real.cosh (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Real.sinh (env "c" + env "d" * w))⁻¹) + -(env "B") * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rule80_nondegenerate, eval, recEnv, Interp.real, Toolkit.integrationRec261_ivm1R, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := Toolkit.integrationRec261_hasDerivAt_lin (env "e") (env "f") t
    have hZ := (Real.hasDerivAt_cosh _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)
    have hY :=
        (((Real.hasDerivAt_sinh _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule80_nondegenerate, eval, Interp.real, Toolkit.integrationRec261_ivm1R, Toolkit.integrationRec261_iv2R, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Real.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Real.sinh (env "c" + env "d" * t) = S at hP ⊢
    generalize Real.cosh (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (-env "B"*env "b"*env "d"*env "e" - env "B"*env "b"*env "d"*env "f"*t) *
        hP + (-env "d"*env "e" - env "d"*env "f"*t) * hrel

theorem rule80_nondegenerate_complex : rule80_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule80_nondegenerate.conditions rule80_nondegenerate.body
    rule80_nondegenerate.result rule80_nondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rule80_nondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" + env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.var "b") (.var "B"))) (.int 0)) (by simp [rule80_nondegenerate])
    simpa [Cond.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule80_nondegenerate.body →
      env "a" + env "b" * Complex.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule80_nondegenerate, Defined, eval, Interp.complex, Toolkit.integrationRec261_ivm1C, Toolkit.integrationRec261_iv2C] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule80_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, Toolkit.integrationRec261_ivm1C] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule80_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.integrationRec261_ivm1C] at h ⊢
    try tauto
  · simp only [rule80_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.complex (recEnv env (rule80_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule80_nondegenerate.result) = fun w => env "B" * (env "e" + env "f" * w) *
            Complex.cosh (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Complex.sinh (env "c" + env "d" * w))⁻¹) + -(env "B") * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rule80_nondegenerate, eval, recEnv, Interp.complex, Toolkit.integrationRec261_ivm1C, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := Toolkit.integrationRec261_hasDerivAt_lin (env "e") (env "f") t
    have hZ := (Complex.hasDerivAt_cosh _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)
    have hY :=
        (((Complex.hasDerivAt_sinh _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule80_nondegenerate, eval, Interp.complex, Toolkit.integrationRec261_ivm1C, Toolkit.integrationRec261_iv2C, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Complex.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Complex.sinh (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Complex.sinh (env "c" + env "d" * t) = S at hP ⊢
    generalize Complex.cosh (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (-env "B"*env "b"*env "d"*env "e" - env "B"*env "b"*env "d"*env "f"*t) *
        hP + (-env "d"*env "e" - env "d"*env "f"*t) * hrel

theorem rule81_nondegenerate_real : rule81_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule81_nondegenerate.conditions rule81_nondegenerate.body
    rule81_nondegenerate.result rule81_nondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rule81_nondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" - env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rule81_nondegenerate])
    simpa [Cond.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule81_nondegenerate.body →
      env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule81_nondegenerate, Defined, eval, Interp.real, Toolkit.integrationRec261_ivm1R, Toolkit.integrationRec261_iv2R] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule81_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, Toolkit.integrationRec261_ivm1R] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule81_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.integrationRec261_ivm1R] at h ⊢
    try tauto
  · simp only [rule81_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule81_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule81_nondegenerate.result) = fun w => env "B" * (env "e" + env "f" * w) *
            Real.sinh (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Real.cosh (env "c" + env "d" * w))⁻¹) + -(env "B") * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rule81_nondegenerate, eval, recEnv, Interp.real, Toolkit.integrationRec261_ivm1R, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := Toolkit.integrationRec261_hasDerivAt_lin (env "e") (env "f") t
    have hZ := (Real.hasDerivAt_sinh _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)
    have hY :=
        (((Real.hasDerivAt_cosh _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule81_nondegenerate, eval, Interp.real, Toolkit.integrationRec261_ivm1R, Toolkit.integrationRec261_iv2R, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Real.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Real.sinh (env "c" + env "d" * t) = S at hP ⊢
    generalize Real.cosh (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (env "B"*env "b"*env "d"*env "e" + env "B"*env "b"*env "d"*env "f"*t) * hP +
        (-env "d"*env "e" - env "d"*env "f"*t) * hrel

theorem rule81_nondegenerate_complex : rule81_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule81_nondegenerate.conditions rule81_nondegenerate.body
    rule81_nondegenerate.result rule81_nondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rule81_nondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" - env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rule81_nondegenerate])
    simpa [Cond.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule81_nondegenerate.body →
      env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule81_nondegenerate, Defined, eval, Interp.complex, Toolkit.integrationRec261_ivm1C, Toolkit.integrationRec261_iv2C] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule81_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, Toolkit.integrationRec261_ivm1C] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule81_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.integrationRec261_ivm1C] at h ⊢
    try tauto
  · simp only [rule81_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.complex (recEnv env (rule81_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule81_nondegenerate.result) = fun w => env "B" * (env "e" + env "f" * w) *
            Complex.sinh (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Complex.cosh (env "c" + env "d" * w))⁻¹) + -(env "B") * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rule81_nondegenerate, eval, recEnv, Interp.complex, Toolkit.integrationRec261_ivm1C, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := Toolkit.integrationRec261_hasDerivAt_lin (env "e") (env "f") t
    have hZ := (Complex.hasDerivAt_sinh _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)
    have hY :=
        (((Complex.hasDerivAt_cosh _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule81_nondegenerate, eval, Interp.complex, Toolkit.integrationRec261_ivm1C, Toolkit.integrationRec261_iv2C, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Complex.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Complex.sinh (env "c" + env "d" * t) = S at hP ⊢
    generalize Complex.cosh (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (env "B"*env "b"*env "d"*env "e" + env "B"*env "b"*env "d"*env "f"*t) * hP +
        (-env "d"*env "e" - env "d"*env "f"*t) * hrel

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.9 #91: splitting into two integrals. -/
theorem rubi679r91_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule93.conditions
      rule93.body rule93.result
      rule93.integrals := by
  intro env _ t hF
  simp [rule93, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_neg_sinh (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hx2 := fc.exp_sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ch1 at *
  have hex2 := fc.exp_ne (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
  generalize I.exp (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2)) = ex1 at *
  have hex3 := fc.exp_ne (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.exp (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ex2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rule93_fractional_real : rule93.HoldsF .real :=
  rubi679r91_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.9 #92: splitting into two integrals. -/
theorem rubi679r92_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule94.conditions
      rule94.body rule94.result
      rule94.integrals := by
  intro env _ t hF
  simp [rule94, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := lc.ln_ne _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_neg_sinh (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hx2 := fc.exp_sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ch1 at *
  have hex2 := fc.exp_ne (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
  generalize I.exp (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2)) = ex1 at *
  have hex3 := fc.exp_ne (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.exp (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ex2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rule94_fractional_real : rule94.HoldsF .real :=
  rubi679r92_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.9 #93: splitting into two integrals. -/
theorem rubi679r93_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule95.conditions
      rule95.body rule95.result
      rule95.integrals := by
  intro env _ t hF
  simp [rule95, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 hb4 h1 h2
  have hx1 := fc.exp_neg_sinh (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hx2 := fc.exp_sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ch1 at *
  have hex2 := fc.exp_ne (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
  generalize I.exp (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2)) = ex1 at *
  have hex3 := fc.exp_ne (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.exp (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ex2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rule95_fractional_real : rule95.HoldsF .real :=
  rubi679r93_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.9 #94: splitting into two integrals. -/
theorem rubi679r94_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule96.conditions
      rule96.body rule96.result
      rule96.integrals := by
  intro env _ t hF
  simp [rule96, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 hb4 h1 h2
  have hx1 := fc.exp_neg_sinh (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hx2 := fc.exp_sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
    (d * (a + b * I.ln (c * P.pow t n)) ^ 2) (by ring)
  have hsc0 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.fn Op1.sinh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = sh1 at *
  generalize I.fn Op1.cosh (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ch1 at *
  have hex2 := fc.exp_ne (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2))
  generalize I.exp (-(d * (a + b * I.ln (c * P.pow t n)) ^ 2)) = ex1 at *
  have hex3 := fc.exp_ne (d * (a + b * I.ln (c * P.pow t n)) ^ 2)
  generalize I.exp (d * (a + b * I.ln (c * P.pow t n)) ^ 2) = ex2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rule96_fractional_real : rule96.HoldsF .real :=
  rubi679r94_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

end

end OSR.Rubi.S6_7_9
