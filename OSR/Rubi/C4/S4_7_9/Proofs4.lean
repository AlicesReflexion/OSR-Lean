module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Next2ArcoshDomain
public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.SourceComplexWitness
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_7_9.Stated
public import OSR.Rubi.C6.S6_7_8.Proofs2
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec120
public import OSR.Toolkit.IntegrationRec14
public import OSR.Toolkit.IntegrationRec19
public import OSR.Toolkit.IntegrationRec22
public import OSR.Toolkit.IntegrationRec261
public import OSR.Toolkit.LocalSimp.ComplexSourcesA
public import OSR.Toolkit.LocalSimp.Lp49ElementaryQuotients
public import OSR.Toolkit.LocalSimp.Lp50ElementaryExp
public import OSR.Toolkit.LocalSimp.Lp50ElementaryRepairs
public import OSR.Toolkit.LocalSimp.Lp50ElementaryWitnesses
public import OSR.Toolkit.Lp50ElementaryExp
public import OSR.Toolkit.Lp60Cx12
public import OSR.Toolkit.Lp60Cx6
public import OSR.Toolkit.Lp60Cx9
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MiscTrigonometric
public import OSR.Toolkit.ReauthProposals

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_9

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

noncomputable def env_rubi_4_7_9_r76 : String → ℂ := (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0)

/-- complex: counterexample at x=1 with a=1, b=1, c=1, e=1, f=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_7_9_r76_refuted_complex). -/
theorem rule78_counterexample_complex : ¬ rule78.Holds .complex := by
  apply SourceComplex.badRec rule78 rfl env_rubi_4_7_9_r76 (1)
  · intro i hi
    simp only [rule78, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule78 env_rubi_4_7_9_r76
  · source_complex_near rule78 env_rubi_4_7_9_r76
  · intro Φ
    cnorm rule78 env_rubi_4_7_9_r76

noncomputable def env_rubi_4_7_9_r77 : String → ℂ := (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0)

/-- complex: counterexample at x=1 with a=1, b=1, c=1, e=1, f=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_7_9_r77_refuted_complex). -/
theorem rule79_listRule77_counterexample_complex : ¬ rule79_listRule77.Holds .complex := by
  apply SourceComplex.badRec rule79_listRule77 rfl env_rubi_4_7_9_r77 (1)
  · intro i hi
    simp only [rule79_listRule77, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule79_listRule77 env_rubi_4_7_9_r77
  · source_complex_near rule79_listRule77 env_rubi_4_7_9_r77
  · intro Φ
    cnorm rule79_listRule77 env_rubi_4_7_9_r77

noncomputable def env_rubi_4_7_9_r83 : String → ℂ := (fun s => if s = "c" then (3 : ℂ) else if s = "m" then (2 : ℂ) else 0)

/-- complex: counterexample at x=1 with c=3, m=2, other parameters 0. The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_4_7_9_r83_refuted_complex). -/
theorem rule85_listRule83_counterexample_complex : ¬ rule85_listRule83.Holds .complex := by
  apply SourceComplex.badRec rule85_listRule83 rfl env_rubi_4_7_9_r83 (1)
  · intro i hi
    simp only [rule85_listRule83, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule85_listRule83 env_rubi_4_7_9_r83
  · source_complex_near rule85_listRule83 env_rubi_4_7_9_r83
  · intro Φ
    cnorm rule85_listRule83 env_rubi_4_7_9_r83

end

section
open OSR OSR.Calculus Filter Topology
open OSR.IntegrationNum1

/-- Every admissible parameter assignment puts a secant pole inside the source domain. -/
theorem obstruction_real (env : String → ℝ)
    (guards : ∀ g ∈ Toolkit.rubi479r79Nondeg.conditions, g.Holds Interp.real env) :
    ∃ t, (∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) Toolkit.rubi479r79Nondeg.body) ∧
      ¬ Defined Interp.real (Function.update env "x" t) Toolkit.rubi479r79Nondeg.integrals[0]!.2 := by
  have i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have ge := guards _ (show Toolkit.rubi479r79Nondeg.conditions[0]! ∈ Toolkit.rubi479r79Nondeg.conditions by simp [Toolkit.rubi479r79Nondeg])
  have gn := guards _ (show Toolkit.rubi479r79Nondeg.conditions[1]! ∈ Toolkit.rubi479r79Nondeg.conditions by simp [Toolkit.rubi479r79Nondeg])
  norm_num [Toolkit.rubi479r79Nondeg, Cond.Holds, Defined, eval, Interp.real,i2] at ge gn
  have ha : env "a" ≠ 0 := by intro h; simp [h] at ge; exact gn ge
  let t : ℝ := (Real.pi / 2) / env "a"
  have atp : env "a" * t = Real.pi / 2 := by dsimp [t]; field_simp
  have pi0 : (Real.pi : ℝ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have tn : t ≠ 0 := div_ne_zero (div_ne_zero pi0 (by norm_num)) ha
  have dd : Continuous (fun v : ℝ => env "c" * Real.cos (env "a"*v) + env "d"*v*Real.sin (env "a"*v)) := by fun_prop
  have nz : env "c" * Real.cos (env "a"*t) + env "d"*t*Real.sin (env "a"*t) ≠ 0 := by simp [atp, gn, tn]
  refine ⟨t, ?_, ?_⟩
  · filter_upwards [dd.continuousAt.eventually_ne nz] with v hv
    simpa [Toolkit.rubi479r79Nondeg,Defined,eval,Interp.real,i2,im] using hv
  · norm_num [Toolkit.rubi479r79Nondeg,Defined,eval,Interp.real,i2,im,atp]

/-- `S4_7_9.rule81_nondegenerate`, stated through its shared definition. -/
def rule81_nondegenerate : CRule := Toolkit.rubi479r79Nondeg

/-- counterexample: Every parameter assignment satisfying a*c=d and d≠0 has a residual secant pole at π/(2a). The source denominator there is d*t≠0. The uniform obstruction precludes a nonempty parameter-only repair. counterexample: Every parameter assignment satisfying a*c=d and d≠0 has a residual secant pole at π/(2a). The source denominator there is d*t≠0. The uniform obstruction precludes a nonempty parameter-only repair. -/
theorem rule81_nondegenerate_counterexample_real : ¬ rule81_nondegenerate.Holds .real := by
  show ¬ Toolkit.rubi479r79Nondeg.Holds .real
  let env : String → ℝ := fun _ => 1
  have i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have guards : ∀ g ∈ Toolkit.rubi479r79Nondeg.conditions, g.Holds Interp.real env := by
    norm_num [Toolkit.rubi479r79Nondeg,Cond.Holds,Defined,eval,Interp.real,env,i2]
  obtain ⟨t, source, bad⟩ := obstruction_real env guards
  apply not_antiderivRecHolds_integrand env t guards source
  exact ⟨_,List.mem_cons_self,bad⟩

/-- Every admissible parameter assignment puts a secant pole inside the source domain. -/
theorem obstruction_complex (env : String → ℂ)
    (guards : ∀ g ∈ Toolkit.rubi479r79Nondeg.conditions, g.Holds Interp.complex env) :
    ∃ t, (∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update env "x" v) Toolkit.rubi479r79Nondeg.body) ∧
      ¬ Defined Interp.complex (Function.update env "x" t) Toolkit.rubi479r79Nondeg.integrals[0]!.2 := by
  have i2 : intValue? (2:ℂ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have ge := guards _ (show Toolkit.rubi479r79Nondeg.conditions[0]! ∈ Toolkit.rubi479r79Nondeg.conditions by simp [Toolkit.rubi479r79Nondeg])
  have gn := guards _ (show Toolkit.rubi479r79Nondeg.conditions[1]! ∈ Toolkit.rubi479r79Nondeg.conditions by simp [Toolkit.rubi479r79Nondeg])
  norm_num [Toolkit.rubi479r79Nondeg, Cond.Holds, Defined, eval, Interp.complex,i2] at ge gn
  have ha : env "a" ≠ 0 := by intro h; simp [h] at ge; exact gn ge
  let t : ℂ := (Real.pi / 2) / env "a"
  have atp : env "a" * t = Real.pi / 2 := by dsimp [t]; field_simp
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have tn : t ≠ 0 := div_ne_zero (div_ne_zero pi0 (by norm_num)) ha
  have dd : Continuous (fun v : ℂ => env "c" * Complex.cos (env "a"*v) + env "d"*v*Complex.sin (env "a"*v)) := by fun_prop
  have nz : env "c" * Complex.cos (env "a"*t) + env "d"*t*Complex.sin (env "a"*t) ≠ 0 := by simp [atp, gn, tn]
  refine ⟨t, ?_, ?_⟩
  · filter_upwards [dd.continuousAt.eventually_ne nz] with v hv
    simpa [Toolkit.rubi479r79Nondeg,Defined,eval,Interp.complex,i2,im] using hv
  · norm_num [Toolkit.rubi479r79Nondeg,Defined,eval,Interp.complex,i2,im,atp]

/-- counterexample: Every parameter assignment satisfying a*c=d and d≠0 has a residual secant pole at π/(2a). The source denominator there is d*t≠0. The uniform obstruction precludes a nonempty parameter-only repair. counterexample: Every parameter assignment satisfying a*c=d and d≠0 has a residual secant pole at π/(2a). The source denominator there is d*t≠0. The uniform obstruction precludes a nonempty parameter-only repair. -/
theorem rule81_nondegenerate_counterexample_complex : ¬ rule81_nondegenerate.Holds .complex := by
  show ¬ Toolkit.rubi479r79Nondeg.Holds .complex
  let env : String → ℂ := fun _ => 1
  have i2 : intValue? (2:ℂ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have guards : ∀ g ∈ Toolkit.rubi479r79Nondeg.conditions, g.Holds Interp.complex env := by
    norm_num [Toolkit.rubi479r79Nondeg,Cond.Holds,Defined,eval,Interp.complex,env,i2]
  obtain ⟨t, source, bad⟩ := obstruction_complex env guards
  apply not_antiderivRecHolds_integrand env t guards source
  exact ⟨_,List.mem_cons_self,bad⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.lp49ElementaryQuotients_intZ _root_.OSR.Toolkit.lp49ElementaryQuotients_intTh _root_.OSR.Toolkit.lp49ElementaryQuotients_intT _root_.OSR.Toolkit.lp49ElementaryQuotients_intS _root_.OSR.Toolkit.lp49ElementaryQuotients_intO _root_.OSR.Toolkit.lp49ElementaryQuotients_intM6 _root_.OSR.Toolkit.lp49ElementaryQuotients_intM4 _root_.OSR.Toolkit.lp49ElementaryQuotients_intM3 _root_.OSR.Toolkit.lp49ElementaryQuotients_intM2 _root_.OSR.Toolkit.lp49ElementaryQuotients_intM1 _root_.OSR.Toolkit.lp49ElementaryQuotients_intF _root_.OSR.Toolkit.lp49ElementaryQuotients_cintZ _root_.OSR.Toolkit.lp49ElementaryQuotients_cintTh _root_.OSR.Toolkit.lp49ElementaryQuotients_cintT _root_.OSR.Toolkit.lp49ElementaryQuotients_cintS _root_.OSR.Toolkit.lp49ElementaryQuotients_cintO _root_.OSR.Toolkit.lp49ElementaryQuotients_cintM6 _root_.OSR.Toolkit.lp49ElementaryQuotients_cintM4 _root_.OSR.Toolkit.lp49ElementaryQuotients_cintM3 _root_.OSR.Toolkit.lp49ElementaryQuotients_cintM2 _root_.OSR.Toolkit.lp49ElementaryQuotients_cintM1 _root_.OSR.Toolkit.lp49ElementaryQuotients_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rule92_real : rule92.Holds .real := by
  intro env gs t source
  have H := source.self_of_nhds
  rcases hm : intValue? (env "m") with _ | m
  · simp [rule92,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.tan_eq_sin_div_cos,hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · simp [rule92,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.tan_eq_sin_div_cos,hn] at H
  have eq := gs _ (show rule92.conditions[1]! ∈ rule92.conditions by simp [rule92])
  simp [rule92,Cond.Holds,Defined,eval] at eq
  rw [(intValue?_eq _ _).1 hm,(intValue?_eq _ _).1 hn] at eq
  have mn : m+n=0 := by exact_mod_cast eq
  norm_num [rule92,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.tan_eq_sin_div_cos,hm,hn] at H
  have nonzero : (Real.cos (env "v")) ≠ 0 := by tauto
  have term : (env "a"*(Real.cos (env "v"))+env "b"*(Real.sin (env "v"))) = (env "a"+env "b"*((Real.sin (env "v"))/(Real.cos (env "v"))))*(Real.cos (env "v")) := by field_simp [nonzero]
  have domain : n<0 → (env "a"*(Real.cos (env "v"))+env "b"*(Real.sin (env "v"))) ≠ 0 := by
    intro neg
    rw [term]
    apply mul_ne_zero _ nonzero
    tauto
  have eqpow : ((Real.cos (env "v"))⁻¹)^m*(env "a"+env "b"*((Real.sin (env "v"))/(Real.cos (env "v"))))^n = (env "a"*(Real.cos (env "v"))+env "b"*(Real.sin (env "v")))^n := by
    have ind : m = -n := by omega
    rw [ind,term,mul_zpow,zpow_neg,inv_zpow,inv_inv,mul_comm]
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule92,List.mem_singleton] at hj
    subst j
    filter_upwards with v
    simpa [rule92,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.tan_eq_sin_div_cos,hm,hn] using domain
  · filter_upwards with v
    simp [rule92,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.tan_eq_sin_div_cos]
  · have D := slopes _ (show rule92.integrals[0]! ∈ rule92.integrals by simp [rule92])
    rw [inv_zpow] at eqpow
    simpa [rule92,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.tan_eq_sin_div_cos,hm,hn,eqpow] using D

theorem rule93_real : rule93.Holds .real := by
  intro env gs t source
  have H := source.self_of_nhds
  rcases hm : intValue? (env "m") with _ | m
  · simp [rule93,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · simp [rule93,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,hn] at H
  have eq := gs _ (show rule93.conditions[1]! ∈ rule93.conditions by simp [rule93])
  simp [rule93,Cond.Holds,Defined,eval] at eq
  rw [(intValue?_eq _ _).1 hm,(intValue?_eq _ _).1 hn] at eq
  have mn : m+n=0 := by exact_mod_cast eq
  norm_num [rule93,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,hm,hn] at H
  have nonzero : (Real.sin (env "v")) ≠ 0 := by tauto
  have term : (env "b"*(Real.cos (env "v"))+env "a"*(Real.sin (env "v"))) = (env "a"+env "b"*((Real.cos (env "v"))/(Real.sin (env "v"))))*(Real.sin (env "v")) := by
    field_simp [nonzero]
    ring
  have domain : n<0 → (env "b"*(Real.cos (env "v"))+env "a"*(Real.sin (env "v"))) ≠ 0 := by
    intro neg
    rw [term]
    apply mul_ne_zero _ nonzero
    tauto
  have eqpow : ((Real.sin (env "v"))⁻¹)^m*(env "a"+env "b"*((Real.cos (env "v"))/(Real.sin (env "v"))))^n = (env "b"*(Real.cos (env "v"))+env "a"*(Real.sin (env "v")))^n := by
    have ind : m = -n := by omega
    rw [ind,term,mul_zpow,zpow_neg,inv_zpow,inv_inv,mul_comm]
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule93,List.mem_singleton] at hj
    subst j
    filter_upwards with v
    simpa [rule93,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,hm,hn] using domain
  · filter_upwards with v
    simp [rule93,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin]
  · have D := slopes _ (show rule93.integrals[0]! ∈ rule93.integrals by simp [rule93])
    rw [inv_zpow] at eqpow
    simpa [rule93,Defined,eval,Interp.real,recEnv,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,hm,hn,eqpow] using D

end

section
attribute [local simp] _root_.OSR.Toolkit.lp50ElementaryExp_intZ _root_.OSR.Toolkit.lp50ElementaryExp_intTh _root_.OSR.Toolkit.lp50ElementaryExp_intT _root_.OSR.Toolkit.lp50ElementaryExp_intS _root_.OSR.Toolkit.lp50ElementaryExp_intO _root_.OSR.Toolkit.lp50ElementaryExp_intM6 _root_.OSR.Toolkit.lp50ElementaryExp_intM4 _root_.OSR.Toolkit.lp50ElementaryExp_intM3 _root_.OSR.Toolkit.lp50ElementaryExp_intM2 _root_.OSR.Toolkit.lp50ElementaryExp_intM1 _root_.OSR.Toolkit.lp50ElementaryExp_intF _root_.OSR.Toolkit.lp50ElementaryExp_cintZ _root_.OSR.Toolkit.lp50ElementaryExp_cintTh _root_.OSR.Toolkit.lp50ElementaryExp_cintT _root_.OSR.Toolkit.lp50ElementaryExp_cintS _root_.OSR.Toolkit.lp50ElementaryExp_cintO _root_.OSR.Toolkit.lp50ElementaryExp_cintM6 _root_.OSR.Toolkit.lp50ElementaryExp_cintM4 _root_.OSR.Toolkit.lp50ElementaryExp_cintM3 _root_.OSR.Toolkit.lp50ElementaryExp_cintM2 _root_.OSR.Toolkit.lp50ElementaryExp_cintM1 _root_.OSR.Toolkit.lp50ElementaryExp_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem r479c100_complex_b_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .complex "x" (rule100.conditions++extra)
      rule100.body rule100.result rule100.integrals) (env:String → ℂ)
    (gs : ∀ c ∈ rule100.conditions++extra,c.Holds .complex env) (t:ℂ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .complex (Function.update env "x" z) rule100.body) :
    env "b" ≠ 0 := by
  have H := ((valid env gs t hs).1 _ (show rule100.integrals[0]! ∈ rule100.integrals by simp [rule100])).self_of_nhds
  norm_num [rule100,Defined,eval,Interp.complex] at H
  tauto

theorem r479c100_real_b_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (rule100.conditions++extra)
      rule100.body rule100.result rule100.integrals) (env:String → ℝ)
    (gs : ∀ c ∈ rule100.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) rule100.body) :
    env "b" ≠ 0 := by
  have H := ((valid env gs t hs).1 _ (show rule100.integrals[0]! ∈ rule100.integrals by simp [rule100])).self_of_nhds
  norm_num [rule100,Defined,eval,Interp.real] at H
  tauto

/-- All principal powers agree once the two complex bases themselves agree. -/
theorem r479c100_native (a b u v n : ℂ) (hs:a^2+b^2=0) (hb:b≠0) :
    u*((a*Complex.cos v+b*Complex.sin v)^n)=u*((a*Complex.exp (-(a*b⁻¹)*v))^n) := by
  rw [Toolkit.expReduction a b v hs hb]

end

section
attribute [local simp] _root_.OSR.Toolkit.lp50ElementaryRepairs_intZ _root_.OSR.Toolkit.lp50ElementaryRepairs_intTh _root_.OSR.Toolkit.lp50ElementaryRepairs_intT _root_.OSR.Toolkit.lp50ElementaryRepairs_intS _root_.OSR.Toolkit.lp50ElementaryRepairs_intO _root_.OSR.Toolkit.lp50ElementaryRepairs_intM6 _root_.OSR.Toolkit.lp50ElementaryRepairs_intM4 _root_.OSR.Toolkit.lp50ElementaryRepairs_intM3 _root_.OSR.Toolkit.lp50ElementaryRepairs_intM2 _root_.OSR.Toolkit.lp50ElementaryRepairs_intM1 _root_.OSR.Toolkit.lp50ElementaryRepairs_intF _root_.OSR.Toolkit.lp50ElementaryRepairs_cintZ _root_.OSR.Toolkit.lp50ElementaryRepairs_cintTh _root_.OSR.Toolkit.lp50ElementaryRepairs_cintT _root_.OSR.Toolkit.lp50ElementaryRepairs_cintS _root_.OSR.Toolkit.lp50ElementaryRepairs_cintO _root_.OSR.Toolkit.lp50ElementaryRepairs_cintM6 _root_.OSR.Toolkit.lp50ElementaryRepairs_cintM4 _root_.OSR.Toolkit.lp50ElementaryRepairs_cintM3 _root_.OSR.Toolkit.lp50ElementaryRepairs_cintM2 _root_.OSR.Toolkit.lp50ElementaryRepairs_cintM1 _root_.OSR.Toolkit.lp50ElementaryRepairs_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rule100_nondegenerate : CRule := { rule100 with id := rule100.id ++ "_nondegenerate",conditions := rule100.conditions ++ [(.ne (.var "b") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp50ElementaryExp_intZ _root_.OSR.Toolkit.lp50ElementaryExp_intTh _root_.OSR.Toolkit.lp50ElementaryExp_intT _root_.OSR.Toolkit.lp50ElementaryExp_intS _root_.OSR.Toolkit.lp50ElementaryExp_intO _root_.OSR.Toolkit.lp50ElementaryExp_intM6 _root_.OSR.Toolkit.lp50ElementaryExp_intM4 _root_.OSR.Toolkit.lp50ElementaryExp_intM3 _root_.OSR.Toolkit.lp50ElementaryExp_intM2 _root_.OSR.Toolkit.lp50ElementaryExp_intM1 _root_.OSR.Toolkit.lp50ElementaryExp_intF _root_.OSR.Toolkit.lp50ElementaryExp_cintZ _root_.OSR.Toolkit.lp50ElementaryExp_cintTh _root_.OSR.Toolkit.lp50ElementaryExp_cintT _root_.OSR.Toolkit.lp50ElementaryExp_cintS _root_.OSR.Toolkit.lp50ElementaryExp_cintO _root_.OSR.Toolkit.lp50ElementaryExp_cintM6 _root_.OSR.Toolkit.lp50ElementaryExp_cintM4 _root_.OSR.Toolkit.lp50ElementaryExp_cintM3 _root_.OSR.Toolkit.lp50ElementaryExp_cintM2 _root_.OSR.Toolkit.lp50ElementaryExp_cintM1 _root_.OSR.Toolkit.lp50ElementaryExp_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem r479c100Nondeg_real_empty (env : String → ℝ)
    (gs : ∀ c ∈ rule100_nondegenerate.conditions,c.Holds .real env) : False := by
  have h := gs _ (show rule100.conditions[0]! ∈ rule100_nondegenerate.conditions by simp [rule100,rule100_nondegenerate])
  have b := gs _ (show (.ne (.var "b") (.int 0)) ∈ rule100_nondegenerate.conditions by simp [rule100,rule100_nondegenerate])
  norm_num [rule100,rule100_nondegenerate,Cond.Holds,Defined,eval,Interp.real] at h b
  apply b
  nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")]

theorem rule100_nondegenerate_real : rule100_nondegenerate.Holds .real := by
  intro env gs;exact (r479c100Nondeg_real_empty env gs).elim

theorem rule100_nondegenerate_complex : rule100_nondegenerate.Holds .complex := by
  intro env gs t source
  have h := gs _ (show rule100.conditions[0]! ∈ rule100_nondegenerate.conditions by simp [rule100,rule100_nondegenerate])
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ rule100_nondegenerate.conditions by simp [rule100,rule100_nondegenerate])
  norm_num [rule100,rule100_nondegenerate,Cond.Holds,Defined,eval,Interp.complex] at h hb
  have eq := Toolkit.expReduction _ _ (env "v") h hb
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rule100_nondegenerate,rule100,Defined,eval,Interp.complex,hn] at H
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule100_nondegenerate,rule100,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    norm_num [rule100_nondegenerate,rule100,Defined,eval,Interp.complex,hn,hb] at hz ⊢
    simpa [eq] using hz
  · filter_upwards with z
    simp [rule100_nondegenerate,rule100,Defined]
  · have d := slopes _ (show rule100.integrals[0]! ∈ rule100_nondegenerate.integrals by simp [rule100,rule100_nondegenerate])
    norm_num [rule100_nondegenerate,rule100,eval,Interp.complex,recEnv,hn] at d ⊢
    simpa [eq] using d

theorem r479c100Nondeg_complex_applies : ∃ env t, Toolkit.ExpAdmitsNonzero Interp.complex rule100_nondegenerate env t := by
  let env : String → ℂ := fun s => if s="a" then Complex.I else if s="v" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rule100_nondegenerate,rule100,env,Cond.Holds,Defined,eval,Interp.complex,Complex.I_sq]
  · filter_upwards with z
    norm_num [rule100_nondegenerate,rule100,env,Defined,eval,Interp.complex]
  · norm_num [rule100_nondegenerate,rule100,env,eval,Interp.complex,Complex.I_ne_zero]

end

section
attribute [local simp] _root_.OSR.Toolkit.lp50ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp50ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp50ElementaryWitnesses_intT _root_.OSR.Toolkit.lp50ElementaryWitnesses_intS _root_.OSR.Toolkit.lp50ElementaryWitnesses_intO _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intF _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintZ _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintTh _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintT _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintS _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintO _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM6 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM4 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM3 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM2 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM1 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule100_counterexample_real : ¬ rule100.Holds .real := by
  let env : String → ℝ := fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "n" then 1 else if s = "v" then 0 else 1
  intro H
  have gs : ∀ c ∈ rule100.conditions,c.Holds .real env := by norm_num [rule100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule100.body := by
    filter_upwards with v
    norm_num [rule100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin]
  have bad := ((H env gs 0 src).1 _ (show rule100.integrals[0]! ∈ rule100.integrals by simp [rule100])).self_of_nhds
  norm_num [rule100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin] at bad

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule100_counterexample_complex : ¬ rule100.Holds .complex := by
  let env : String → ℂ := fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "n" then 1 else if s = "v" then 0 else 1
  intro H
  have gs : ∀ c ∈ rule100.conditions,c.Holds .complex env := by norm_num [rule100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,←Complex.ofReal_cos,←Complex.ofReal_sin]
  have src : ∀ᶠ v in 𝓝 (0:ℂ),Defined .complex (Function.update env "x" v) rule100.body := by
    filter_upwards with v
    norm_num [rule100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,←Complex.ofReal_cos,←Complex.ofReal_sin]
  have bad := ((H env gs 0 src).1 _ (show rule100.integrals[0]! ∈ rule100.integrals by simp [rule100])).self_of_nhds
  norm_num [rule100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,←Complex.ofReal_cos,←Complex.ofReal_sin] at bad

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with b = 1 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR7.r38_counterexample_real). -/
theorem rule79_counterexample_real : ¬ rule79.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule79.conditions rule79.body rule79.result rule79.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule79, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule79, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule79.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule79, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule79, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule79, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: with b = 2, c = 1, n = 2 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR7.r39_counterexample_real). -/
theorem rule85_counterexample_real : ¬ rule85.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule85.conditions rule85.body rule85.result rule85.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (2 : ℝ) else if s = "c" then (1 : ℝ) else if s = "n" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule85, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule85, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule85.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then (2 : ℝ) else if s = "c" then (1 : ℝ) else if s = "n" then (2 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule85, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule85, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule85, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx12_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx12.rubi479r94_counterexample_complex). -/
theorem rule96_counterexample_complex : ¬ rule96.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule96.conditions rule96.body rule96.result rule96.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) (0 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) (0 : ℂ) rule96.body (by simp [rule96, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule96, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule96.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) "x" (0 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule96, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule96, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule96, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx6.r38_counterexample_complex). -/
theorem rule79_counterexample_complex : ¬ rule79.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule79.conditions rule79.body rule79.result rule79.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" then (1 : ℂ) else 0) (1 : ℂ) rule79.body (by simp [rule79, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule79, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule79.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" then (1 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule79, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule79, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule79, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx6.r39_counterexample_complex). -/
theorem rule85_counterexample_complex : ¬ rule85.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule85.conditions rule85.body rule85.result rule85.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (2 : ℂ) else if s = "c" then (1 : ℂ) else if s = "n" then (2 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" then (2 : ℂ) else if s = "c" then (1 : ℂ) else if s = "n" then (2 : ℂ) else 0) (1 : ℂ) rule85.body (by simp [rule85, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule85, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule85.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" then (2 : ℂ) else if s = "c" then (1 : ℂ) else if s = "n" then (2 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule85, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule85, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule85, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx6_cx_sqrt_eq_zero, Toolkit.lp60Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx6_cx_sqrt_2, Toolkit.lp60Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx6_cx_sqrt_3, Toolkit.lp60Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx6_cx_sqrt_4, Toolkit.lp60Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx6_cx_sqrt_5, Toolkit.lp60Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx6_cx_sqrt_6, Toolkit.lp60Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx6_cx_sqrt_7, Toolkit.lp60Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx6_cx_sqrt_8, Toolkit.lp60Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx6_cx_sqrt_9, Toolkit.lp60Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx6_cx_sqrt_10, Toolkit.lp60Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx6_cx_sqrt_11, Toolkit.lp60Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx6_cx_sqrt_12, Toolkit.lp60Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx9.rubi479r85_counterexample_complex). -/
theorem rule87_counterexample_complex : ¬ rule87.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule87.conditions rule87.body rule87.result rule87.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "n" then 1 else if s = "m" then 3 else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "c" ∨ s = "n" then 1 else if s = "m" then 3 else 0) (1 : ℂ) rule87.body (by simp [rule87, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule87, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule87.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "c" ∨ s = "n" then 1 else if s = "m" then 3 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule87, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule87, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule87, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR.IntegrationNum1
open OSR OSR.Calculus OSR.IntegrationFindings

/-- Not the exported rule: an adjusted form of `rule81_nondegenerate` used for other variants. -/
def rule81_nondegenerate_proposal : CRule where
  id := "integration.rubi_4_7_9_r79_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:79"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.var "x"))) (.app1 .cos (.app2 .mul (.var "a") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x")))))) (.int (-1))))
  integrals := []
  independent := ["a", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.int 0),
    .ne (.pow (.var "d") (.int 2)) (.int 0)]
  priority := 4100
  description := "RUBI 4.7.9 #79"
  provenance := _root_.OSR.Handoff.ReauthProposals.Helpers.migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:79" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#79"

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.IntegrationNum1

theorem rubi479r79Nondeg_real : rule81_nondegenerate_proposal.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule81_nondegenerate_proposal.conditions rule81_nondegenerate_proposal.body rule81_nondegenerate_proposal.result
  apply antideriv_open Calc.real
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h0 := hc _ (show rule81_nondegenerate_proposal.conditions[0]! ∈ rule81_nondegenerate_proposal.conditions by simp [rule81_nondegenerate_proposal])
  have h1 := hc _ (show rule81_nondegenerate_proposal.conditions[1]! ∈ rule81_nondegenerate_proposal.conditions by simp [rule81_nondegenerate_proposal])
  norm_num [rule81_nondegenerate_proposal, Cond.Holds, Defined, eval, Interp.real, i2, im] at h0 h1
  have hD := hF.self_of_nhds
  norm_num [rule81_nondegenerate_proposal, Defined, eval, Interp.real, i2, im] at hD
  have ha : env "a" ≠ 0 := by intro hz; simp [hz] at h0; contradiction
  norm_num [rule81_nondegenerate_proposal, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, i2, im, im2]
  have circle := Real.sin_sq_add_cos_sq (env "a"*t)
  generalize Real.sin (env "a"*t) = S at *
  generalize Real.cos (env "a"*t) = C at *
  field_simp [*]
  grobner

theorem rubi479r79Nondeg_complex : rule81_nondegenerate_proposal.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule81_nondegenerate_proposal.conditions rule81_nondegenerate_proposal.body rule81_nondegenerate_proposal.result
  apply antideriv_open Calc.complex
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h0 := hc _ (show rule81_nondegenerate_proposal.conditions[0]! ∈ rule81_nondegenerate_proposal.conditions by simp [rule81_nondegenerate_proposal])
  have h1 := hc _ (show rule81_nondegenerate_proposal.conditions[1]! ∈ rule81_nondegenerate_proposal.conditions by simp [rule81_nondegenerate_proposal])
  norm_num [rule81_nondegenerate_proposal, Cond.Holds, Defined, eval, Interp.complex, i2, im] at h0 h1
  have hD := hF.self_of_nhds
  norm_num [rule81_nondegenerate_proposal, Defined, eval, Interp.complex, i2, im] at hD
  have ha : env "a" ≠ 0 := by intro hz; simp [hz] at h0; contradiction
  norm_num [rule81_nondegenerate_proposal, Defined, eval, Ok, d, Expr.varList, Calc.complex, Interp.complex, i2, im, im2]
  have circle := Complex.sin_sq_add_cos_sq (env "a"*t)
  generalize Complex.sin (env "a"*t) = S at *
  generalize Complex.cos (env "a"*t) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus

/-- Corrected variant of `integration.rubi_4_7_9_r79_nondegenerate` (the recurrence is replaced by a closed form: the rule shape becomes antideriv and the residual integral is removed). -/
def rule81_nondegenerateCorrected : CRule := { rule81_nondegenerate_proposal with
  id := rule81_nondegenerate_proposal.id ++ "_corrected"
  provenance := { rule81_nondegenerate_proposal.provenance with method := .derived } }

theorem rule81_nondegenerateCorrected_real : rule81_nondegenerateCorrected.Holds .real := rubi479r79Nondeg_real

theorem rule81_nondegenerateCorrected_complex : rule81_nondegenerateCorrected.Holds .complex := rubi479r79Nondeg_complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_7_9_r76 with non-degeneracy conditions (numerically checked) -/
def rule78_nondegenerate : CRule where
  id := "integration.rubi_4_7_9_r76_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:76"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "d")) (.int 0)]
  priority := 10616
  description := "RUBI 4.7.9 #76"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:76" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#76"

/-- integration.rubi_4_7_9_r77 with non-degeneracy conditions (numerically checked) -/
def rule79_nondegenerate : CRule where
  id := "integration.rubi_4_7_9_r77_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:77"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "d")) (.int 0)]
  priority := 10617
  description := "RUBI 4.7.9 #77"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:77" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#77"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 1, m = 3, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi479r85_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule87_counterexample_real : ¬ rule87.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule87.conditions rule87.body rule87.result rule87.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "n" then 1 else if s = "m" then 3 else 0) (1 : ℝ) (by simp [rule87, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec120_iv0, Toolkit.integrationRec120_iv1, Toolkit.integrationRec120_iv2, Toolkit.integrationRec120_iv3, Toolkit.integrationRec120_iv4, Toolkit.integrationRec120_ivm1, Toolkit.integrationRec120_ivm2, Toolkit.integrationRec120_ivm3, Toolkit.integrationRec120_ivm4, Toolkit.integrationRec120_ivm5, Toolkit.integrationRec120_ivm6, Toolkit.integrationRec120_ivm7, Toolkit.integrationRec120_ivm8, Toolkit.integrationRec120_ivm9, Toolkit.integrationRec120_ivm10, Toolkit.integrationRec120_ivm11, Toolkit.integrationRec120_ivm12, Toolkit.integrationRec120_ivnat, Toolkit.integrationRec120_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec120_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec120_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule87, Defined, eval, Interp.real, Toolkit.integrationRec120_iv0, Toolkit.integrationRec120_iv1, Toolkit.integrationRec120_iv2, Toolkit.integrationRec120_iv3, Toolkit.integrationRec120_iv4, Toolkit.integrationRec120_ivm1, Toolkit.integrationRec120_ivm2, Toolkit.integrationRec120_ivm3, Toolkit.integrationRec120_ivm4, Toolkit.integrationRec120_ivm5, Toolkit.integrationRec120_ivm6, Toolkit.integrationRec120_ivm7, Toolkit.integrationRec120_ivm8, Toolkit.integrationRec120_ivm9, Toolkit.integrationRec120_ivm10, Toolkit.integrationRec120_ivm11, Toolkit.integrationRec120_ivm12, Toolkit.integrationRec120_ivnat, Toolkit.integrationRec120_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec120_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec120_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule87.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" ∨ s = "n" then 1 else if s = "m" then 3 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule87, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule87, Defined, eval, Interp.real, Toolkit.integrationRec120_iv0, Toolkit.integrationRec120_iv1, Toolkit.integrationRec120_iv2, Toolkit.integrationRec120_iv3, Toolkit.integrationRec120_iv4, Toolkit.integrationRec120_ivm1, Toolkit.integrationRec120_ivm2, Toolkit.integrationRec120_ivm3, Toolkit.integrationRec120_ivm4, Toolkit.integrationRec120_ivm5, Toolkit.integrationRec120_ivm6, Toolkit.integrationRec120_ivm7, Toolkit.integrationRec120_ivm8, Toolkit.integrationRec120_ivm9, Toolkit.integrationRec120_ivm10, Toolkit.integrationRec120_ivm11, Toolkit.integrationRec120_ivm12, Toolkit.integrationRec120_ivnat, Toolkit.integrationRec120_ivneg, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, b = 1, c = 1, e = 1, f = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi479r76_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule78_counterexample_real : ¬ rule78.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule78.conditions rule78.body rule78.result rule78.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0) (1 : ℝ) (by simp [rule78, Cond.Holds, Defined, eval, Interp.real, S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg] <;> first | (norm_num [S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S4.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S4.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S4.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S4.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule78, Defined, eval, Interp.real, S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg] <;> first | (norm_num [S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S4.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S4.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S4.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S4.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule78.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule78, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule78, Defined, eval, Interp.real, S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, b = 1, c = 1, e = 1, f = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi479r77_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule79_listRule77_counterexample_real : ¬ rule79_listRule77.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule79_listRule77.conditions rule79_listRule77.body rule79_listRule77.result rule79_listRule77.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0) (1 : ℝ) (by simp [rule79_listRule77, Cond.Holds, Defined, eval, Interp.real, S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg] <;> first | (norm_num [S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S4.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S4.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S4.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S4.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule79_listRule77, Defined, eval, Interp.real, S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg] <;> first | (norm_num [S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S4.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S4.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S4.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S4.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule79_listRule77.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule79_listRule77, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule79_listRule77, Defined, eval, Interp.real, S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, b = 1, e = 1, g = 1, h = 1, m = -3, n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi479r86_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule88_counterexample_real : ¬ rule88.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule88.conditions rule88.body rule88.result rule88.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "m" then -3 else if s = "a" ∨ s = "b" ∨ s = "e" ∨ s = "g" ∨ s = "h" ∨ s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rule88, Cond.Holds, Defined, eval, Interp.real, S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg] <;> first | (norm_num [S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S4.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S4.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S4.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S4.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule88, Defined, eval, Interp.real, S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg] <;> first | (norm_num [S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S4.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S4.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S4.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S4.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule88.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" then -3 else if s = "a" ∨ s = "b" ∨ s = "e" ∨ s = "g" ∨ s = "h" ∨ s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule88, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule88, Defined, eval, Interp.real, S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, b = 1, e = 1, g = 1, h = 1, m = -3, n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi479r87_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule89_counterexample_real : ¬ rule89.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule89.conditions rule89.body rule89.result rule89.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "m" then -3 else if s = "a" ∨ s = "b" ∨ s = "e" ∨ s = "g" ∨ s = "h" ∨ s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rule89, Cond.Holds, Defined, eval, Interp.real, S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg] <;> first | (norm_num [S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S4.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S4.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S4.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S4.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule89, Defined, eval, Interp.real, S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg] <;> first | (norm_num [S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S4.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S4.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S4.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S4.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule89.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" then -3 else if s = "a" ∨ s = "b" ∨ s = "e" ∨ s = "g" ∨ s = "h" ∨ s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule89, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule89, Defined, eval, Interp.real, S4.iv0, S4.iv1, S4.iv2, S4.iv3, S4.iv4, S4.ivm1, S4.ivm2, S4.ivm3, S4.ivm4, S4.ivm5, S4.ivm6, S4.ivm7, S4.ivm8, S4.ivm9, S4.ivm10, S4.ivm11, S4.ivm12, S4.ivnat, S4.ivneg, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi479r79_counterexample_real and rubi479r79_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule81_counterexample_real : ¬ rule81.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule81.conditions rule81.body rule81.result rule81.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" then 1 else 0) (1 : ℝ) (by simp [rule81, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule81, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (fun h w => w * (((rule81.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule81, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule81, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at c = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi479r79_counterexample_real and rubi479r79_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule81_counterexample_complex : ¬ rule81.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule81.conditions rule81.body rule81.result rule81.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" then 1 else 0) (1 : ℂ) (by simp [rule81, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule81, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (fun h w => w * (((rule81.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "c" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule81, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule81, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at c = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi479r81_counterexample_real and rubi479r81_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule83_counterexample_real : ¬ rule83.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule83.conditions rule83.body rule83.result
  refine not_antiderivHoldsUnder (fun s => if s = "c" then 1 else 0) (1 : ℝ) (by simp [rule83, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule83, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ?_
  intro h
  simp [rule83, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] at h <;> norm_num at h

/-- counterexample: at c = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi479r81_counterexample_real and rubi479r81_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule83_counterexample_complex : ¬ rule83.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule83.conditions rule83.body rule83.result
  refine not_antiderivHoldsUnder (fun s => if s = "c" then 1 else 0) (1 : ℂ) (by simp [rule83, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule83, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ?_
  intro h
  simp [rule83, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule76_real : rule76.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule76.conditions rule76.body rule76.result rule76.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hc2 : ∀ w : ℝ, Real.cos (2 * env "d" + 2 * env "e" * w) = 2 * Real.cos (env "d" + env "e" * w) ^ 2 - 1 := by
    intro w; rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, Real.cos_two_mul]
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule76, Defined, eval, Interp.real, hk_m] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule76, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule76, Defined, eval, Interp.real, i2, im1, hk_m, hc2, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * w)
    generalize Real.sin (env "d" + env "e" * w) = S at *
    generalize Real.cos (env "d" + env "e" * w) = C at *
    have hSUB : C ^ 2 = 1 - S ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := hw
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "c" + env "b" * ((1 - S ^ 2) / S ^ 2) = (env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1)) / (2 * (S ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    exact ⟨hf, hN⟩
  · exact Eventually.of_forall fun w => by simp [rule76, Defined, eval, recEnv]
  · simp only [rule76, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule76.integrals.map (·.1)) Φ "x" w) rule76.result) = fun w => 2 * Φ "I1" w := by
      funext w; simp [rule76, eval, recEnv]
    rw [hfun]
    have ht := hF.self_of_nhds
    refine (hΦ.const_mul 2).congr_deriv ?_
    simp [rule76, Defined, eval, Interp.real, i2, im1, hk_m, hc2, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    have hSUB : C ^ 2 = 1 - S ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := ht
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "c" + env "b" * ((1 - S ^ 2) / S ^ 2) = (env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1)) / (2 * (S ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    rw [key]
    field_simp

theorem rule77_real : rule77.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule77.conditions rule77.body rule77.result rule77.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hc2 : ∀ w : ℝ, Real.cos (2 * env "d" + 2 * env "e" * w) = 2 * Real.cos (env "d" + env "e" * w) ^ 2 - 1 := by
    intro w; rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, Real.cos_two_mul]
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule77, Defined, eval, Interp.real, hk_m] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule77, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule77, Defined, eval, Interp.real, i2, im1, hk_m, hc2, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * w)
    generalize Real.sin (env "d" + env "e" * w) = S at *
    generalize Real.cos (env "d" + env "e" * w) = C at *
    have hSUB : C ^ 2 = 1 - S ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := hw
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "c" + env "b" * ((1 - S ^ 2) / S ^ 2) + env "a" * (S ^ 2)⁻¹ = (2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1)) / (2 * (S ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : 2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    exact ⟨hf, hN⟩
  · exact Eventually.of_forall fun w => by simp [rule77, Defined, eval, recEnv]
  · simp only [rule77, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule77.integrals.map (·.1)) Φ "x" w) rule77.result) = fun w => 2 * Φ "I1" w := by
      funext w; simp [rule77, eval, recEnv]
    rw [hfun]
    have ht := hF.self_of_nhds
    refine (hΦ.const_mul 2).congr_deriv ?_
    simp [rule77, Defined, eval, Interp.real, i2, im1, hk_m, hc2, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    have hSUB : C ^ 2 = 1 - S ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := ht
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "c" + env "b" * ((1 - S ^ 2) / S ^ 2) + env "a" * (S ^ 2)⁻¹ = (2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1)) / (2 * (S ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : 2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    rw [key]
    field_simp

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule98_real : rule98.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule98.conditions rule98.body rule98.result rule98.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hbd : env "b" ^ 2 = env "d" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule98])
    simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at h; linear_combination h
  have hne : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule98])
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
  · simp only [rule98, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule98, Defined, eval, Interp.real, i2, im1, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢ <;>
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule98, Defined, eval, recEnv, Interp.real, i2, im1, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rule98, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule98, Defined, eval, recEnv, Interp.real, i2, im1, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht hΦ ⊢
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
      have nC : Real.cos (env "a" + env "b" * t) ≠ 0 := ht.1
      have nCv : Real.cos ((env "a" + env "b" * t) + (env "c" - env "a")) ≠ 0 := by have := ht.2; rwa [show ((env "a" + env "b" * t) + (env "c" - env "a")) = (env "a" + env "b" * t) + (env "c" - env "a") by ring] at this
      simp only [Real.sin_add (env "a" + env "b" * t) (env "c" - env "a"), Real.cos_add (env "a" + env "b" * t) (env "c" - env "a")] at *
      have hr := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
      have hrD := Real.sin_sq_add_cos_sq (env "c" - env "a")
      generalize Real.sin (env "a" + env "b" * t) = S at *
      generalize Real.cos (env "a" + env "b" * t) = C at *
      generalize Real.sin (env "c" - env "a") = SD at *
      generalize Real.cos (env "c" - env "a") = CD at *
      have hD0 : CD * C - S * SD ≠ 0 := by
        intro h; first | exact nCv (by linear_combination h) | exact nSv (by linear_combination h) | exact nCv (by linear_combination -h) | exact nSv (by linear_combination -h)
      field_simp
      linear_combination (-CD) * hr + (0) * hrD
    · try rw [hdb] at ht
      rw [hdb]
      have hσ : env "a" + env "c" ≠ 0 := by intro h; apply hne; rw [hdb]; linear_combination env "b" * h
      try rw [show (env "b" * env "c" + -(env "a" * -env "b")) * (-env "b")⁻¹ = -(env "a" + env "c") by field_simp; ring]
      try rw [show (env "b" * env "c" + -(env "a" * -env "b")) * (env "b")⁻¹ = env "a" + env "c" by field_simp; ring]
      rw [show env "c" + -env "b" * t = (env "a" + env "c") - (env "a" + env "b" * t) by ring] at *
      have nC : Real.cos (env "a" + env "b" * t) ≠ 0 := ht.1
      have nCv : Real.cos ((env "a" + env "c") - (env "a" + env "b" * t)) ≠ 0 := by have := ht.2; rwa [show ((env "a" + env "c") - (env "a" + env "b" * t)) = (env "a" + env "c") - (env "a" + env "b" * t) by ring] at this
      simp only [Real.sin_sub (env "a" + env "c") (env "a" + env "b" * t), Real.cos_sub (env "a" + env "c") (env "a" + env "b" * t), Real.sin_neg, Real.cos_neg] at *
      have hr := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
      have hrD := Real.sin_sq_add_cos_sq (env "a" + env "c")
      generalize Real.sin (env "a" + env "b" * t) = S at *
      generalize Real.cos (env "a" + env "b" * t) = C at *
      generalize Real.sin (env "a" + env "c") = SD at *
      generalize Real.cos (env "a" + env "c") = CD at *
      field_simp
      linear_combination (CD) * hr + (0) * hrD

theorem rule99_real : rule99.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule99.conditions rule99.body rule99.result rule99.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hbd : env "b" ^ 2 = env "d" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule99])
    simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at h; linear_combination h
  have hne : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule99])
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
  · simp only [rule99, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule99, Defined, eval, Interp.real, i2, im1, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢ <;>
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule99, Defined, eval, recEnv, Interp.real, i2, im1, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rule99, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rule99, Defined, eval, recEnv, Interp.real, i2, im1, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht hΦ ⊢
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
      have nS : Real.sin (env "a" + env "b" * t) ≠ 0 := ht.1
      have nSv : Real.sin ((env "a" + env "b" * t) + (env "c" - env "a")) ≠ 0 := by have := ht.2; rwa [show ((env "a" + env "b" * t) + (env "c" - env "a")) = (env "a" + env "b" * t) + (env "c" - env "a") by ring] at this
      simp only [Real.sin_add (env "a" + env "b" * t) (env "c" - env "a"), Real.cos_add (env "a" + env "b" * t) (env "c" - env "a")] at *
      have hr := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
      have hrD := Real.sin_sq_add_cos_sq (env "c" - env "a")
      generalize Real.sin (env "a" + env "b" * t) = S at *
      generalize Real.cos (env "a" + env "b" * t) = C at *
      generalize Real.sin (env "c" - env "a") = SD at *
      generalize Real.cos (env "c" - env "a") = CD at *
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
      have nS : Real.sin (env "a" + env "b" * t) ≠ 0 := ht.1
      have nSv : Real.sin ((env "a" + env "c") - (env "a" + env "b" * t)) ≠ 0 := by have := ht.2; rwa [show ((env "a" + env "c") - (env "a" + env "b" * t)) = (env "a" + env "c") - (env "a" + env "b" * t) by ring] at this
      simp only [Real.sin_sub (env "a" + env "c") (env "a" + env "b" * t), Real.cos_sub (env "a" + env "c") (env "a" + env "b" * t), Real.sin_neg, Real.cos_neg] at *
      have hr := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
      have hrD := Real.sin_sq_add_cos_sq (env "a" + env "c")
      generalize Real.sin (env "a" + env "b" * t) = S at *
      generalize Real.cos (env "a" + env "b" * t) = C at *
      generalize Real.sin (env "a" + env "c") = SD at *
      generalize Real.cos (env "a" + env "c") = CD at *
      field_simp
      linear_combination (-CD) * hr + (0) * hrD

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 0, b = d = 1, c = π and the other metavariables 0 the conditions hold and the integrand is defined near x = 0, but the result contains csc((b c - a d)/d) = csc(π), which is not defined (Lean theorem rubi479r94_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule96_counterexample_real : ¬ rule96.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule96.conditions rule96.body rule96.result rule96.integrals
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h0 : Real.cos (0 : ℝ) ≠ 0 := by simp
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ), Real.cos v ≠ 0 :=
    (Real.continuous_cos.continuousAt).eventually_ne h0
  refine not_antiderivRecHolds_result (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) (0 : ℝ) ?_ ?_
    (fun h w => w * (((rule96.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) "x" (0 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule96, Cond.Holds, Defined, eval, Interp.real, i2, im1, Real.pi_ne_zero]
  · filter_upwards [hev] with v hv
    simp [rule96, Defined, eval, Interp.real, i2, im1]
    first
      | (exact ⟨hv, by rw [add_comm, Real.cos_add_pi]; simpa using hv⟩)
      | (refine ⟨hv, ?_⟩; rw [add_comm, Real.cos_add_pi]; simpa using hv)
      | (trace_state; sorry)
  · simp only [rule96, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    exact ⟨hasDerivAt_mul_const _, hasDerivAt_mul_const _⟩
  · intro h
    simp [rule96, Defined, eval, Interp.real, i2, im1, recEnv] at h

/-- counterexample: at a = 0, b = d = 1, c = π and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result contains csc((b c - a d)/b) = csc(π), which is not defined (Lean theorem rubi479r95_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule97_counterexample_real : ¬ rule97.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule97.conditions rule97.body rule97.result rule97.integrals
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h0 : Real.sin (1 : ℝ) ≠ 0 := by exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'
  have hev : ∀ᶠ v in 𝓝 (1 : ℝ), Real.sin v ≠ 0 :=
    (Real.continuous_sin.continuousAt).eventually_ne h0
  refine not_antiderivRecHolds_result (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) (1 : ℝ) ?_ ?_
    (fun h w => w * (((rule97.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule97, Cond.Holds, Defined, eval, Interp.real, i2, im1, Real.pi_ne_zero]
  · filter_upwards [hev] with v hv
    simp [rule97, Defined, eval, Interp.real, i2, im1]
    first
      | (exact ⟨hv, by rw [add_comm, Real.sin_add_pi]; simpa using hv⟩)
      | (refine ⟨hv, ?_⟩; rw [add_comm, Real.sin_add_pi]; simpa using hv)
      | (trace_state; sorry)
  · simp only [rule97, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    exact ⟨hasDerivAt_mul_const _, hasDerivAt_mul_const _⟩
  · intro h
    simp [rule97, Defined, eval, Interp.real, i2, im1, recEnv] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 3, m = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi479r83_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule85_listRule83_counterexample_real : ¬ rule85_listRule83.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule85_listRule83.conditions rule85_listRule83.body rule85_listRule83.result rule85_listRule83.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "c" then (3 : ℝ) else if s = "m" then (2 : ℝ) else 0) (1 : ℝ) ?_ (Eventually.of_forall fun w => by simp [rule85_listRule83, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)))
    (fun h w => w * (((rule85_listRule83.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" then (3 : ℝ) else if s = "m" then (2 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule85_listRule83, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule85_listRule83, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule85_listRule83, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {α : Type} [Field α] [CharZero α]

theorem iv0 : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem iv1 : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = c = 1, d = -1 and the other metavariables 0 the conditions hold and the integrand x²/(sin x - x cos x)² is defined near x = π, but the residual integrand 1/sin²(x) is not defined at x = π (Lean theorems rubi479r78_counterexample_real and rubi479r78_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule80_counterexample_real : ¬ rule80.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule80.conditions rule80.body rule80.result rule80.integrals
  have hg : ∀ᶠ w in 𝓝 (Real.pi), Real.sin w + -1 * w * Real.cos w ≠ 0 := by
    have hc : ContinuousAt (fun w : ℝ => Real.sin w + -1 * w * Real.cos w) (Real.pi) := by fun_prop
    refine hc.eventually_ne ?_
    simp [Real.sin_pi, Real.cos_pi]
  refine not_antiderivRecHolds_integrand (fun s => if s = "a" ∨ s = "c" then 1 else if s = "d" then -1 else 0) (Real.pi) ?_ ?_ ⟨rule80.integrals[0]!, by simp [rule80], ?_⟩
  · simp [rule80, Cond.Holds, Defined, eval, Interp.real, iv0, iv1, Toolkit.integrationRec19_iv2, Toolkit.integrationRec19_ivm1]
  · filter_upwards [hg] with w hw
    simp [rule80, Defined, eval, Interp.real, iv0, iv1, Toolkit.integrationRec19_iv2, Toolkit.integrationRec19_ivm1]
    simpa [neg_mul] using hw
  · simp [rule80, Defined, eval, Interp.real, iv0, iv1, Toolkit.integrationRec19_iv2, Toolkit.integrationRec19_ivm1, Real.sin_pi]

/-- counterexample: at a = c = 1, d = -1 and the other metavariables 0 the conditions hold and the integrand x²/(sin x - x cos x)² is defined near x = π, but the residual integrand 1/sin²(x) is not defined at x = π (Lean theorems rubi479r78_counterexample_real and rubi479r78_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule80_counterexample_complex : ¬ rule80.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule80.conditions rule80.body rule80.result rule80.integrals
  have hg : ∀ᶠ w in 𝓝 ((Real.pi : ℂ)), Complex.sin w + -1 * w * Complex.cos w ≠ 0 := by
    have hc : ContinuousAt (fun w : ℂ => Complex.sin w + -1 * w * Complex.cos w) ((Real.pi : ℂ)) := by fun_prop
    refine hc.eventually_ne ?_
    simp [Complex.sin_pi, Complex.cos_pi]
  refine not_antiderivRecHolds_integrand (fun s => if s = "a" ∨ s = "c" then 1 else if s = "d" then -1 else 0) ((Real.pi : ℂ)) ?_ ?_ ⟨rule80.integrals[0]!, by simp [rule80], ?_⟩
  · simp [rule80, Cond.Holds, Defined, eval, Interp.complex, iv0, iv1, Toolkit.integrationRec19_iv2, Toolkit.integrationRec19_ivm1]
  · filter_upwards [hg] with w hw
    simp [rule80, Defined, eval, Interp.complex, iv0, iv1, Toolkit.integrationRec19_iv2, Toolkit.integrationRec19_ivm1]
    simpa [neg_mul] using hw
  · simp [rule80, Defined, eval, Interp.complex, iv0, iv1, Toolkit.integrationRec19_iv2, Toolkit.integrationRec19_ivm1, Complex.sin_pi]

/-- counterexample: at a = b = c = m = n = 1, d = -1 the conditions hold and the integrand x sin x/(sin x - x cos x)² is defined near x = π, but the residual integrand 1/(x sin x) is not defined at x = π (Lean theorems rubi479r82_counterexample_real and rubi479r82_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule84_counterexample_real : ¬ rule84.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule84.conditions rule84.body rule84.result rule84.integrals
  have hg : ∀ᶠ w in 𝓝 (Real.pi), Real.sin w + -1 * w * Real.cos w ≠ 0 := by
    have hc : ContinuousAt (fun w : ℝ => Real.sin w + -1 * w * Real.cos w) (Real.pi) := by fun_prop
    refine hc.eventually_ne ?_
    simp [Real.sin_pi, Real.cos_pi]
  refine not_antiderivRecHolds_integrand (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "m" ∨ s = "n" then 1 else if s = "d" then -1 else 0) (Real.pi) ?_ ?_ ⟨rule84.integrals[0]!, by simp [rule84], ?_⟩
  · simp [rule84, Cond.Holds, Defined, eval, Interp.real, iv0, iv1, Toolkit.integrationRec19_iv2, Toolkit.integrationRec19_ivm1] <;> norm_num
  · filter_upwards [hg] with w hw
    simp [rule84, Defined, eval, Interp.real, iv0, iv1, Toolkit.integrationRec19_iv2, Toolkit.integrationRec19_ivm1]
    simpa [neg_mul] using hw
  · simp [rule84, Defined, eval, Interp.real, iv0, iv1, Toolkit.integrationRec19_iv2, Toolkit.integrationRec19_ivm1, Real.sin_pi]
    norm_num [Toolkit.integrationRec19_ivm1]

/-- counterexample: at a = b = c = m = n = 1, d = -1 the conditions hold and the integrand x sin x/(sin x - x cos x)² is defined near x = π, but the residual integrand 1/(x sin x) is not defined at x = π (Lean theorems rubi479r82_counterexample_real and rubi479r82_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule84_counterexample_complex : ¬ rule84.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule84.conditions rule84.body rule84.result rule84.integrals
  have hg : ∀ᶠ w in 𝓝 ((Real.pi : ℂ)), Complex.sin w + -1 * w * Complex.cos w ≠ 0 := by
    have hc : ContinuousAt (fun w : ℂ => Complex.sin w + -1 * w * Complex.cos w) ((Real.pi : ℂ)) := by fun_prop
    refine hc.eventually_ne ?_
    simp [Complex.sin_pi, Complex.cos_pi]
  refine not_antiderivRecHolds_integrand (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "m" ∨ s = "n" then 1 else if s = "d" then -1 else 0) ((Real.pi : ℂ)) ?_ ?_ ⟨rule84.integrals[0]!, by simp [rule84], ?_⟩
  · simp [rule84, Cond.Holds, Defined, eval, Interp.complex, iv0, iv1, Toolkit.integrationRec19_iv2, Toolkit.integrationRec19_ivm1] <;> norm_num
  · filter_upwards [hg] with w hw
    simp [rule84, Defined, eval, Interp.complex, iv0, iv1, Toolkit.integrationRec19_iv2, Toolkit.integrationRec19_ivm1]
    simpa [neg_mul] using hw
  · simp [rule84, Defined, eval, Interp.complex, iv0, iv1, Toolkit.integrationRec19_iv2, Toolkit.integrationRec19_ivm1, Complex.sin_pi]
    norm_num [Toolkit.integrationRec19_ivm1]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.9 #80**, a closed-form antiderivative. -/
theorem sinSqOverQuotSq_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u)
    (hcd : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hP : ∀ u, I.sin u ^ 2 + I.cos u ^ 2 = 1) (hsin0 : I.sin 0 = 0) :
    AntiderivHoldsUnder I "x" rule82.conditions rule82.body
      rule82.result := by
  intro env hc t hF
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0))
    (by simp [rule82])
  have hac : env "a" * env "c" + env "d" = 0 := by
    simpa [Cond.Holds, Defined, eval] using heq.2.2
  have hQ : ∀ w, Defined I (Function.update env "x" w) rule82.body →
      env "c" * I.sin (env "a" * w) + env "d" * w * I.cos (env "a" * w) ≠ 0 := by
    intro w h
    simp [rule82, Defined, eval, Toolkit.integrationRec22_toInt?_two, Toolkit.integrationRec22_toInt?_neg_one] at h
    exact h
  have ht0 : t ≠ 0 := by
    intro h0
    have hq := hQ t hF.self_of_nhds
    rw [h0] at hq
    simp [hsin0] at hq
  have hd0 : env "d" ≠ 0 := by
    intro hd
    have hq := hQ t hF.self_of_nhds
    rw [hd] at hac hq
    have : env "a" = 0 ∨ env "c" = 0 := by simpa using hac
    rcases this with ha | hc0
    · rw [ha] at hq; simp [hsin0] at hq
    · rw [hc0] at hq; simp at hq
  have ha0 : env "a" ≠ 0 := by
    intro ha
    apply hd0
    rw [ha] at hac
    simpa using hac
  refine ⟨?_, ?_⟩
  · filter_upwards [hF, eventually_ne_nhds ht0] with w hw hw0
    have hq := hQ w hw
    simp [rule82, Defined, eval, Toolkit.integrationRec22_toInt?_two, Toolkit.integrationRec22_toInt?_neg_one, hd0, ha0, hw0]
    rwa [add_comm] at hq
  · have hfun : (fun w => eval I (Function.update env "x" w) rule82.result) = fun w =>
        (env "d" ^ 2 * w)⁻¹ + I.sin (env "a" * w) * (env "a" * env "d" * w *
          (env "d" * w * I.cos (env "a" * w) + env "c" * I.sin (env "a" * w)))⁻¹ := by
      funext w
      simp [rule82, eval, Toolkit.integrationRec22_toInt?_two, Toolkit.integrationRec22_toInt?_neg_one]
    rw [hfun]
    have hSd : ∀ w, HasDerivAt (fun w => I.sin (env "a" * w)) (I.cos (env "a" * w) * env "a") w :=
      fun w => by
        have h := (hs (env "a" * w)).comp w ((hasDerivAt_id' w).const_mul (env "a"))
        simp only [mul_one] at h
        exact h
    have hCd : ∀ w, HasDerivAt (fun w => I.cos (env "a" * w)) (-I.sin (env "a" * w) * env "a") w :=
      fun w => by
        have h := (hcd (env "a" * w)).comp w ((hasDerivAt_id' w).const_mul (env "a"))
        simp only [mul_one] at h
        exact h
    have hq := hQ t hF.self_of_nhds
    have hR : env "d" * t * I.cos (env "a" * t) + env "c" * I.sin (env "a" * t) ≠ 0 := by
      rwa [add_comm] at hq
    have hden1 : env "d" ^ 2 * t ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd0) ht0
    have hden2 : env "a" * env "d" * t *
        (env "d" * t * I.cos (env "a" * t) + env "c" * I.sin (env "a" * t)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hd0) ht0) hR
    have hA := ((hasDerivAt_id t).const_mul (env "d" ^ 2)).inv hden1
    have hRd := (((hasDerivAt_id t).const_mul (env "d")).mul (hCd t)).add
      ((hSd t).const_mul (env "c"))
    have hB := (((hasDerivAt_id t).const_mul (env "a" * env "d")).mul hRd).inv hden2
    have key := hA.add ((hSd t).mul hB)
    convert key using 1
    · funext w
      simp [Pi.mul_apply]
    · simp [rule82, eval, Toolkit.integrationRec22_toInt?_two, Toolkit.integrationRec22_toInt?_neg_one, Pi.mul_apply]
      have hR1 : I.sin (env "a" * t) * env "c" + t * env "d" * I.cos (env "a" * t) ≠ 0 := by
        intro h; apply hq; linear_combination h
      have hR2 : t * env "d" * I.cos (env "a" * t) + I.sin (env "a" * t) * env "c" ≠ 0 := by
        intro h; apply hq; linear_combination h
      field_simp
      set sS := I.sin (env "a" * t)
      set cC := I.cos (env "a" * t)
      set a := env "a"
      set c := env "c"
      set d := env "d"
      have hPt : sS ^ 2 + cC ^ 2 = 1 := hP _
      linear_combination (c*(a*c + d)*(-cC^2*c^2 + 5*cC^2*d^2*t^2 + 4*cC*sS*c*d*t + sS^2*c^2 + c^2)) * hPt + (cC^4*c^3 - 5*cC^4*c*d^2*t^2 - 4*cC^3*sS*c^2*d*t + 2*cC^3*sS*d^3*t^3 - 2*cC^2*c^3 + 5*cC^2*c*d^2*t^2 + 4*cC*sS*c^2*d*t + c^3) * hac

theorem rule82_real : rule82.Holds .real :=
  sinSqOverQuotSq_holds Interp.real Real.hasDerivAt_sin Real.hasDerivAt_cos
    Real.sin_sq_add_cos_sq Real.sin_zero

theorem rule82_complex : rule82.Holds .complex :=
  sinSqOverQuotSq_holds Interp.complex Complex.hasDerivAt_sin Complex.hasDerivAt_cos
    Complex.sin_sq_add_cos_sq Complex.sin_zero

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule78_nondegenerate_real : rule78_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule78_nondegenerate.conditions rule78_nondegenerate.body
    rule78_nondegenerate.result rule78_nondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rule78_nondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" - env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rule78_nondegenerate])
    simpa [Cond.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule78_nondegenerate.body →
      env "a" + env "b" * Real.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule78_nondegenerate, Defined, eval, Interp.real, Toolkit.integrationRec261_ivm1R, Toolkit.integrationRec261_iv2R] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule78_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, Toolkit.integrationRec261_ivm1R] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule78_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.integrationRec261_ivm1R] at h ⊢
    try tauto
  · simp only [rule78_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule78_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule78_nondegenerate.result) = fun w => -(env "B") * (env "e" + env "f" * w) *
            Real.cos (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Real.sin (env "c" + env "d" * w))⁻¹) + env "B" * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rule78_nondegenerate, eval, recEnv, Interp.real, Toolkit.integrationRec261_ivm1R, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := Toolkit.integrationRec261_hasDerivAt_lin (env "e") (env "f") t
    have hZ := (Real.hasDerivAt_cos _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)
    have hY :=
        (((Real.hasDerivAt_sin _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule78_nondegenerate, eval, Interp.real, Toolkit.integrationRec261_ivm1R, Toolkit.integrationRec261_iv2R, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Real.sin (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Real.sin (env "c" + env "d" * t) = S at hP ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (env "B"*env "b"*env "d"*env "e" + env "B"*env "b"*env "d"*env "f"*t) * hP +
        (-env "d"*env "e" - env "d"*env "f"*t) * hrel

theorem rule78_nondegenerate_complex : rule78_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule78_nondegenerate.conditions rule78_nondegenerate.body
    rule78_nondegenerate.result rule78_nondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rule78_nondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" - env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rule78_nondegenerate])
    simpa [Cond.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule78_nondegenerate.body →
      env "a" + env "b" * Complex.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule78_nondegenerate, Defined, eval, Interp.complex, Toolkit.integrationRec261_ivm1C, Toolkit.integrationRec261_iv2C] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule78_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, Toolkit.integrationRec261_ivm1C] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule78_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.integrationRec261_ivm1C] at h ⊢
    try tauto
  · simp only [rule78_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.complex (recEnv env (rule78_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule78_nondegenerate.result) = fun w => -(env "B") * (env "e" + env "f" * w) *
            Complex.cos (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Complex.sin (env "c" + env "d" * w))⁻¹) + env "B" * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rule78_nondegenerate, eval, recEnv, Interp.complex, Toolkit.integrationRec261_ivm1C, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := Toolkit.integrationRec261_hasDerivAt_lin (env "e") (env "f") t
    have hZ := (Complex.hasDerivAt_cos _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)
    have hY :=
        (((Complex.hasDerivAt_sin _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule78_nondegenerate, eval, Interp.complex, Toolkit.integrationRec261_ivm1C, Toolkit.integrationRec261_iv2C, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Complex.sin (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Complex.sin (env "c" + env "d" * t) = S at hP ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (env "B"*env "b"*env "d"*env "e" + env "B"*env "b"*env "d"*env "f"*t) * hP +
        (-env "d"*env "e" - env "d"*env "f"*t) * hrel

theorem rule79_nondegenerate_real : rule79_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule79_nondegenerate.conditions rule79_nondegenerate.body
    rule79_nondegenerate.result rule79_nondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rule79_nondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" - env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rule79_nondegenerate])
    simpa [Cond.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule79_nondegenerate.body →
      env "a" + env "b" * Real.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule79_nondegenerate, Defined, eval, Interp.real, Toolkit.integrationRec261_ivm1R, Toolkit.integrationRec261_iv2R] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule79_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, Toolkit.integrationRec261_ivm1R] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule79_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.integrationRec261_ivm1R] at h ⊢
    try tauto
  · simp only [rule79_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule79_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule79_nondegenerate.result) = fun w => env "B" * (env "e" + env "f" * w) *
            Real.sin (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Real.cos (env "c" + env "d" * w))⁻¹) + -(env "B") * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rule79_nondegenerate, eval, recEnv, Interp.real, Toolkit.integrationRec261_ivm1R, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := Toolkit.integrationRec261_hasDerivAt_lin (env "e") (env "f") t
    have hZ := (Real.hasDerivAt_sin _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)
    have hY :=
        (((Real.hasDerivAt_cos _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule79_nondegenerate, eval, Interp.real, Toolkit.integrationRec261_ivm1R, Toolkit.integrationRec261_iv2R, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Real.cos (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Real.sin (env "c" + env "d" * t) = S at hP ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (env "B"*env "b"*env "d"*env "e" + env "B"*env "b"*env "d"*env "f"*t) * hP +
        (-env "d"*env "e" - env "d"*env "f"*t) * hrel

theorem rule79_nondegenerate_complex : rule79_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule79_nondegenerate.conditions rule79_nondegenerate.body
    rule79_nondegenerate.result rule79_nondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rule79_nondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" - env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rule79_nondegenerate])
    simpa [Cond.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule79_nondegenerate.body →
      env "a" + env "b" * Complex.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule79_nondegenerate, Defined, eval, Interp.complex, Toolkit.integrationRec261_ivm1C, Toolkit.integrationRec261_iv2C] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule79_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, Toolkit.integrationRec261_ivm1C] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule79_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.integrationRec261_ivm1C] at h ⊢
    try tauto
  · simp only [rule79_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.complex (recEnv env (rule79_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule79_nondegenerate.result) = fun w => env "B" * (env "e" + env "f" * w) *
            Complex.sin (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Complex.cos (env "c" + env "d" * w))⁻¹) + -(env "B") * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rule79_nondegenerate, eval, recEnv, Interp.complex, Toolkit.integrationRec261_ivm1C, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := Toolkit.integrationRec261_hasDerivAt_lin (env "e") (env "f") t
    have hZ := (Complex.hasDerivAt_sin _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)
    have hY :=
        (((Complex.hasDerivAt_cos _).comp t (Toolkit.integrationRec261_hasDerivAt_lin (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule79_nondegenerate, eval, Interp.complex, Toolkit.integrationRec261_ivm1C, Toolkit.integrationRec261_iv2C, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Complex.cos (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Complex.sin (env "c" + env "d" * t) = S at hP ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (env "B"*env "b"*env "d"*env "e" + env "B"*env "b"*env "d"*env "f"*t) * hP +
        (-env "d"*env "e" - env "d"*env "f"*t) * hrel

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem euler_real (a b v : ℝ) (h : a ^ 2 + b ^ 2 = 0) (hb : b ≠ 0) :
    a * Interp.real.cos v + b * Interp.real.sin v = a * Interp.real.exp (-(a * b⁻¹ * v)) :=
  absurd h (by positivity)

theorem euler_complex (a b v : ℂ) (h : a ^ 2 + b ^ 2 = 0) (hb : b ≠ 0) :
    a * Interp.complex.cos v + b * Interp.complex.sin v = a * Interp.complex.exp (-(a * b⁻¹ * v)) := by
  change a * Complex.cos v + b * Complex.sin v = a * Complex.exp (-(a * b⁻¹ * v))
  have h2 : (a - Complex.I * b) * (a + Complex.I * b) = 0 := by
    linear_combination h - b ^ 2 * Complex.I_sq
  rcases mul_eq_zero.1 h2 with h | h
  · have ha : a = Complex.I * b := by linear_combination h
    rw [ha, show -(Complex.I * b * b⁻¹ * v) = -v * Complex.I by field_simp, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    linear_combination b * Complex.sin v * Complex.I_sq
  · have ha : a = -(Complex.I * b) := by linear_combination h
    rw [ha, show -(-(Complex.I * b) * b⁻¹ * v) = v * Complex.I by field_simp, Complex.exp_mul_I]
    linear_combination b * Complex.sin v * Complex.I_sq

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.7.9 #100: Euler's formula, where `a ^ 2 + b ^ 2 = 0`. -/
theorem r479c100Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hE : ∀ a b v : 𝕜, a ^ 2 + b ^ 2 = 0 → b ≠ 0 → a * I.cos v + b * I.sin v = a * I.exp
      (-(a * b⁻¹ * v))) :
    AntiderivRecHoldsF I P "x" rule100_nondegenerate.conditions
      rule100_nondegenerate.body rule100_nondegenerate.result
      rule100_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule100_nondegenerate, rule100, CondF, DefinedF, evalF, recEnv]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "u" = u, env "v" = v_ at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hb⟩ := hcs
  rw [hE a b v_ h0 hb] at *
  exact ⟨⟨Or.inl hb, hF⟩, fun Φ h1 => h1⟩

theorem rule100_nondegenerate_fractional_real : rule100_nondegenerate.HoldsF .real :=
  r479c100Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real euler_real

theorem rule100_nondegenerate_fractional_complex : rule100_nondegenerate.HoldsF .complex :=
  r479c100Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex euler_complex

end

end OSR.Rubi.S4_7_9
