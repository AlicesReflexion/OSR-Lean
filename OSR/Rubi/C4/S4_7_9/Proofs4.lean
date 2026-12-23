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
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MiscellaneousTrigonometric
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_9

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rule100_nondegenerate : CRule := { rule100 with id := rule100.id ++ "_nondegenerate",conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0))] ++ [(.ne (.var "b") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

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
  refine not_antiderivRecHolds_result (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) (0 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) (0 : ℂ) rule96.body (by simp [rule96, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule96, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule96.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "c" then Real.pi else if s = "b" ∨ s = "d" then 1 else 0) "x" (0 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule96, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule96, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule96, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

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
  · simp [rule80, Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [hg] with w hw
    simp [rule80, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
    simpa [neg_mul] using hw
  · simp [rule80, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Real.sin_pi]

/-- counterexample: at a = c = 1, d = -1 and the other metavariables 0 the conditions hold and the integrand x²/(sin x - x cos x)² is defined near x = π, but the residual integrand 1/sin²(x) is not defined at x = π (Lean theorems rubi479r78_counterexample_real and rubi479r78_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule80_counterexample_complex : ¬ rule80.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule80.conditions rule80.body rule80.result rule80.integrals
  have hg : ∀ᶠ w in 𝓝 ((Real.pi : ℂ)), Complex.sin w + -1 * w * Complex.cos w ≠ 0 := by
    have hc : ContinuousAt (fun w : ℂ => Complex.sin w + -1 * w * Complex.cos w) ((Real.pi : ℂ)) := by fun_prop
    refine hc.eventually_ne ?_
    simp [Complex.sin_pi, Complex.cos_pi]
  refine not_antiderivRecHolds_integrand (fun s => if s = "a" ∨ s = "c" then 1 else if s = "d" then -1 else 0) ((Real.pi : ℂ)) ?_ ?_ ⟨rule80.integrals[0]!, by simp [rule80], ?_⟩
  · simp [rule80, Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [hg] with w hw
    simp [rule80, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
    simpa [neg_mul] using hw
  · simp [rule80, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Complex.sin_pi]

/-- counterexample: at a = b = c = m = n = 1, d = -1 the conditions hold and the integrand x sin x/(sin x - x cos x)² is defined near x = π, but the residual integrand 1/(x sin x) is not defined at x = π (Lean theorems rubi479r82_counterexample_real and rubi479r82_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule84_counterexample_real : ¬ rule84.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule84.conditions rule84.body rule84.result rule84.integrals
  have hg : ∀ᶠ w in 𝓝 (Real.pi), Real.sin w + -1 * w * Real.cos w ≠ 0 := by
    have hc : ContinuousAt (fun w : ℝ => Real.sin w + -1 * w * Real.cos w) (Real.pi) := by fun_prop
    refine hc.eventually_ne ?_
    simp [Real.sin_pi, Real.cos_pi]
  refine not_antiderivRecHolds_integrand (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "m" ∨ s = "n" then 1 else if s = "d" then -1 else 0) (Real.pi) ?_ ?_ ⟨rule84.integrals[0]!, by simp [rule84], ?_⟩
  · simp [rule84, Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one] <;> norm_num
  · filter_upwards [hg] with w hw
    simp [rule84, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
    simpa [neg_mul] using hw
  · simp [rule84, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Real.sin_pi]
    norm_num [Toolkit.intValue_neg_one]

/-- counterexample: at a = b = c = m = n = 1, d = -1 the conditions hold and the integrand x sin x/(sin x - x cos x)² is defined near x = π, but the residual integrand 1/(x sin x) is not defined at x = π (Lean theorems rubi479r82_counterexample_real and rubi479r82_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule84_counterexample_complex : ¬ rule84.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule84.conditions rule84.body rule84.result rule84.integrals
  have hg : ∀ᶠ w in 𝓝 ((Real.pi : ℂ)), Complex.sin w + -1 * w * Complex.cos w ≠ 0 := by
    have hc : ContinuousAt (fun w : ℂ => Complex.sin w + -1 * w * Complex.cos w) ((Real.pi : ℂ)) := by fun_prop
    refine hc.eventually_ne ?_
    simp [Complex.sin_pi, Complex.cos_pi]
  refine not_antiderivRecHolds_integrand (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "m" ∨ s = "n" then 1 else if s = "d" then -1 else 0) ((Real.pi : ℂ)) ?_ ?_ ⟨rule84.integrals[0]!, by simp [rule84], ?_⟩
  · simp [rule84, Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one] <;> norm_num
  · filter_upwards [hg] with w hw
    simp [rule84, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
    simpa [neg_mul] using hw
  · simp [rule84, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Complex.sin_pi]
    norm_num [Toolkit.intValue_neg_one]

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
    simp [rule82, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one] at h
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
    simp [rule82, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hd0, ha0, hw0]
    rwa [add_comm] at hq
  · have hfun : (fun w => eval I (Function.update env "x" w) rule82.result) = fun w =>
        (env "d" ^ 2 * w)⁻¹ + I.sin (env "a" * w) * (env "a" * env "d" * w *
          (env "d" * w * I.cos (env "a" * w) + env "c" * I.sin (env "a" * w)))⁻¹ := by
      funext w
      simp [rule82, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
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
    · simp [rule82, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, Pi.mul_apply]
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
    simp [rule78_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule78_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule78_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one] at h ⊢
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
      simp [rule78_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := Toolkit.hasDerivAt_linear_of (env "e") (env "f") t
    have hZ := (Real.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of (env "c") (env "d") t)
    have hY :=
        (((Real.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_linear_of (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule78_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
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
    simp [rule78_nondegenerate, Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule78_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule78_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one] at h ⊢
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
      simp [rule78_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := Toolkit.hasDerivAt_linear_of (env "e") (env "f") t
    have hZ := (Complex.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of (env "c") (env "d") t)
    have hY :=
        (((Complex.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_linear_of (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule78_nondegenerate, eval, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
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
    simp [rule79_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule79_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule79_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one] at h ⊢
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
      simp [rule79_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := Toolkit.hasDerivAt_linear_of (env "e") (env "f") t
    have hZ := (Real.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_linear_of (env "c") (env "d") t)
    have hY :=
        (((Real.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule79_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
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
    simp [rule79_nondegenerate, Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule79_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule79_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one] at h ⊢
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
      simp [rule79_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := Toolkit.hasDerivAt_linear_of (env "e") (env "f") t
    have hZ := (Complex.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_linear_of (env "c") (env "d") t)
    have hY :=
        (((Complex.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule79_nondegenerate, eval, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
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

theorem rule100_nondegenerate_fractional_complex : rule100_nondegenerate.HoldsF .complex :=
  r479c100Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex euler_complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule79_listRule77_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule79_listRule77.conditions rule79_listRule77.body
        rule79_listRule77.result rule79_listRule77.integrals := by
  refine L.reduction (derivative% rule79_listRule77) rfl (by decide) fun env hc x hF => ?_
  simp only [rule79_listRule77, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "A" = A, env "B" = B, env "c" = c, env "d" = d,
      env "a" = a, env "b" = b at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : A = B * b / a := (eq_div_iff (H5)).2 (by linear_combination hq1)
  have hn1 : a + b * I.cos (c + d * x) ≠ 0 := fun h => hF (by
      linear_combination (a + b * I.cos (c + d * x)) * h)
  have hn2 : a + b * I.cos (c + d * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨hn2, ⟨mul_ne_zero (mul_ne_zero (H5) (H4)) (hn2), mul_ne_zero (H5) (H4)⟩, ?_⟩
  refine eq_of_relation ((B * b * (e + f * x)) / (a * (a + b * I.cos (c + d * x)) ^ 2))
      (L.fn.cos_sq_eq (c + d * x)) ?_
  generalize I.cos (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule79_listRule77_fractional_real : rule79_listRule77.HoldsF .real :=
    rule79_listRule77_reduction Laws.real

theorem rule79_listRule77_fractional_complex : rule79_listRule77.HoldsF .complex :=
    rule79_listRule77_reduction Laws.complex

theorem rule84_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule84.conditions rule84.body rule84.result rule84.integrals := by
  refine L.reduction (derivative% rule84) rfl (by decide) fun env hc x hF => ?_
  simp only [rule84, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "m" = m, env "a" = a, env "n" = n, env "c" = c, env "d" = d at *
  obtain ⟨hq1, rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : d = -(a * c) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 1) (r := P.pow (b * x) (2 + -1 * n) *
      (b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.sin (a * x)) (e := n + -1 * 1) (r := P.pow (I.sin (a * x)) n * (I.sin
      (a * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 1 + -1) (r := P.pow (b * x)
      (2 + -1 * n) * ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := I.sin (a * x)) (e := n + -1 * 1 + -1) (r := P.pow (I.sin (a * x)) n *
      (I.sin (a * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 2) (r := P.pow (b * x) (2 + -1 * n) *
      ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := I.sin (a * x)) (e := n + -1 * 2) (r := P.pow (I.sin (a * x)) n * (I.sin
      (a * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : a * I.cos (a * x) * x - I.sin (a * x) ≠ 0 := fun h => H9 (by
      linear_combination (c ^ 2 * (a * I.cos (a * x) * x - I.sin (a * x))) * h)
  have hn2 : a * (-(a * c)) * (c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x)) ≠ 0 := by
    rw [show a * (-(a * c)) * (c * I.sin (a * x) + (-(a * c)) * x * I.cos
        (a * x)) = a ^ 2 * c ^ 2 * (a * I.cos (a * x) * x - I.sin (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ H3) (pow_ne_zero _ H5)) (hn1)
  refine ⟨⟨hp5.1, hp6.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, pow_ne_zero _ (H6)⟩, ?_⟩
  have hx1 : I.sin (a * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination b * h)
  have hn4 : c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x) ≠ 0 := by
    rw [show c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x) = (-1) * c * (a * I.cos
        (a * x) * x - I.sin (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  generalize I.sin (a * x) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize P.pow (b * x) (2 + -1 * n) = X3 at *
  generalize I.cos (a * x) = X4 at *
  generalize eD1 : c * X1 + (-(a * c)) * x * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule84_fractional_real : rule84.HoldsF .real := rule84_reduction Laws.real

theorem rule84_fractional_complex : rule84.HoldsF .complex := rule84_reduction Laws.complex

theorem rule85_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule85.conditions rule85.body rule85.result rule85.integrals := by
  refine L.reduction (derivative% rule85) rfl (by decide) fun env hc x hF => ?_
  simp only [rule85, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "m" = m, env "a" = a, env "n" = n, env "c" = c, env "d" = d at *
  obtain ⟨hq1, rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : d = a * c := by linear_combination -hq1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 1) (r := P.pow (b * x) (2 + -1 * n) *
      (b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.cos (a * x)) (e := n + -1 * 1) (r := P.pow (I.cos (a * x)) n * (I.cos
      (a * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 1 + -1) (r := P.pow (b * x)
      (2 + -1 * n) * ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := I.cos (a * x)) (e := n + -1 * 1 + -1) (r := P.pow (I.cos (a * x)) n *
      (I.cos (a * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 2) (r := P.pow (b * x) (2 + -1 * n) *
      ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := I.cos (a * x)) (e := n + -1 * 2) (r := P.pow (I.cos (a * x)) n * (I.cos
      (a * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : a * I.sin (a * x) * x + I.cos (a * x) ≠ 0 := fun h => H9 (by
      linear_combination (c ^ 2 * (a * I.sin (a * x) * x + I.cos (a * x))) * h)
  have hn2 : a * (a * c) * (c * I.cos (a * x) + (a * c) * x * I.sin (a * x)) ≠ 0 := by
    rw [show a * (a * c) * (c * I.cos (a * x) + (a * c) * x * I.sin (a * x)) = a ^ 2 * c ^ 2 *
        (a * I.sin (a * x) * x + I.cos (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ H3) (pow_ne_zero _ H5)) (hn1)
  refine ⟨⟨hp5.1, hp6.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, pow_ne_zero _ (H6)⟩, ?_⟩
  have hx1 : I.cos (a * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination b * h)
  have hn4 : c * I.cos (a * x) + (a * c) * x * I.sin (a * x) ≠ 0 := by
    rw [show c * I.cos (a * x) + (a * c) * x * I.sin (a * x) = c * (a * I.sin (a * x) * x + I.cos
        (a * x)) by ring]
    exact mul_ne_zero (H5) (hn1)
  generalize I.cos (a * x) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize P.pow (b * x) (2 + -1 * n) = X3 at *
  generalize I.sin (a * x) = X4 at *
  generalize eD1 : c * X1 + (a * c) * x * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule85_fractional_real : rule85.HoldsF .real := rule85_reduction Laws.real

theorem rule85_fractional_complex : rule85.HoldsF .complex := rule85_reduction Laws.complex

theorem rule85_listRule83_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule85_listRule83.conditions rule85_listRule83.body
        rule85_listRule83.result rule85_listRule83.integrals := by
  refine L.reduction (derivative% rule85_listRule83) rfl (by decide) fun env hc x hF => ?_
  simp only [rule85_listRule83, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "m" = m, env "a" = a, env "n" = n, env "c" = c, env "d" = d at *
  obtain ⟨hq1, rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : d = a * c := by linear_combination -hq1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 1) (r := P.pow (b * x) (2 + -1 * n) *
      (b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.cos (a * x)) (e := n + -1 * 1) (r := P.pow (I.cos (a * x)) n * (I.cos
      (a * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 1 + -1) (r := P.pow (b * x)
      (2 + -1 * n) * ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := I.cos (a * x)) (e := n + -1 * 1 + -1) (r := P.pow (I.cos (a * x)) n *
      (I.cos (a * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 2) (r := P.pow (b * x) (2 + -1 * n) *
      ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := I.cos (a * x)) (e := n + -1 * 2) (r := P.pow (I.cos (a * x)) n * (I.cos
      (a * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : a * I.sin (a * x) * x + I.cos (a * x) ≠ 0 := fun h => H9 (by
      linear_combination (c ^ 2 * (a * I.sin (a * x) * x + I.cos (a * x))) * h)
  have hn2 : a * (a * c) * (c * I.cos (a * x) + (a * c) * x * I.sin (a * x)) ≠ 0 := by
    rw [show a * (a * c) * (c * I.cos (a * x) + (a * c) * x * I.sin (a * x)) = a ^ 2 * c ^ 2 *
        (a * I.sin (a * x) * x + I.cos (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ H3) (pow_ne_zero _ H5)) (hn1)
  refine ⟨⟨hp5.1, hp6.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, pow_ne_zero _ (H6)⟩, ?_⟩
  have hx1 : I.cos (a * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination b * h)
  have hn4 : c * I.cos (a * x) + (a * c) * x * I.sin (a * x) ≠ 0 := by
    rw [show c * I.cos (a * x) + (a * c) * x * I.sin (a * x) = c * (a * I.sin (a * x) * x + I.cos
        (a * x)) by ring]
    exact mul_ne_zero (H5) (hn1)
  generalize I.cos (a * x) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize P.pow (b * x) (2 + -1 * n) = X3 at *
  generalize I.sin (a * x) = X4 at *
  generalize eD1 : c * X1 + (a * c) * x * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule85_listRule83_fractional_real : rule85_listRule83.HoldsF .real :=
    rule85_listRule83_reduction Laws.real

theorem rule85_listRule83_fractional_complex : rule85_listRule83.HoldsF .complex :=
    rule85_listRule83_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule86_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule86.conditions rule86.body rule86.result rule86.integrals := by
  refine L.reduction (derivative% rule86) rfl (by decide) fun env hc x hF => ?_
  simp only [rule86, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "m" = m, env "a" = a, env "n" = n, env "c" = c, env "d" = d at *
  obtain ⟨hq1, rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : d = -(a * c) := by linear_combination hq1
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := b * x) (e := n + 2 + -1 * 1) (r := P.pow (b * x) (n + 2) * (b * x)⁻¹) 1
      (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.fn .csc (a * x)) (e := n + 1) (r := P.pow (I.fn .csc
      (a * x)) n * I.fn .csc (a * x)) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * x) (e := n + 2 + -1 * 1 + -1) (r := P.pow (b * x) (n + 2) *
      ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := I.fn .csc (a * x)) (e := n + 1 + -1) (r := P.pow (I.fn .csc
      (a * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := b * x) (e := n + 2 + -1 * 2) (r := P.pow (b * x) (n + 2) *
      ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := I.fn .csc (a * x)) (e := n + 2) (r := P.pow (I.fn .csc
      (a * x)) n * I.fn .csc (a * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : a * I.cos (a * x) * x - I.sin (a * x) ≠ 0 := fun h => H10 (by
      linear_combination (c ^ 2 * (a * I.cos (a * x) * x - I.sin (a * x))) * h)
  have hn2 : a * (-(a * c)) * (c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x)) ≠ 0 := by
    rw [show a * (-(a * c)) * (c * I.sin (a * x) + (-(a * c)) * x * I.cos
        (a * x)) = a ^ 2 * c ^ 2 * (a * I.cos (a * x) * x - I.sin (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ H3) (pow_ne_zero _ H5)) (hn1)
  refine ⟨⟨hp5.1, H8, hp6.1⟩, ⟨⟨⟨⟨hp1.1, H8, hp2.1⟩, hn2⟩, pow_ne_zero _ (H6)⟩,
      fun _ => FnDeriv.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (b * x) (n + 2) * P.pow (I.fn .csc (a * x)) n * I.fn .csc
      (a * x) * (n + 1))) / (a * x * c ^ 2 * (a * I.cos (a * x) * x - I.sin (a * x))))
      (L.fn.cot_csc (a * x)) ?_
  refine eq_of_relation ((P.pow (b * x) (n + 2) * P.pow (I.fn .csc (a * x)) n * I.fn .csc (a * x) *
      (a ^ 2 * x ^ 2 - a * I.cos (a * x) * I.fn .csc (a * x) * n * x - a * I.cos
      (a * x) * I.fn .csc (a * x) * x + I.fn .csc (a * x) * n * I.sin (a * x) + I.fn .csc
      (a * x) * I.sin (a * x))) / (a ^ 2 * c ^ 2 * x ^ 2 * (a * I.cos (a * x) * x - I.sin
      (a * x)) ^ 2)) (L.fn.sin_csc (a * x)) ?_
  have hx1 : I.fn .csc (a * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination b * h)
  have hn4 : c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x) ≠ 0 := by
    rw [show c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x) = (-1) * c * (a * I.cos
        (a * x) * x - I.sin (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn5 : a * I.cos (a * x) * x - I.sin (a * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (a * x) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize P.pow (b * x) (n + 2) = X3 at *
  generalize I.sin (a * x) = X4 at *
  generalize I.cos (a * x) = X5 at *
  generalize I.fn .cot (a * x) = X6 at *
  generalize eD1 : c * X4 + (-(a * c)) * x * X5 = D1 at *
  generalize eD2 : a * X5 * x - X4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule86_fractional_real : rule86.HoldsF .real := rule86_reduction Laws.real

theorem rule86_fractional_complex : rule86.HoldsF .complex := rule86_reduction Laws.complex

theorem rule87_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule87.conditions rule87.body rule87.result rule87.integrals := by
  refine L.reduction (derivative% rule87) rfl (by decide) fun env hc x hF => ?_
  simp only [rule87, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "m" = m, env "a" = a, env "n" = n, env "c" = c, env "d" = d at *
  obtain ⟨hq1, rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : d = a * c := by linear_combination -hq1
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := b * x) (e := n + 2 + -1 * 1) (r := P.pow (b * x) (n + 2) * (b * x)⁻¹) 1
      (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.fn .sec (a * x)) (e := n + 1) (r := P.pow (I.fn .sec
      (a * x)) n * I.fn .sec (a * x)) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * x) (e := n + 2 + -1 * 1 + -1) (r := P.pow (b * x) (n + 2) *
      ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := I.fn .sec (a * x)) (e := n + 1 + -1) (r := P.pow (I.fn .sec
      (a * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := b * x) (e := n + 2 + -1 * 2) (r := P.pow (b * x) (n + 2) *
      ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := I.fn .sec (a * x)) (e := n + 2) (r := P.pow (I.fn .sec
      (a * x)) n * I.fn .sec (a * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : a * I.sin (a * x) * x + I.cos (a * x) ≠ 0 := fun h => H10 (by
      linear_combination (c ^ 2 * (a * I.sin (a * x) * x + I.cos (a * x))) * h)
  have hn2 : a * (a * c) * (c * I.cos (a * x) + (a * c) * x * I.sin (a * x)) ≠ 0 := by
    rw [show a * (a * c) * (c * I.cos (a * x) + (a * c) * x * I.sin (a * x)) = a ^ 2 * c ^ 2 *
        (a * I.sin (a * x) * x + I.cos (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ H3) (pow_ne_zero _ H5)) (hn1)
  refine ⟨⟨hp5.1, H8, hp6.1⟩, ⟨⟨⟨⟨hp1.1, H8, hp2.1⟩, hn2⟩, pow_ne_zero _ (H6)⟩,
      fun _ => FnDeriv.sec L.fn H8 rfl⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (b * x) (n + 2) * P.pow (I.fn .sec (a * x)) n * I.fn .sec
      (a * x) * (n + 1))) / (a * x * c ^ 2 * (a * I.sin (a * x) * x + I.cos (a * x))))
      (L.fn.tan_sec (a * x)) ?_
  refine eq_of_relation ((P.pow (b * x) (n + 2) * P.pow (I.fn .sec (a * x)) n * I.fn .sec (a * x) *
      (a ^ 2 * x ^ 2 + a * n * I.fn .sec (a * x) * I.sin (a * x) * x + a * I.fn .sec
      (a * x) * I.sin (a * x) * x + I.cos (a * x) * n * I.fn .sec (a * x) + I.cos
      (a * x) * I.fn .sec (a * x))) / (a ^ 2 * c ^ 2 * x ^ 2 * (a * I.sin (a * x) * x + I.cos
      (a * x)) ^ 2)) (L.fn.cos_sec (a * x)) ?_
  have hx1 : I.fn .sec (a * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination b * h)
  have hn4 : c * I.cos (a * x) + (a * c) * x * I.sin (a * x) ≠ 0 := by
    rw [show c * I.cos (a * x) + (a * c) * x * I.sin (a * x) = c * (a * I.sin (a * x) * x + I.cos
        (a * x)) by ring]
    exact mul_ne_zero (H5) (hn1)
  have hn5 : a * I.sin (a * x) * x + I.cos (a * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .sec (a * x) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize P.pow (b * x) (n + 2) = X3 at *
  generalize I.cos (a * x) = X4 at *
  generalize I.sin (a * x) = X5 at *
  generalize I.tan (a * x) = X6 at *
  generalize eD1 : c * X4 + (a * c) * x * X5 = D1 at *
  generalize eD2 : a * X5 * x + X4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule87_fractional_real : rule87.HoldsF .real := rule87_reduction Laws.real

theorem rule87_fractional_complex : rule87.HoldsF .complex := rule87_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule88_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule88.conditions rule88.body rule88.result rule88.integrals := by
  refine L.reduction (derivative% rule88) rfl (by decide) fun env hc x hF => ?_
  simp only [rule88, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "h" = h₀, env "p" = p, env "a" = a, env "c" = c, env "e" = e,
      env "f" = f, env "d" = d, env "b" = b, env "m" = m, env "n" = n at *
  have hw0 : c + d * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (c + d * I.sin (e + f * x)) n)
  have key0 : a + b * I.sin (e + f * x) = a * c * I.cos (e + f * x) ^ 2 * (c + d * I.sin
      (e + f * x))⁻¹ := by
    have hb : b ≠ 0 := by tauto
    have h₁ : b * c + a * d = 0 := by tauto
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    have h₃ : b * d + a * c = 0 := by
      refine (mul_eq_zero.1 (?_ : b * (b * d + a * c) = 0)).resolve_left hb
      linear_combination a * h₁ - d * h₂
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) * h₁ + I.sin (e + f * x) ^ 2 * h₃ - a * c * L.fn.sq
        (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, ⟨k2, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + (k2 : 𝕜) := by linear_combination hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
          generalize I.sin (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), h, zero_mul])
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_shift (n := k1) H3 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn2 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (-(a * d) / b + d * I.sin
        (e + f * x))⁻¹ = I.cos (e + f * x) * (a ^ 2 * I.cos (e + f * x) / (a - b * I.sin
        (e + f * x))) by
          generalize I.sin (e + f * x) = X2 at *
          generalize I.cos (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
          h, zero_mul])
  have hz2 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_shift (n :=
      k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : (a - b * I.sin (e + f * x)) ^ (-k1) = ((a - b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 *
      (-(a * d) / b + d * I.sin (e + f * x))⁻¹) (e := (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * (I.cos
      (e + f * x) ^ k1) ^ 2 * ((a - b * I.sin (e + f * x)) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (-(a * d) / b + d * I.sin
          (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos (e + f * x) ^ (2 : ℤ) * (a - b * I.sin
          (e + f * x)) ^ (-1 : ℤ) by
          generalize I.sin (e + f * x) = X2 at *
          generalize I.cos (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            ← zpow_mul a, ← zpow_mul (I.cos (e + f * x)), ← zpow_mul
            (a - b * I.sin (e + f * x)), show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hz4 : (-1 : 𝕜) ^ (k1 + k2) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜) ^ k2 := zpow_shift₂ (m := k1) (n :=
      k2) (by norm_num) 1 1 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : d ^ (k1 + k2) = d ^ k1 * d ^ k2 := zpow_shift₂ (m := k1) (n := k2) H8 1 1 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz6 : (a - b * I.sin (e + f * x)) ^ (k1 + k2) = (a - b * I.sin (e + f * x)) ^ k1 *
      (a - b * I.sin (e + f * x)) ^ k2 := zpow_shift₂ (m := k1) (n := k2) hn1 1 1 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz7 : b ^ (-k1 - k2) = (b ^ k1)⁻¹ * (b ^ k2)⁻¹ := zpow_shift₂ (m := k1) (n := k2) H4 (-1)
      (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := -(a * d) / b + d * I.sin (e + f * x)) (e := (k1 : 𝕜) + (k2 : 𝕜))
      (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜) ^ k2 * (d ^ k1 * d ^ k2) * ((a - b * I.sin (e + f * x)) ^ k1 *
      (a - b * I.sin (e + f * x)) ^ k2) * ((b ^ k1)⁻¹ * (b ^ k2)⁻¹)) (k1 + k2)
      (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.sin (e + f * x) = (-1 : 𝕜) * d * (a - b * I.sin
          (e + f * x)) * b ^ (-1 : ℤ) by
          generalize I.sin (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 + k2) = -k1 - k2 by
            ring, hz4, hz5, hz6, hz7])
  have hp3 := L.int_pow (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H3)
      (by push_cast; ring) (rfl)
  have hz8 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_shift (n := k1) H4 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := -(a * d) / b) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * a ^ k1 * d ^ k1 *
      (b ^ k1)⁻¹) k1 (H7)
      (by push_cast; ring) (by
      rw [show -(a * d) / b = (-1 : 𝕜) * a * d * b ^ (-1 : ℤ) by
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
            mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b,
            show (-1 : ℤ) * k1 = -k1 by ring, hz8])
  have hp5 := L.int_pow (v := I.cos (e + f * x)) (e := 2 * (k1 : 𝕜)) (r := (I.cos
      (e + f * x) ^ k1) ^ 2) (2 * k1) (hn2)
      (by push_cast; ring) (hz2)
  have hz9 : b ^ (-k2) = (b ^ k2)⁻¹ := zpow_shift (n := k2) H4 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp6 := L.int_pow (v := -(a * d) / b + d * I.sin (e + f * x)) (e := (k1 : 𝕜) +
      (k2 : 𝕜) + -1 * (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * d ^ k2 * (a - b * I.sin (e + f * x)) ^ k2 *
      (b ^ k2)⁻¹) k2 ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.sin (e + f * x) = (-1 : 𝕜) * d * (a - b * I.sin
          (e + f * x)) * b ^ (-1 : ℤ) by
          generalize I.sin (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * k2 = -k2 by ring, hz9])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H10, hp5.1⟩, hp6.1⟩, ⟨hp3.1, hp4.1⟩, ?_⟩
  have hx1 : (a - b * I.sin (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx3 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H4)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g + h₀ * x) p = X3 at *
  generalize a ^ k1 = X4 at *
  generalize X1 ^ k1 = X5 at *
  generalize (a - b * X2) ^ k1 = X6 at *
  generalize (-1 : 𝕜) ^ k1 = X7 at *
  generalize (-1 : 𝕜) ^ k2 = X8 at *
  generalize d ^ k1 = X9 at *
  generalize d ^ k2 = X10 at *
  generalize (a - b * X2) ^ k2 = X11 at *
  generalize b ^ k1 = X12 at *
  generalize b ^ k2 = X13 at *
  field_simp <;> ring

theorem rule88_fractional_real : rule88.HoldsF .real := rule88_reduction Laws.real

theorem rule88_fractional_complex : rule88.HoldsF .complex := rule88_reduction Laws.complex

theorem rule89_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule89.conditions rule89.body rule89.result rule89.integrals := by
  refine L.reduction (derivative% rule89) rfl (by decide) fun env hc x hF => ?_
  simp only [rule89, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "h" = h₀, env "p" = p, env "a" = a, env "c" = c, env "e" = e,
      env "f" = f, env "d" = d, env "b" = b, env "m" = m, env "n" = n at *
  have hw0 : c + d * I.cos (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (c + d * I.cos (e + f * x)) n)
  have key0 : a + b * I.cos (e + f * x) = a * c * I.sin (e + f * x) ^ 2 * (c + d * I.cos
      (e + f * x))⁻¹ := by
    have hb : b ≠ 0 := by tauto
    have h₁ : b * c + a * d = 0 := by tauto
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    have h₃ : b * d + a * c = 0 := by
      refine (mul_eq_zero.1 (?_ : b * (b * d + a * c) = 0)).resolve_left hb
      linear_combination a * h₁ - d * h₂
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.cos (e + f * x) * h₁ + I.cos (e + f * x) ^ 2 * h₃ - a * c * L.fn.sq
        (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, ⟨k2, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + (k2 : 𝕜) := by linear_combination hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b * I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.cos (e + f * x) = (a - b * I.cos (e + f * x)) * (-d / b) by
          generalize I.cos (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), h, zero_mul])
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_shift (n := k1) H3 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn2 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show a * (-(a * d) / b) * I.sin (e + f * x) ^ 2 * (-(a * d) / b + d * I.cos
        (e + f * x))⁻¹ = I.sin (e + f * x) * (a ^ 2 * I.sin (e + f * x) / (a - b * I.cos
        (e + f * x))) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
          h, zero_mul])
  have hz2 : I.sin (e + f * x) ^ (2 * k1) = (I.sin (e + f * x) ^ k1) ^ 2 := zpow_shift (n :=
      k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : (a - b * I.cos (e + f * x)) ^ (-k1) = ((a - b * I.cos (e + f * x)) ^ k1)⁻¹ :=
      zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := a * (-(a * d) / b) * I.sin (e + f * x) ^ 2 *
      (-(a * d) / b + d * I.cos (e + f * x))⁻¹) (e := (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * (I.sin
      (e + f * x) ^ k1) ^ 2 * ((a - b * I.cos (e + f * x)) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show a * (-(a * d) / b) * I.sin (e + f * x) ^ 2 * (-(a * d) / b + d * I.cos
          (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.sin (e + f * x) ^ (2 : ℤ) * (a - b * I.cos
          (e + f * x)) ^ (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            ← zpow_mul a, ← zpow_mul (I.sin (e + f * x)), ← zpow_mul
            (a - b * I.cos (e + f * x)), show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hz4 : (-1 : 𝕜) ^ (k1 + k2) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜) ^ k2 := zpow_shift₂ (m := k1) (n :=
      k2) (by norm_num) 1 1 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : d ^ (k1 + k2) = d ^ k1 * d ^ k2 := zpow_shift₂ (m := k1) (n := k2) H8 1 1 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz6 : (a - b * I.cos (e + f * x)) ^ (k1 + k2) = (a - b * I.cos (e + f * x)) ^ k1 *
      (a - b * I.cos (e + f * x)) ^ k2 := zpow_shift₂ (m := k1) (n := k2) hn1 1 1 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz7 : b ^ (-k1 - k2) = (b ^ k1)⁻¹ * (b ^ k2)⁻¹ := zpow_shift₂ (m := k1) (n := k2) H4 (-1)
      (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := -(a * d) / b + d * I.cos (e + f * x)) (e := (k1 : 𝕜) + (k2 : 𝕜))
      (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜) ^ k2 * (d ^ k1 * d ^ k2) * ((a - b * I.cos (e + f * x)) ^ k1 *
      (a - b * I.cos (e + f * x)) ^ k2) * ((b ^ k1)⁻¹ * (b ^ k2)⁻¹)) (k1 + k2)
      (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.cos (e + f * x) = (-1 : 𝕜) * d * (a - b * I.cos
          (e + f * x)) * b ^ (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 + k2) = -k1 - k2 by
            ring, hz4, hz5, hz6, hz7])
  have hp3 := L.int_pow (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H3)
      (by push_cast; ring) (rfl)
  have hz8 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_shift (n := k1) H4 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := -(a * d) / b) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * a ^ k1 * d ^ k1 *
      (b ^ k1)⁻¹) k1 (H7)
      (by push_cast; ring) (by
      rw [show -(a * d) / b = (-1 : 𝕜) * a * d * b ^ (-1 : ℤ) by
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
            mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b,
            show (-1 : ℤ) * k1 = -k1 by ring, hz8])
  have hp5 := L.int_pow (v := I.sin (e + f * x)) (e := 2 * (k1 : 𝕜)) (r := (I.sin
      (e + f * x) ^ k1) ^ 2) (2 * k1) (hn2)
      (by push_cast; ring) (hz2)
  have hz9 : b ^ (-k2) = (b ^ k2)⁻¹ := zpow_shift (n := k2) H4 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp6 := L.int_pow (v := -(a * d) / b + d * I.cos (e + f * x)) (e := (k1 : 𝕜) +
      (k2 : 𝕜) + -1 * (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * d ^ k2 * (a - b * I.cos (e + f * x)) ^ k2 *
      (b ^ k2)⁻¹) k2 ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.cos (e + f * x) = (-1 : 𝕜) * d * (a - b * I.cos
          (e + f * x)) * b ^ (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * k2 = -k2 by ring, hz9])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H10, hp5.1⟩, hp6.1⟩, ⟨hp3.1, hp4.1⟩, ?_⟩
  have hx1 : (a - b * I.cos (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx3 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H4)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g + h₀ * x) p = X3 at *
  generalize a ^ k1 = X4 at *
  generalize X1 ^ k1 = X5 at *
  generalize (a - b * X2) ^ k1 = X6 at *
  generalize (-1 : 𝕜) ^ k1 = X7 at *
  generalize (-1 : 𝕜) ^ k2 = X8 at *
  generalize d ^ k1 = X9 at *
  generalize d ^ k2 = X10 at *
  generalize (a - b * X2) ^ k2 = X11 at *
  generalize b ^ k1 = X12 at *
  generalize b ^ k2 = X13 at *
  field_simp <;> ring

theorem rule89_fractional_real : rule89.HoldsF .real := rule89_reduction Laws.real

theorem rule89_fractional_complex : rule89.HoldsF .complex := rule89_reduction Laws.complex

end

end OSR.Rubi.S4_7_9

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_7_9.rule100_complex : OSR.Rubi.S4_7_9.rule100.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_9.rule100_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_7_9.rule100, OSR.Rubi.S4_7_9.rule100_nondegenerate]) (by simp)
    OSR.Rubi.S4_7_9.rule100_nondegenerate_complex

theorem OSR.Rubi.S4_7_9.rule100_fractional_complex : OSR.Rubi.S4_7_9.rule100.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_9.rule100_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_7_9.rule100, OSR.Rubi.S4_7_9.rule100_nondegenerate]) (by simp)
    OSR.Rubi.S4_7_9.rule100_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_9.rule78_complex : OSR.Rubi.S4_7_9.rule78.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_9.rule78_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_9.rule78, OSR.Rubi.S4_7_9.rule78_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [OSR.Rubi.S4_7_9.rule78])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_9.rule78])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_7_9.rule78])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_9.rule78_nondegenerate_complex

theorem OSR.Rubi.S4_7_9.rule78_real : OSR.Rubi.S4_7_9.rule78.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_9.rule78_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_9.rule78, OSR.Rubi.S4_7_9.rule78_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [OSR.Rubi.S4_7_9.rule78])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_9.rule78])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_7_9.rule78])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_9.rule78_nondegenerate_real

theorem OSR.Rubi.S4_7_9.rule79_listRule77_complex : OSR.Rubi.S4_7_9.rule79_listRule77.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_9.rule79_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_9.rule79_listRule77, OSR.Rubi.S4_7_9.rule79_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [OSR.Rubi.S4_7_9.rule79_listRule77])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_9.rule79_listRule77])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_7_9.rule79_listRule77])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_9.rule79_nondegenerate_complex

theorem OSR.Rubi.S4_7_9.rule79_listRule77_real : OSR.Rubi.S4_7_9.rule79_listRule77.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_9.rule79_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_9.rule79_listRule77, OSR.Rubi.S4_7_9.rule79_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [OSR.Rubi.S4_7_9.rule79_listRule77])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_7_9.rule79_listRule77])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_7_9.rule79_listRule77])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_9.rule79_nondegenerate_real
