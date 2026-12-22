module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.CalculusLogCut
public import OSR.Handoff.Final322LateAlgebra
public import OSR.Handoff.Final322Mobius
public import OSR.Handoff.FinalSubst
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.SourceComplexWitness
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrinomialSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C3.S3_2_2.Stated
public import OSR.Rubi.C4.S4_7_8.Proofs1
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec14
public import OSR.Toolkit.IntegrationRec29
public import OSR.Toolkit.LocalSimp.ComplexSourcesC
public import OSR.Toolkit.LocalSimp.Final322LateR7
public import OSR.Toolkit.LocalSimp.Final322LateR8
public import OSR.Toolkit.Logarithmic
public import OSR.Toolkit.Lp62Cx16
public import OSR.Toolkit.Lp62Cx31
public import OSR.Toolkit.Lp62Cx32
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_2_2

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

noncomputable def env_rubi_3_2_2_r3 : String → ℂ := (fun s => if s = "a" then ((-1 : ℂ) / 2) else if s = "d" then (-2 : ℂ) else if s = "e" then ((1 : ℂ) / 2) else if s = "i" then (-2 : ℂ) else if s = "m" then (2 : ℂ) else if s = "p" then (2 : ℂ) else 0)

/-- complex: counterexample at x=1 with a=((-1 : ℂ) / 2), d=-2, e=((1 : ℂ) / 2), i=-2, m=2, p=2, other parameters 0. The source conditions hold and the integrand is defined near x=1. The substituted result is undefined (Lean theorem OSR.SourceComplex.rubi_3_2_2_r3_refuted_complex). -/
theorem rule3_counterexample_complex : ¬ rule3.Holds .complex := by
  apply SourceComplex.badSubst rule3 rfl env_rubi_3_2_2_r3 (1)
  · intro i hi
    simp only [rule3, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm rule3 env_rubi_3_2_2_r3
  · source_complex_near rule3 env_rubi_3_2_2_r3
  · intro Φ
    cnorm rule3 env_rubi_3_2_2_r3

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem linear_deriv {K : Type} [NontriviallyNormedField K] (k t : K) :
    HasDerivAt (fun x => k*x) k t := by simpa using (hasDerivAt_id' t).const_mul k

/-- `S3_2_2.rule4_nondegenerate`, stated through its shared definition. -/
def rule4_nondegenerate : CRule := Toolkit.rubi322r4Nondeg

/-- counterexample: The original guards allow b = 0 while the result divides by b. Add b ≠ 0. -/
theorem rule4_nondegenerate_counterexample_real : ¬ rule4_nondegenerate.Holds .real := by
  show ¬ Toolkit.rubi322r4Nondeg.Holds .real
  let env : String → ℝ := fun k => if k="mn" then -1 else if k="b" ∨ k="g" ∨ k="m" ∨ k="q" ∨ k="p" then 0 else 1
  have im3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).mpr (by norm_num)
  let H := (Toolkit.rubi322r4Nondeg.integrals[0]!).2
  let u := substAt Interp.real env Toolkit.rubi322r4Nondeg.substs Toolkit.rubi322r4Nondeg.x Toolkit.rubi322r4Nondeg.integrals[0]!.1 0
  let slope := eval Interp.real (Function.update env Toolkit.rubi322r4Nondeg.x u) H
  let Φ : String → ℝ → ℝ := fun _ x => slope*x
  refine not_antiderivSubstHolds_result (I:=Interp.real) env 0 ?_ ?_ Φ ?_ ?_
  · rnorm [Toolkit.rubi322r4Nondeg,Cond.Holds,Defined,eval,Interp.real,env,im3,im2,im,iz,io,i2,i3]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0<1+x := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [hp] with x hx
    have nn := hx.ne'
    rnorm [Toolkit.rubi322r4Nondeg,Defined,eval,Interp.real,env,im3,im2,im,iz,io,i2,i3,nn,hx]
  · intro j hj
    have eqj : j = Toolkit.rubi322r4Nondeg.integrals[0]! := (List.mem_singleton.mp hj)
    subst j
    exact linear_deriv (K:=ℝ) slope u
  · rnorm [Toolkit.rubi322r4Nondeg,Defined,eval,Interp.real,substEnv,substAt,env,Φ,im3,im2,im,iz,io,i2,i3]

/-- `S3_2_2.rule5_nondegenerate`, stated through its shared definition. -/
def rule5_nondegenerate : CRule := Toolkit.rubi322r5Nondeg

/-- counterexample: The source may be defined where the numerator of the Möbius substitution vanishes. Canceling its powers inside the coefficient introduces an undefined reciprocal. Use the parameter-only coefficient (bc−ad)⁻¹(g/b)^m(i/d)^q. counterexample: The source may be defined where the numerator of the Möbius substitution vanishes. Canceling its powers inside the coefficient introduces an undefined reciprocal. Use the parameter-only coefficient (bc−ad)⁻¹(g/b)^m(i/d)^q. -/
theorem rule5_nondegenerate_counterexample_real : ¬ rule5_nondegenerate.Holds .real := by
  show ¬ Toolkit.rubi322r5Nondeg.Holds .real
  let env : String → ℝ := fun k => if k="c" then 2 else if k="q" then -3 else if k="n" ∨ k="p" then 0 else if k="h" then 2 else 1
  have im3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).mpr (by norm_num)
  let H := (Toolkit.rubi322r5Nondeg.integrals[0]!).2
  let u := substAt Interp.real env Toolkit.rubi322r5Nondeg.substs Toolkit.rubi322r5Nondeg.x Toolkit.rubi322r5Nondeg.integrals[0]!.1 (-1)
  let slope := eval Interp.real (Function.update env Toolkit.rubi322r5Nondeg.x u) H
  let Φ : String → ℝ → ℝ := fun _ x => slope*x
  refine not_antiderivSubstHolds_result (I:=Interp.real) env (-1) ?_ ?_ Φ ?_ ?_
  · rnorm [Toolkit.rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.real,env,im3,im2,im,iz,io,i2,i3]
  · have hp : ∀ᶠ x in 𝓝 ((-1):ℝ), 2+x ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : (2:ℝ)+(-1)≠0)
    filter_upwards [hp] with x hx
    rnorm [Toolkit.rubi322r5Nondeg,Defined,eval,Interp.real,env,im3,im2,im,iz,io,i2,i3,hx]
  · intro j hj
    have eqj : j = Toolkit.rubi322r5Nondeg.integrals[0]! := (List.mem_singleton.mp hj)
    subst j
    exact linear_deriv (K:=ℝ) slope u
  · rnorm [Toolkit.rubi322r5Nondeg,Defined,eval,Interp.real,substEnv,substAt,env,Φ,im3,im2,im,iz,io,i2,i3]

/-- counterexample: The source may be defined where the numerator of the Möbius substitution vanishes. Canceling its powers inside the coefficient introduces an undefined reciprocal. Use the parameter-only coefficient (bc−ad)⁻¹(g/b)^m(i/d)^q. counterexample: The source may be defined where the numerator of the Möbius substitution vanishes. Canceling its powers inside the coefficient introduces an undefined reciprocal. Use the parameter-only coefficient (bc−ad)⁻¹(g/b)^m(i/d)^q. -/
theorem rule5_nondegenerate_counterexample_complex : ¬ rule5_nondegenerate.Holds .complex := by
  show ¬ Toolkit.rubi322r5Nondeg.Holds .complex
  let env : String → ℂ := fun k => if k="c" then 2 else if k="q" then -3 else if k="n" ∨ k="p" then 0 else if k="h" then 2 else 1
  have im3 : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℂ) = some (3) := (intValue?_eq _ _).mpr (by norm_num)
  let H := (Toolkit.rubi322r5Nondeg.integrals[0]!).2
  let u := substAt Interp.complex env Toolkit.rubi322r5Nondeg.substs Toolkit.rubi322r5Nondeg.x Toolkit.rubi322r5Nondeg.integrals[0]!.1 (-1)
  let slope := eval Interp.complex (Function.update env Toolkit.rubi322r5Nondeg.x u) H
  let Φ : String → ℂ → ℂ := fun _ x => slope*x
  refine not_antiderivSubstHolds_result (I:=Interp.complex) env (-1) ?_ ?_ Φ ?_ ?_
  · rnorm [Toolkit.rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.complex,env,im3,im2,im,iz,io,i2,i3]
  · have hp : ∀ᶠ x in 𝓝 ((-1):ℂ), 2+x ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : (2:ℂ)+(-1)≠0)
    filter_upwards [hp] with x hx
    rnorm [Toolkit.rubi322r5Nondeg,Defined,eval,Interp.complex,env,im3,im2,im,iz,io,i2,i3,hx]
  · intro j hj
    have eqj : j = Toolkit.rubi322r5Nondeg.integrals[0]! := (List.mem_singleton.mp hj)
    subst j
    exact linear_deriv (K:=ℂ) slope u
  · rnorm [Toolkit.rubi322r5Nondeg,Defined,eval,Interp.complex,substEnv,substAt,env,Φ,im3,im2,im,iz,io,i2,i3]

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- Use the constant affine ratios. The evaluated coordinate can vanish. -/
def rule5_nondegenerate_proposal : CRule :=
  { Toolkit.rubi322r5Nondeg with result :=
      (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))) (.pow (.app2 .mul (.var "g") (.pow (.var "b") (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "i") (.pow (.var "d") (.int (-1)))) (.var "q"))) (.var "I1")) }

theorem rubi322r5Nondeg_constant_real : rule5_nondegenerate_proposal.Holds .real := by
  apply chain rule5_nondegenerate_proposal.body (rule5_nondegenerate_proposal.integrals[0]!).2 (rule5_nondegenerate_proposal.substs[0]!).2
    (coefficient rule5_nondegenerate_proposal.result) (by decide) (by decide)
  intro env hc t hF
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  rcases hvm : intValue? (env "m") with _ | m
  · have hp := hF.self_of_nhds
    rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Defined,eval,Interp.real,im2,im,io,i2,hvm] at hp
  rcases hvq : intValue? (env "q") with _ | q
  · have hp := hF.self_of_nhds
    rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq] at hp
  rcases hvn : intValue? (env "n") with _ | n
  · have hp := hF.self_of_nhds
    rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn] at hp
  rcases hvp : intValue? (env "p") with _ | p
  · have hp := hF.self_of_nhds
    rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at hp
  have g0 := hc _ (show rule5_nondegenerate_proposal.conditions[0]! ∈ rule5_nondegenerate_proposal.conditions by simp [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg])
  rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g0
  have g1 := hc _ (show rule5_nondegenerate_proposal.conditions[1]! ∈ rule5_nondegenerate_proposal.conditions by simp [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg])
  rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g1
  have g2 := hc _ (show rule5_nondegenerate_proposal.conditions[2]! ∈ rule5_nondegenerate_proposal.conditions by simp [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg])
  rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g2
  have g5 := hc _ (show rule5_nondegenerate_proposal.conditions[4]! ∈ rule5_nondegenerate_proposal.conditions by simp [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg])
  rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g5
  have g6 := hc _ (show rule5_nondegenerate_proposal.conditions[5]! ∈ rule5_nondegenerate_proposal.conditions by simp [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg])
  rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g6
  have sum := hc _ (show rule5_nondegenerate_proposal.conditions[3]! ∈ rule5_nondegenerate_proposal.conditions by simp [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg])
  rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at sum
  have em := (intValue?_eq _ _).mp hvm
  have eq := (intValue?_eq _ _).mp hvq
  have en := (intValue?_eq _ _).mp hvn
  have ep := (intValue?_eq _ _).mp hvp
  have zero : m+q+2=0 := by rw [em,eq] at sum; exact_mod_cast sum
  have neg : m+q+1= -1 := by omega
  have isum : intValue? (env "m"+env "q"+1) = some (m+q+1) := (intValue?_eq _ _).mpr (by rw [em,eq]; push_cast; ring)
  have isum2 : intValue? (env "m"+env "q"+2) = some (m+q+2) := (intValue?_eq _ _).mpr (by rw [em,eq]; push_cast; ring)
  have pt := hF.self_of_nhds
  rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,coefficient,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn,hvp,isum,isum2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let g := env "g"
  let h := env "h"
  let i := env "i"
  let A := env "A"
  let B := env "B"
  let D (x : ℝ) := c+d*x
  let U (x : ℝ) := (a+b*x)*(D x)⁻¹
  let H (u : ℝ) := b-d*u
  let N := b*c-a*d
  let G := g*b⁻¹
  let J := i*d⁻¹
  let L (u : ℝ) := (A + B*Real.log (e*u^n))^p
  change N≠0 at g0
  change b*f+ -(a*g)=0 at g1
  change d*h+ -(c*i)=0 at g2
  change b≠0 at g5
  change d≠0 at g6
  have dn : D t≠0 := pt.2.1.1.1
  obtain ⟨hN,hu,der,inverse,hinv⟩ := Final322Mobius.chart a b c d t dn g0
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have transfer (C : ℝ → Prop) (h : ∀ᶠ x in 𝓝 t,C (U x)) : ∀ᶠ u in 𝓝 (U t), C u := by
    filter_upwards [inverse.eventually h,hinv] with u hh hi
    exact hi.1 ▸ hh
  have idF : f+g*t=(G*U t)*D t := by
    dsimp only [G,U]; field_simp [dn,g5]; clear * - g1; grobner
  have idJ : h+i*t=J*D t := by
    dsimp only [J,D]; field_simp [g6]; clear * - g2; grobner
  have gm (hm : m<0) : g≠0 ∧ U t≠0 := by
    have nz := pt.1.1 hm
    change f+g*t≠0 at nz
    rw [idF] at nz
    constructor
    · intro hz; exact nz (by simp [G,hz])
    · intro hz; exact nz (by simp [hz])
  have iq (hq : q<0) : i≠0 := by
    have nz := pt.1.2 hq
    change h+i*t≠0 at nz
    rw [idJ] at nz
    intro hz; exact nz (by simp [J,hz])
  have htN (hn : n<0) : U t≠0 := mul_ne_zero ((pt.2.1.1.2 hn).1) (inv_ne_zero dn)
  have hmN (hm : m<0) := continuousAt_id.eventually_ne (gm hm).2
  have hnN (hn : n<0) := continuousAt_id.eventually_ne (htN hn)
  have hlog := transfer (fun x => 0 < e*x^n) hF.2.1.2
  have hpN (hj : p<0) := transfer (fun u => A+B*Real.log (e*u^n)≠0) (hF.2.2 hj)
  have hden : ∀ᶠ u in 𝓝 (U t), (H u)^(m+q+2)≠0 := nearH.mono fun u nz => zpow_ne_zero _ nz
  have identity : (f+g*t)^m*(h+i*t)^q*L (U t) =
    N^(m+q+1)*G^m*J^q*((U t)^m*L (U t)*((H (U t))^(m+q+2))⁻¹)*(N*(D t^2)⁻¹) := by
    rw [idF,idJ,← hN]
    simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
    field_simp [hu,dn,zpow_ne_zero m hu,zpow_ne_zero q hu]
  refine ⟨⟨⟨g0,g5,fun hm => ⟨(gm hm).1,g5⟩⟩,g6,fun hq => ⟨iq hq,g6⟩⟩,
    hF.2.1.1.1, ⟨hmN,⟨hnN,hlog⟩,hpN⟩,_,der,?_⟩
  change (f+g*t)^m*(h+i*t)^q*L (U t) = N⁻¹*G^m*J^q*((U t)^m*L (U t))*(N*(D t^2)⁻¹)
  simpa only [neg,zero,zpow_neg_one,zpow_zero,inv_one,mul_one] using identity

theorem rubi322r5Nondeg_constant_complex : rule5_nondegenerate_proposal.Holds .complex := by
  apply chain rule5_nondegenerate_proposal.body (rule5_nondegenerate_proposal.integrals[0]!).2 (rule5_nondegenerate_proposal.substs[0]!).2
    (coefficient rule5_nondegenerate_proposal.result) (by decide) (by decide)
  intro env hc t hF
  have im2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  rcases hvm : intValue? (env "m") with _ | m
  · have hp := hF.self_of_nhds
    rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Defined,eval,Interp.complex,im2,im,io,i2,hvm] at hp
  rcases hvq : intValue? (env "q") with _ | q
  · have hp := hF.self_of_nhds
    rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq] at hp
  rcases hvn : intValue? (env "n") with _ | n
  · have hp := hF.self_of_nhds
    rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn] at hp
  rcases hvp : intValue? (env "p") with _ | p
  · have hp := hF.self_of_nhds
    rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at hp
  have g0 := hc _ (show rule5_nondegenerate_proposal.conditions[0]! ∈ rule5_nondegenerate_proposal.conditions by simp [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg])
  rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g0
  have g1 := hc _ (show rule5_nondegenerate_proposal.conditions[1]! ∈ rule5_nondegenerate_proposal.conditions by simp [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg])
  rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g1
  have g2 := hc _ (show rule5_nondegenerate_proposal.conditions[2]! ∈ rule5_nondegenerate_proposal.conditions by simp [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg])
  rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g2
  have g5 := hc _ (show rule5_nondegenerate_proposal.conditions[4]! ∈ rule5_nondegenerate_proposal.conditions by simp [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg])
  rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g5
  have g6 := hc _ (show rule5_nondegenerate_proposal.conditions[5]! ∈ rule5_nondegenerate_proposal.conditions by simp [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg])
  rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g6
  have sum := hc _ (show rule5_nondegenerate_proposal.conditions[3]! ∈ rule5_nondegenerate_proposal.conditions by simp [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg])
  rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.complex,im,i2] at sum
  have em := (intValue?_eq _ _).mp hvm
  have eq := (intValue?_eq _ _).mp hvq
  have en := (intValue?_eq _ _).mp hvn
  have ep := (intValue?_eq _ _).mp hvp
  have zero : m+q+2=0 := by rw [em,eq] at sum; exact_mod_cast sum
  have neg : m+q+1= -1 := by omega
  have isum : intValue? (env "m"+env "q"+1) = some (m+q+1) := (intValue?_eq _ _).mpr (by rw [em,eq]; push_cast; ring)
  have isum2 : intValue? (env "m"+env "q"+2) = some (m+q+2) := (intValue?_eq _ _).mpr (by rw [em,eq]; push_cast; ring)
  have pt := hF.self_of_nhds
  rnorm [rule5_nondegenerate_proposal,Toolkit.rubi322r5Nondeg,coefficient,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn,hvp,isum,isum2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let g := env "g"
  let h := env "h"
  let i := env "i"
  let A := env "A"
  let B := env "B"
  let D (x : ℂ) := c+d*x
  let U (x : ℂ) := (a+b*x)*(D x)⁻¹
  let H (u : ℂ) := b-d*u
  let N := b*c-a*d
  let G := g*b⁻¹
  let J := i*d⁻¹
  let L (u : ℂ) := (A + B*Complex.log (e*u^n))^p
  change N≠0 at g0
  change b*f+ -(a*g)=0 at g1
  change d*h+ -(c*i)=0 at g2
  change b≠0 at g5
  change d≠0 at g6
  have dn : D t≠0 := pt.2.1.1.1
  obtain ⟨hN,hu,der,inverse,hinv⟩ := Final322Mobius.chart a b c d t dn g0
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have transfer (C : ℂ → Prop) (h : ∀ᶠ x in 𝓝 t,C (U x)) : ∀ᶠ u in 𝓝 (U t), C u := by
    filter_upwards [inverse.eventually h,hinv] with u hh hi
    exact hi.1 ▸ hh
  have idF : f+g*t=(G*U t)*D t := by
    dsimp only [G,U]; field_simp [dn,g5]; clear * - g1; grobner
  have idJ : h+i*t=J*D t := by
    dsimp only [J,D]; field_simp [g6]; clear * - g2; grobner
  have gm (hm : m<0) : g≠0 ∧ U t≠0 := by
    have nz := pt.1.1 hm
    change f+g*t≠0 at nz
    rw [idF] at nz
    constructor
    · intro hz; exact nz (by simp [G,hz])
    · intro hz; exact nz (by simp [hz])
  have iq (hq : q<0) : i≠0 := by
    have nz := pt.1.2 hq
    change h+i*t≠0 at nz
    rw [idJ] at nz
    intro hz; exact nz (by simp [J,hz])
  have htN (hn : n<0) : U t≠0 := mul_ne_zero ((pt.2.1.1.2 hn).1) (inv_ne_zero dn)
  have hmN (hm : m<0) := continuousAt_id.eventually_ne (gm hm).2
  have hnN (hn : n<0) := continuousAt_id.eventually_ne (htN hn)
  have hlog := transfer (fun x => x^n≠0) hF.2.1.2.2
  have hpN (hj : p<0) := transfer (fun u => A+B*Complex.log (e*u^n)≠0) (hF.2.2 hj)
  have hden : ∀ᶠ u in 𝓝 (U t), (H u)^(m+q+2)≠0 := nearH.mono fun u nz => zpow_ne_zero _ nz
  have identity : (f+g*t)^m*(h+i*t)^q*L (U t) =
    N^(m+q+1)*G^m*J^q*((U t)^m*L (U t)*((H (U t))^(m+q+2))⁻¹)*(N*(D t^2)⁻¹) := by
    rw [idF,idJ,← hN]
    simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
    field_simp [hu,dn,zpow_ne_zero m hu,zpow_ne_zero q hu]
  refine ⟨⟨⟨g0,g5,fun hm => ⟨(gm hm).1,g5⟩⟩,g6,fun hq => ⟨iq hq,g6⟩⟩,
    hF.2.1.1.1, ⟨hmN,⟨hnN,pt.2.1.2.1,hlog⟩,hpN⟩,_,der,?_⟩
  change (f+g*t)^m*(h+i*t)^q*L (U t) = N⁻¹*G^m*J^q*((U t)^m*L (U t))*(N*(D t^2)⁻¹)
  simpa only [neg,zero,zpow_neg_one,zpow_zero,inv_one,mul_one] using identity

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_3_2_2_r3 with non-degeneracy conditions (numerically checked) -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_3_2_2_r3_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))) (.pow (.app2 .mul (.var "g") (.pow (.var "b") (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "i") (.pow (.var "d") (.int (-1)))) (.var "q"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "A", "B", "n", "p", "m", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19065
  description := "RUBI 3.2.2 #3"
  provenance := migrated "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:3" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#3"

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := by
  apply chain rule3_nondegenerate.body (rule3_nondegenerate.integrals[0]!).2 (rule3_nondegenerate.substs[0]!).2
    (coefficient rule3_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  rcases hvm : intValue? (env "m") with _ | m
  · have hp := hF.self_of_nhds
    rnorm [rule3_nondegenerate,Defined,eval,Interp.real,im2,im,io,i2,hvm] at hp
  rcases hvq : intValue? (env "q") with _ | q
  · have hp := hF.self_of_nhds
    rnorm [rule3_nondegenerate,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq] at hp
  rcases hvn : intValue? (env "n") with _ | n
  · have hp := hF.self_of_nhds
    rnorm [rule3_nondegenerate,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn] at hp
  rcases hvp : intValue? (env "p") with _ | p
  · have hp := hF.self_of_nhds
    rnorm [rule3_nondegenerate,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at hp
  have g0 := hc _ (show rule3_nondegenerate.conditions[0]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate])
  rnorm [rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g0
  have g1 := hc _ (show rule3_nondegenerate.conditions[1]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate])
  rnorm [rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g1
  have g2 := hc _ (show rule3_nondegenerate.conditions[2]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate])
  rnorm [rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g2
  have g5 := hc _ (show rule3_nondegenerate.conditions[5]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate])
  rnorm [rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g5
  have g6 := hc _ (show rule3_nondegenerate.conditions[6]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate])
  rnorm [rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g6
  have em := (intValue?_eq _ _).mp hvm
  have eq := (intValue?_eq _ _).mp hvq
  have en := (intValue?_eq _ _).mp hvn
  have ep := (intValue?_eq _ _).mp hvp
  have isum : intValue? (env "m"+env "q"+1) = some (m+q+1) := (intValue?_eq _ _).mpr (by rw [em,eq]; push_cast; ring)
  have isum2 : intValue? (env "m"+env "q"+2) = some (m+q+2) := (intValue?_eq _ _).mpr (by rw [em,eq]; push_cast; ring)
  have pt := hF.self_of_nhds
  rnorm [rule3_nondegenerate,coefficient,Defined,eval,Interp.real,im2,im,io,i2,hvm,hvq,hvn,hvp,isum,isum2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let g := env "g"
  let h := env "h"
  let i := env "i"
  let A := env "A"
  let B := env "B"
  let D (x : ℝ) := c+d*x
  let U (x : ℝ) := (a+b*x)*(D x)⁻¹
  let H (u : ℝ) := b-d*u
  let N := b*c-a*d
  let G := g*b⁻¹
  let J := i*d⁻¹
  let L (u : ℝ) := (A + B*Real.log (e*u^n))^p
  change N≠0 at g0
  change b*f+ -(a*g)=0 at g1
  change d*h+ -(c*i)=0 at g2
  change b≠0 at g5
  change d≠0 at g6
  have dn : D t≠0 := pt.2.1.1.1
  obtain ⟨hN,hu,der,inverse,hinv⟩ := Final322Mobius.chart a b c d t dn g0
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have transfer (C : ℝ → Prop) (h : ∀ᶠ x in 𝓝 t,C (U x)) : ∀ᶠ u in 𝓝 (U t), C u := by
    filter_upwards [inverse.eventually h,hinv] with u hh hi
    exact hi.1 ▸ hh
  have idF : f+g*t=(G*U t)*D t := by
    dsimp only [G,U]; field_simp [dn,g5]; clear * - g1; grobner
  have idJ : h+i*t=J*D t := by
    dsimp only [J,D]; field_simp [g6]; clear * - g2; grobner
  have gm (hm : m<0) : g≠0 ∧ U t≠0 := by
    have nz := pt.1.1 hm
    change f+g*t≠0 at nz
    rw [idF] at nz
    constructor
    · intro hz; exact nz (by simp [G,hz])
    · intro hz; exact nz (by simp [hz])
  have iq (hq : q<0) : i≠0 := by
    have nz := pt.1.2 hq
    change h+i*t≠0 at nz
    rw [idJ] at nz
    intro hz; exact nz (by simp [J,hz])
  have htN (hn : n<0) : U t≠0 := mul_ne_zero ((pt.2.1.1.2 hn).1) (inv_ne_zero dn)
  have hmN (hm : m<0) := continuousAt_id.eventually_ne (gm hm).2
  have hnN (hn : n<0) := continuousAt_id.eventually_ne (htN hn)
  have hlog := transfer (fun x => 0 < e*x^n) hF.2.1.2
  have hpN (hj : p<0) := transfer (fun u => A+B*Real.log (e*u^n)≠0) (hF.2.2 hj)
  have hden : ∀ᶠ u in 𝓝 (U t), (H u)^(m+q+2)≠0 := nearH.mono fun u nz => zpow_ne_zero _ nz
  refine ⟨⟨⟨fun _ => g0,g5,fun hm => ⟨(gm hm).1,g5⟩⟩,g6,fun hq => ⟨iq hq,g6⟩⟩,
    hF.2.1.1.1, ⟨⟨hmN,⟨hnN,hlog⟩,hpN⟩,fun _ => nearH,hden⟩,_,der,?_⟩
  change (f+g*t)^m*(h+i*t)^q*L (U t) =
    N^(m+q+1)*G^m*J^q*((U t)^m*L (U t)*((H (U t))^(m+q+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [idF,idJ,← hN]
  simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
  field_simp [hu,dn,zpow_ne_zero m hu,zpow_ne_zero q hu]

theorem rule3_nondegenerate_complex : rule3_nondegenerate.Holds .complex := by
  apply chain rule3_nondegenerate.body (rule3_nondegenerate.integrals[0]!).2 (rule3_nondegenerate.substs[0]!).2
    (coefficient rule3_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  rcases hvm : intValue? (env "m") with _ | m
  · have hp := hF.self_of_nhds
    rnorm [rule3_nondegenerate,Defined,eval,Interp.complex,im2,im,io,i2,hvm] at hp
  rcases hvq : intValue? (env "q") with _ | q
  · have hp := hF.self_of_nhds
    rnorm [rule3_nondegenerate,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq] at hp
  rcases hvn : intValue? (env "n") with _ | n
  · have hp := hF.self_of_nhds
    rnorm [rule3_nondegenerate,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn] at hp
  rcases hvp : intValue? (env "p") with _ | p
  · have hp := hF.self_of_nhds
    rnorm [rule3_nondegenerate,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at hp
  have g0 := hc _ (show rule3_nondegenerate.conditions[0]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate])
  rnorm [rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g0
  have g1 := hc _ (show rule3_nondegenerate.conditions[1]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate])
  rnorm [rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g1
  have g2 := hc _ (show rule3_nondegenerate.conditions[2]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate])
  rnorm [rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g2
  have g5 := hc _ (show rule3_nondegenerate.conditions[5]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate])
  rnorm [rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g5
  have g6 := hc _ (show rule3_nondegenerate.conditions[6]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate])
  rnorm [rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g6
  have em := (intValue?_eq _ _).mp hvm
  have eq := (intValue?_eq _ _).mp hvq
  have en := (intValue?_eq _ _).mp hvn
  have ep := (intValue?_eq _ _).mp hvp
  have isum : intValue? (env "m"+env "q"+1) = some (m+q+1) := (intValue?_eq _ _).mpr (by rw [em,eq]; push_cast; ring)
  have isum2 : intValue? (env "m"+env "q"+2) = some (m+q+2) := (intValue?_eq _ _).mpr (by rw [em,eq]; push_cast; ring)
  have pt := hF.self_of_nhds
  rnorm [rule3_nondegenerate,coefficient,Defined,eval,Interp.complex,im2,im,io,i2,hvm,hvq,hvn,hvp,isum,isum2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let g := env "g"
  let h := env "h"
  let i := env "i"
  let A := env "A"
  let B := env "B"
  let D (x : ℂ) := c+d*x
  let U (x : ℂ) := (a+b*x)*(D x)⁻¹
  let H (u : ℂ) := b-d*u
  let N := b*c-a*d
  let G := g*b⁻¹
  let J := i*d⁻¹
  let L (u : ℂ) := (A + B*Complex.log (e*u^n))^p
  change N≠0 at g0
  change b*f+ -(a*g)=0 at g1
  change d*h+ -(c*i)=0 at g2
  change b≠0 at g5
  change d≠0 at g6
  have dn : D t≠0 := pt.2.1.1.1
  obtain ⟨hN,hu,der,inverse,hinv⟩ := Final322Mobius.chart a b c d t dn g0
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have transfer (C : ℂ → Prop) (h : ∀ᶠ x in 𝓝 t,C (U x)) : ∀ᶠ u in 𝓝 (U t), C u := by
    filter_upwards [inverse.eventually h,hinv] with u hh hi
    exact hi.1 ▸ hh
  have idF : f+g*t=(G*U t)*D t := by
    dsimp only [G,U]; field_simp [dn,g5]; clear * - g1; grobner
  have idJ : h+i*t=J*D t := by
    dsimp only [J,D]; field_simp [g6]; clear * - g2; grobner
  have gm (hm : m<0) : g≠0 ∧ U t≠0 := by
    have nz := pt.1.1 hm
    change f+g*t≠0 at nz
    rw [idF] at nz
    constructor
    · intro hz; exact nz (by simp [G,hz])
    · intro hz; exact nz (by simp [hz])
  have iq (hq : q<0) : i≠0 := by
    have nz := pt.1.2 hq
    change h+i*t≠0 at nz
    rw [idJ] at nz
    intro hz; exact nz (by simp [J,hz])
  have htN (hn : n<0) : U t≠0 := mul_ne_zero ((pt.2.1.1.2 hn).1) (inv_ne_zero dn)
  have hmN (hm : m<0) := continuousAt_id.eventually_ne (gm hm).2
  have hnN (hn : n<0) := continuousAt_id.eventually_ne (htN hn)
  have hlog := transfer (fun x => x^n≠0) hF.2.1.2.2
  have hpN (hj : p<0) := transfer (fun u => A+B*Complex.log (e*u^n)≠0) (hF.2.2 hj)
  have hden : ∀ᶠ u in 𝓝 (U t), (H u)^(m+q+2)≠0 := nearH.mono fun u nz => zpow_ne_zero _ nz
  refine ⟨⟨⟨fun _ => g0,g5,fun hm => ⟨(gm hm).1,g5⟩⟩,g6,fun hq => ⟨iq hq,g6⟩⟩,
    hF.2.1.1.1, ⟨⟨hmN,⟨hnN,pt.2.1.2.1,hlog⟩,hpN⟩,fun _ => nearH,hden⟩,_,der,?_⟩
  change (f+g*t)^m*(h+i*t)^q*L (U t) =
    N^(m+q+1)*G^m*J^q*((U t)^m*L (U t)*((H (U t))^(m+q+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [idF,idJ,← hN]
  simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
  field_simp [hu,dn,zpow_ne_zero m hu,zpow_ne_zero q hu]

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- The original coefficient includes g/b. Extend the rule conditions with b ≠ 0. -/
def rule4_nondegenerate_proposal : CRule :=
  { Toolkit.rubi322r4Nondeg with conditions := Toolkit.rubi322r4Nondeg.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rubi322r4Nondeg_guarded_real : rule4_nondegenerate_proposal.Holds .real := by
  intro env hc t hF
  have incl : ∀ c ∈ rule3_nondegenerate.conditions,c ∈ rule4_nondegenerate_proposal.conditions := by
    intro c h
    simp only [rule3_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rule4_nondegenerate_proposal,Toolkit.rubi322r4Nondeg]
  have hc₃ : ∀ c ∈ rule3_nondegenerate.conditions,c.Holds Interp.real env := fun c h => hc c (incl c h)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have g0 := hc _ (show rule4_nondegenerate_proposal.conditions[0]! ∈ rule4_nondegenerate_proposal.conditions by simp [rule4_nondegenerate_proposal,Toolkit.rubi322r4Nondeg])
  rnorm [rule4_nondegenerate_proposal,Toolkit.rubi322r4Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g0
  have g1 := hc _ (show rule4_nondegenerate_proposal.conditions[1]! ∈ rule4_nondegenerate_proposal.conditions by simp [rule4_nondegenerate_proposal,Toolkit.rubi322r4Nondeg])
  rnorm [rule4_nondegenerate_proposal,Toolkit.rubi322r4Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g1
  have g2 := hc _ (show rule4_nondegenerate_proposal.conditions[2]! ∈ rule4_nondegenerate_proposal.conditions by simp [rule4_nondegenerate_proposal,Toolkit.rubi322r4Nondeg])
  rnorm [rule4_nondegenerate_proposal,Toolkit.rubi322r4Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g2
  rcases hvm : intValue? (env "m") with _ | m
  · have hp := hF.self_of_nhds
    rnorm [rule4_nondegenerate_proposal,Toolkit.rubi322r4Nondeg,Defined,eval,Interp.real,im,i2,hvm] at hp
  rcases hvq : intValue? (env "q") with _ | q
  · have hp := hF.self_of_nhds
    rnorm [rule4_nondegenerate_proposal,Toolkit.rubi322r4Nondeg,Defined,eval,Interp.real,im,i2,hvm,hvq] at hp
  rcases hvn : intValue? (env "n") with _ | n
  · have hp := hF.self_of_nhds
    rnorm [rule4_nondegenerate_proposal,Toolkit.rubi322r4Nondeg,Defined,eval,Interp.real,im,i2,hvm,hvq,hvn] at hp
  rcases hvp : intValue? (env "p") with _ | p
  · have hp := hF.self_of_nhds
    rnorm [rule4_nondegenerate_proposal,Toolkit.rubi322r4Nondeg,Defined,eval,Interp.real,im,i2,hvm,hvq,hvn,hvp] at hp
  have en := (intValue?_eq _ _).mp hvn
  have epn : 0<n := by rw [en] at g2; exact_mod_cast g2
  have emn : env "mn" = (-n:ℤ) := by push_cast; linarith only [en,g0]
  have hmn := (intValue?_eq _ _).mpr emn
  have compare (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rule4_nondegenerate_proposal.body) :
      Defined Interp.real (Function.update env "x" v) rule3_nondegenerate.body ∧
      eval Interp.real (Function.update env "x" v) rule3_nondegenerate.body =
        eval Interp.real (Function.update env "x" v) rule4_nondegenerate_proposal.body := by
    rnorm [rule4_nondegenerate_proposal,Toolkit.rubi322r4Nondeg,rule3_nondegenerate,Defined,eval,Interp.real,im,i2,hvm,hvq,hvn,hvp,hmn] at hv ⊢
    have argument : env "e" * ((env "a"+env "b"*v)*(env "c"+env "d"*v)⁻¹)^n =
        env "e" * (env "a"+env "b"*v)^n * ((env "c"+env "d"*v)^n)⁻¹ := by
      rw [mul_zpow,inv_zpow]; ring
    rw [argument]
    exact ⟨⟨hv.1,⟨⟨hv.2.1.1.2 epn,fun hn => ⟨hv.2.1.1.1 hn,hv.2.1.1.2 epn⟩⟩,hv.2.1.2⟩,hv.2.2⟩,Or.inl rfl⟩
  have hF₃ : ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) rule3_nondegenerate.body :=
    hF.mono fun v hv => (compare v hv).1
  obtain ⟨hinner,hres⟩ := rule3_nondegenerate_real env hc₃ t hF₃
  refine ⟨hinner,fun Φ hΦ => ?_⟩
  obtain ⟨hD,hDer⟩ := hres Φ hΦ
  exact ⟨hD,(compare t hF.self_of_nhds).2 ▸ hDer⟩

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_3_2_2_r7 with non-degeneracy conditions (numerically checked) -/
def rule8_nondegenerate : CRule where
  id := "integration.rubi_3_2_2_r7_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .mul (.var "i") (.pow (.var "d") (.int (-1)))) (.var "q"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g")))) (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "A", "B", "n", "m", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19322
  description := "RUBI 3.2.2 #7"
  provenance := migrated "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:7" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#7"

end

section
attribute [local simp] _root_.OSR.Toolkit.final322LateR7_rdTwo _root_.OSR.Toolkit.final322LateR7_rdNeg _root_.OSR.Toolkit.final322LateR7_rd
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule8_nondegenerate_real : rule8_nondegenerate.Holds .real := by
  apply chain rule8_nondegenerate.body (rule8_nondegenerate.integrals[0]!).2 (rule8_nondegenerate.substs[0]!).2 (coefficient rule8_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rn [rule8_nondegenerate,Cond.Holds,Defined,eval,Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rn [rule8_nondegenerate,Cond.Holds,Defined,eval,Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  rcases hq : intValue? (env "q") with _|kq
  · have ht := hF.self_of_nhds
    rn [rule8_nondegenerate,Cond.Holds,Defined,eval,Interp.real, hq] at ht
  have eq := (intValue?_eq _ _).1 hq
  rcases hp : intValue? (env "p") with _|kp
  · have ht := hF.self_of_nhds
    rn [rule8_nondegenerate,Cond.Holds,Defined,eval,Interp.real, hp] at ht
  have ep := (intValue?_eq _ _).1 hp
  have gN := hc _ (show rule8_nondegenerate.conditions[0]! ∈ rule8_nondegenerate.conditions by simp [rule8_nondegenerate])
  rn [rule8_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gN
  have gp := hc _ (show rule8_nondegenerate.conditions[4]! ∈ rule8_nondegenerate.conditions by simp [rule8_nondegenerate])
  rn [rule8_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gp
  have gI := hc _ (show rule8_nondegenerate.conditions[5]! ∈ rule8_nondegenerate.conditions by simp [rule8_nondegenerate])
  rn [rule8_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gI
  have gd := hc _ (show rule8_nondegenerate.conditions[6]! ∈ rule8_nondegenerate.conditions by simp [rule8_nondegenerate])
  rn [rule8_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gd
  have iq : intValue? ((kq:ℝ)+1)=some (kq+1) := (intValue?_eq _ _).2 (by push_cast; rfl)
  have imq : intValue? (((km:ℝ)+kq)+2)=some (km+kq+2) := (intValue?_eq _ _).2 (by push_cast; rfl)
  let D := fun w:ℝ => env "c"+env "d"*w
  let X := fun w:ℝ => env "a"+env "b"*w
  let U := fun w:ℝ => X w*(D w)⁻¹
  let H := fun u:ℝ => env "b"+ -(env "d"*u)
  let N := env "b"*env "c"+ -(env "a"*env "d")
  let G := fun w:ℝ => env "f"+env "g"*w
  let L := fun u:ℝ => env "b"*env "f"+ -(env "a"*env "g")+ (env "c"*env "g"+ -(env "d"*env "f"))*u
  let A := fun w:ℝ => env "h"+env "i"*w
  have ht := hF.self_of_nhds
  rn [rule8_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at ht
  have dNear : ∀ᶠ w in 𝓝 t, D w≠0 := by
    filter_upwards [hF] with w hw
    rn [rule8_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at hw
    tauto
  have dn := dNear.self_of_nhds
  have no : N≠0 := gN
  obtain ⟨ch1,ch2,du,_,_⟩ := Final322Mobius.chart (env "a") (env "b") (env "c") (env "d") t dn (by simpa only [sub_eq_add_neg] using no)
  have eqH : H (U t)*D t=N := ch1
  have nzH : H (U t)≠0 := ch2
  have der : HasDerivAt U (N*(D t^2)⁻¹) t := du
  have eqL : L (U t) = G t*H (U t) := by
    dsimp only [L,G,H,U]; field_simp [dn]; dsimp [D,X]; ring
  have eqA : A t = (env "i"*(env "d")⁻¹)*D t := by
    dsimp [A,D]; field_simp [gd]; linear_combination gI
  have iGuard : kq<0 → env "i"≠0 := by
    intro neg hz
    have hh : A t≠0 := (by tauto : kq<0 → A t≠0) neg
    apply hh; rw [eqA,hz]; simp
  have nearH := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne nzH
  have nearL : km<0 → ∀ᶠ u in 𝓝 (U t), L u≠0 := fun neg =>
    (show Continuous L by dsimp [L]; fun_prop).continuousAt.eventually_ne (by rw [eqL]; exact mul_ne_zero ((by tauto : km<0 → G t≠0) neg) nzH)
  have logpos : 0 < env "e"*(U t)^kn := by tauto
  have zGuard : kn<0 → U t≠0 := by
    intro ng hz
    have z := logpos
    rw [hz, zero_zpow _ (by omega : kn≠0),mul_zero] at z
    exact (lt_irrefl _ z)
  have contpow : ContinuousAt (fun u:ℝ => u^kn) (U t) :=
    continuousAt_zpow₀ (U t) kn (by by_cases z : U t = 0; exact Or.inr (by by_contra! hk; exact zGuard hk z); exact Or.inl z)
  have nearLog : ∀ᶠ u in 𝓝 (U t), 0<env "e"*u^kn :=
    (show ContinuousAt (fun u:ℝ => env "e"*u^kn) (U t) from continuousAt_const.mul contpow).tendsto.eventually (lt_mem_nhds logpos)
  have nearI : kn<0 → ∀ᶠ u in 𝓝 (U t), u≠0 := fun neg => eventually_ne_nhds (zGuard neg)
  rn [rule8_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep,coefficient,iq,imq]
  refine ⟨⟨fun _ => no,gd,fun h => ⟨iGuard h,gd⟩⟩,dNear,
    ⟨⟨nearL,⟨nearI,nearLog⟩,fun h => False.elim (by omega)⟩,fun _ => nearH,nearH.mono (fun _ h => zpow_ne_zero _ h)⟩,_,der,?_⟩
  let Y := (env "A"+env "B"*Real.log (env "e"*(U t)^kn))^kp
  change G t^km*A t^kq*Y = N^(kq+1)*(env "i"*(env "d")⁻¹)^kq*((L (U t)^km*Y)*(H (U t)^(km+kq+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [eqA,eqL]
  exact Final322Late.affinePowers _ _ _ _ _ _ km kq dn nzH eqH

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_3_2_2_r8 with non-degeneracy conditions (numerically checked) -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_3_2_2_r8_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:8"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .mul (.var "i") (.pow (.var "d") (.int (-1)))) (.var "q"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g")))) (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "A", "B", "n", "m", "mn", "p", "q"]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19066
  description := "RUBI 3.2.2 #8"
  provenance := migrated "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:8" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#8"

end

section
attribute [local simp] _root_.OSR.Toolkit.final322LateR8_rdTwo _root_.OSR.Toolkit.final322LateR8_rdNeg _root_.OSR.Toolkit.final322LateR8_rd
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

set_option maxHeartbeats 450000 in
theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := by
  apply chain rule9_nondegenerate.body (rule9_nondegenerate.integrals[0]!).2 (rule9_nondegenerate.substs[0]!).2 (coefficient rule9_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rn [rule9_nondegenerate,Cond.Holds,Defined,eval,Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rn [rule9_nondegenerate,Cond.Holds,Defined,eval,Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  rcases hq : intValue? (env "q") with _|kq
  · have ht := hF.self_of_nhds
    rn [rule9_nondegenerate,Cond.Holds,Defined,eval,Interp.real, hq] at ht
  have eq := (intValue?_eq _ _).1 hq
  rcases hp : intValue? (env "p") with _|kp
  · have ht := hF.self_of_nhds
    rn [rule9_nondegenerate,Cond.Holds,Defined,eval,Interp.real, hp] at ht
  have ep := (intValue?_eq _ _).1 hp
  have gnm := hc _ (show rule9_nondegenerate.conditions[0]! ∈ rule9_nondegenerate.conditions by simp [rule9_nondegenerate])
  rn [rule9_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gnm
  have gn := hc _ (show rule9_nondegenerate.conditions[2]! ∈ rule9_nondegenerate.conditions by simp [rule9_nondegenerate])
  rn [rule9_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gn
  have gN := hc _ (show rule9_nondegenerate.conditions[3]! ∈ rule9_nondegenerate.conditions by simp [rule9_nondegenerate])
  rn [rule9_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gN
  have gp := hc _ (show rule9_nondegenerate.conditions[7]! ∈ rule9_nondegenerate.conditions by simp [rule9_nondegenerate])
  rn [rule9_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gp
  have gI := hc _ (show rule9_nondegenerate.conditions[8]! ∈ rule9_nondegenerate.conditions by simp [rule9_nondegenerate])
  rn [rule9_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gI
  have gd := hc _ (show rule9_nondegenerate.conditions[9]! ∈ rule9_nondegenerate.conditions by simp [rule9_nondegenerate])
  rn [rule9_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep] at gd
  have emn : env "mn" = (-kn:ℤ) := by push_cast; linarith only [gnm]
  have imn : intValue? (-(kn:ℝ))=some (-kn) := (intValue?_eq _ _).2 (by push_cast; rfl)
  have iq : intValue? ((kq:ℝ)+1)=some (kq+1) := (intValue?_eq _ _).2 (by push_cast; rfl)
  have imq : intValue? (((km:ℝ)+kq)+2)=some (km+kq+2) := (intValue?_eq _ _).2 (by push_cast; rfl)
  let D := fun w:ℝ => env "c"+env "d"*w
  let X := fun w:ℝ => env "a"+env "b"*w
  let U := fun w:ℝ => X w*(D w)⁻¹
  let H := fun u:ℝ => env "b"+ -(env "d"*u)
  let N := env "b"*env "c"+ -(env "a"*env "d")
  let G := fun w:ℝ => env "f"+env "g"*w
  let L := fun u:ℝ => env "b"*env "f"+ -(env "a"*env "g")+ (env "c"*env "g"+ -(env "d"*env "f"))*u
  let A := fun w:ℝ => env "h"+env "i"*w
  have ht := hF.self_of_nhds
  rn [rule9_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep,emn,imn,gn] at ht
  have dNear : ∀ᶠ w in 𝓝 t, D w≠0 := by
    filter_upwards [hF] with w hw
    rn [rule9_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep,emn,imn,gn] at hw
    clear * - hw gn
    tauto
  have dn := dNear.self_of_nhds
  have no : N≠0 := gN
  obtain ⟨ch1,ch2,du,_,_⟩ := Final322Mobius.chart (env "a") (env "b") (env "c") (env "d") t dn (by simpa only [sub_eq_add_neg] using no)
  have eqH : H (U t)*D t=N := ch1
  have nzH : H (U t)≠0 := ch2
  have der : HasDerivAt U (N*(D t^2)⁻¹) t := du
  have eqL : L (U t) = G t*H (U t) := by
    dsimp only [L,G,H,U]; field_simp [dn]; dsimp [D,X]; ring
  have eqA : A t = (env "i"*(env "d")⁻¹)*D t := by
    dsimp [A,D]; field_simp [gd]; linear_combination gI
  have iGuard : kq<0 → env "i"≠0 := by
    intro neg hz
    have hh : A t≠0 := (by clear * - ht; tauto : kq<0 → A t≠0) neg
    apply hh; rw [eqA,hz]; simp
  have nearH := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne nzH
  have nearL : km<0 → ∀ᶠ u in 𝓝 (U t), L u≠0 := fun neg =>
    (show Continuous L by dsimp [L]; fun_prop).continuousAt.eventually_ne (by rw [eqL]; exact mul_ne_zero ((by clear * - ht; tauto : km<0 → G t≠0) neg) nzH)
  have logEq : env "e"*(X t)^kn*(D t)^(-kn)=env "e"*(U t)^kn := by dsimp [U]; rw [mul_zpow,inv_zpow,zpow_neg]; ring
  have logpos : 0 < env "e"*(U t)^kn := by rw [←logEq,zpow_neg]; clear * - ht; tauto
  have zGuard : kn<0 → U t≠0 := by
    intro ng hz
    have z := logpos
    rw [hz, zero_zpow _ (by omega : kn≠0),mul_zero] at z
    exact (lt_irrefl _ z)
  have contpow : ContinuousAt (fun u:ℝ => u^kn) (U t) :=
    continuousAt_zpow₀ (U t) kn (by by_cases z : U t = 0; exact Or.inr (by by_contra! hk; exact zGuard hk z); exact Or.inl z)
  have nearLog : ∀ᶠ u in 𝓝 (U t), 0<env "e"*u^kn :=
    (show ContinuousAt (fun u:ℝ => env "e"*u^kn) (U t) from continuousAt_const.mul contpow).tendsto.eventually (lt_mem_nhds logpos)
  have nearI : kn<0 → ∀ᶠ u in 𝓝 (U t), u≠0 := fun neg => eventually_ne_nhds (zGuard neg)
  rn [rule9_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em,en,eq,ep,emn,imn,gn,coefficient,iq,imq]
  refine ⟨⟨fun _ => no,gd,fun h => ⟨iGuard h,gd⟩⟩,dNear,
    ⟨⟨nearL,⟨nearI,nearLog⟩,fun h => False.elim (by omega)⟩,fun _ => nearH,nearH.mono (fun _ h => zpow_ne_zero _ h)⟩,_,der,?_⟩
  have conv : env "e"*(X t)^kn*((D t)^kn)⁻¹=env "e"*(U t)^kn := by simpa only [zpow_neg] using logEq
  rw [show env "e"*(env "a"+env "b"*t)^kn*((env "c"+env "d"*t)^kn)⁻¹ = _ from conv]
  let Y := (env "A"+env "B"*Real.log (env "e"*(U t)^kn))^kp
  change G t^km*A t^kq*Y = N^(kq+1)*(env "i"*(env "d")⁻¹)^kq*((L (U t)^km*Y)*(H (U t)^(km+kq+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [eqA,eqL]
  exact Final322Late.affinePowers _ _ _ _ _ _ km kq dn nzH eqH

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx16.rubi322r2_counterexample_complex). -/
theorem rule2_counterexample_complex : ¬ rule2.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule2.conditions rule2.body rule2.result rule2.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "A" then (1 : ℂ) else if s = "B" then (1 : ℂ) else if s = "a" then ((1 : ℂ) / 2) else if s = "b" then (-2 : ℂ) else if s = "c" then (1 : ℂ) else if s = "e" then ((1 : ℂ) / 2) else if s = "m" then (1 : ℂ) else if s = "mn" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else 0) (0 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "A" then (1 : ℂ) else if s = "B" then (1 : ℂ) else if s = "a" then ((1 : ℂ) / 2) else if s = "b" then (-2 : ℂ) else if s = "c" then (1 : ℂ) else if s = "e" then ((1 : ℂ) / 2) else if s = "m" then (1 : ℂ) else if s = "mn" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else 0) (0 : ℂ) rule2.body (by simp [rule2, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule2, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule2.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "A" then (1 : ℂ) else if s = "B" then (1 : ℂ) else if s = "a" then ((1 : ℂ) / 2) else if s = "b" then (-2 : ℂ) else if s = "c" then (1 : ℂ) else if s = "e" then ((1 : ℂ) / 2) else if s = "m" then (1 : ℂ) else if s = "mn" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else 0) "x" (0 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule2, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule2, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx31.rubi322r4_counterexample_complex). -/
theorem rule4_counterexample_complex : ¬ rule4.Holds .complex := by
  show ¬ AntiderivSubstHolds Interp.complex "x" rule4.conditions rule4.body rule4.result rule4.integrals rule4.substs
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
  refine not_antiderivSubstHolds_result (fun s => if s = "A" then (3 : ℂ) else if s = "a" then (-3 : ℂ) else if s = "b" then (4 : ℂ) else if s = "c" then ((1 : ℂ) / 2) else if s = "e" then (1 : ℂ) else if s = "h" then (-3 : ℂ) else if s = "m" then (1 : ℂ) else if s = "mn" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (-1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "A" then (3 : ℂ) else if s = "a" then (-3 : ℂ) else if s = "b" then (4 : ℂ) else if s = "c" then ((1 : ℂ) / 2) else if s = "e" then (1 : ℂ) else if s = "h" then (-3 : ℂ) else if s = "m" then (1 : ℂ) else if s = "mn" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (-1 : ℂ) else 0) (1 : ℂ) rule4.body (by simp [rule4, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule4, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule4.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "A" then (3 : ℂ) else if s = "a" then (-3 : ℂ) else if s = "b" then (4 : ℂ) else if s = "c" then ((1 : ℂ) / 2) else if s = "e" then (1 : ℂ) else if s = "h" then (-3 : ℂ) else if s = "m" then (1 : ℂ) else if s = "mn" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (-1 : ℂ) else 0) "x"
      (substAt Interp.complex (fun s => if s = "A" then (3 : ℂ) else if s = "a" then (-3 : ℂ) else if s = "b" then (4 : ℂ) else if s = "c" then ((1 : ℂ) / 2) else if s = "e" then (1 : ℂ) else if s = "h" then (-3 : ℂ) else if s = "m" then (1 : ℂ) else if s = "mn" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (-1 : ℂ) else 0) rule4.substs "x" h (1 : ℂ))))).getD 0)) ?_ ?_
  · simp [rule4, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule4, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, substEnv, substAt, List.lookup] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx31.rubi322r8_counterexample_complex). -/
theorem rule9_counterexample_complex : ¬ rule9.Holds .complex := by
  show ¬ AntiderivSubstHolds Interp.complex "x" rule9.conditions rule9.body rule9.result rule9.integrals rule9.substs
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
  refine not_antiderivSubstHolds_result (fun s => if s = "A" then (-3 : ℂ) else if s = "B" then (-3 : ℂ) else if s = "a" then (1 : ℂ) else if s = "b" then (3 : ℂ) else if s = "c" then (-1 : ℂ) else if s = "e" then (1 : ℂ) else if s = "h" then ((1 : ℂ) / 2) else if s = "mn" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (1 : ℂ) else 0) (-1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "A" then (-3 : ℂ) else if s = "B" then (-3 : ℂ) else if s = "a" then (1 : ℂ) else if s = "b" then (3 : ℂ) else if s = "c" then (-1 : ℂ) else if s = "e" then (1 : ℂ) else if s = "h" then ((1 : ℂ) / 2) else if s = "mn" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (1 : ℂ) else 0) (-1 : ℂ) rule9.body (by simp [rule9, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule9, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule9.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "A" then (-3 : ℂ) else if s = "B" then (-3 : ℂ) else if s = "a" then (1 : ℂ) else if s = "b" then (3 : ℂ) else if s = "c" then (-1 : ℂ) else if s = "e" then (1 : ℂ) else if s = "h" then ((1 : ℂ) / 2) else if s = "mn" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (1 : ℂ) else 0) "x"
      (substAt Interp.complex (fun s => if s = "A" then (-3 : ℂ) else if s = "B" then (-3 : ℂ) else if s = "a" then (1 : ℂ) else if s = "b" then (3 : ℂ) else if s = "c" then (-1 : ℂ) else if s = "e" then (1 : ℂ) else if s = "h" then ((1 : ℂ) / 2) else if s = "mn" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else if s = "p" then (1 : ℂ) else 0) rule9.substs "x" h (-1 : ℂ))))).getD 0)) ?_ ?_
  · simp [rule9, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule9, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule9, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, substEnv, substAt, List.lookup] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx31_cx_sqrt_eq_zero, Toolkit.lp62Cx31_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx31_cx_sqrt_2, Toolkit.lp62Cx31_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx31_cx_sqrt_3, Toolkit.lp62Cx31_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx31_cx_sqrt_4, Toolkit.lp62Cx31_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx31_cx_sqrt_5, Toolkit.lp62Cx31_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx31_cx_sqrt_6, Toolkit.lp62Cx31_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx31_cx_sqrt_7, Toolkit.lp62Cx31_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx31_cx_sqrt_8, Toolkit.lp62Cx31_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx31_cx_sqrt_9, Toolkit.lp62Cx31_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx31_cx_sqrt_10, Toolkit.lp62Cx31_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx31_cx_sqrt_11, Toolkit.lp62Cx31_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx31_cx_sqrt_12, Toolkit.lp62Cx31_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx32.rubi322r7_counterexample_complex). -/
theorem rule8_counterexample_complex : ¬ rule8.Holds .complex := by
  show ¬ AntiderivSubstHolds Interp.complex "x" rule8.conditions rule8.body rule8.result rule8.integrals rule8.substs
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
  refine not_antiderivSubstHolds_result (fun s => if s = "A" then (1 : ℂ) else if s = "B" then (-1 : ℂ) else if s = "b" then (-1 : ℂ) else if s = "c" then (2 : ℂ) else if s = "e" then (4 : ℂ) else if s = "f" then (1 : ℂ) else if s = "p" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "A" then (1 : ℂ) else if s = "B" then (-1 : ℂ) else if s = "b" then (-1 : ℂ) else if s = "c" then (2 : ℂ) else if s = "e" then (4 : ℂ) else if s = "f" then (1 : ℂ) else if s = "p" then (1 : ℂ) else 0) (1 : ℂ) rule8.body (by simp [rule8, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx32_cx_sqrt_eq_zero, Toolkit.lp62Cx32_cx_sqrt_one, Toolkit.lp62Cx32_cx_sqrt_2, Toolkit.lp62Cx32_cx_sqrt_inv_2, Toolkit.lp62Cx32_cx_sqrt_3, Toolkit.lp62Cx32_cx_sqrt_inv_3, Toolkit.lp62Cx32_cx_sqrt_4, Toolkit.lp62Cx32_cx_sqrt_inv_4, Toolkit.lp62Cx32_cx_sqrt_5, Toolkit.lp62Cx32_cx_sqrt_inv_5, Toolkit.lp62Cx32_cx_sqrt_6, Toolkit.lp62Cx32_cx_sqrt_inv_6, Toolkit.lp62Cx32_cx_sqrt_7, Toolkit.lp62Cx32_cx_sqrt_inv_7, Toolkit.lp62Cx32_cx_sqrt_8, Toolkit.lp62Cx32_cx_sqrt_inv_8, Toolkit.lp62Cx32_cx_sqrt_9, Toolkit.lp62Cx32_cx_sqrt_inv_9, Toolkit.lp62Cx32_cx_sqrt_10, Toolkit.lp62Cx32_cx_sqrt_inv_10, Toolkit.lp62Cx32_cx_sqrt_11, Toolkit.lp62Cx32_cx_sqrt_inv_11, Toolkit.lp62Cx32_cx_sqrt_12, Toolkit.lp62Cx32_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx32_cx_sqrt_eq_zero, Toolkit.lp62Cx32_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx32_cx_sqrt_2, Toolkit.lp62Cx32_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx32_cx_sqrt_3, Toolkit.lp62Cx32_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx32_cx_sqrt_4, Toolkit.lp62Cx32_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx32_cx_sqrt_5, Toolkit.lp62Cx32_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx32_cx_sqrt_6, Toolkit.lp62Cx32_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx32_cx_sqrt_7, Toolkit.lp62Cx32_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx32_cx_sqrt_8, Toolkit.lp62Cx32_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx32_cx_sqrt_9, Toolkit.lp62Cx32_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx32_cx_sqrt_10, Toolkit.lp62Cx32_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx32_cx_sqrt_11, Toolkit.lp62Cx32_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx32_cx_sqrt_12, Toolkit.lp62Cx32_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule8, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx32_cx_sqrt_eq_zero, Toolkit.lp62Cx32_cx_sqrt_one, Toolkit.lp62Cx32_cx_sqrt_2, Toolkit.lp62Cx32_cx_sqrt_inv_2, Toolkit.lp62Cx32_cx_sqrt_3, Toolkit.lp62Cx32_cx_sqrt_inv_3, Toolkit.lp62Cx32_cx_sqrt_4, Toolkit.lp62Cx32_cx_sqrt_inv_4, Toolkit.lp62Cx32_cx_sqrt_5, Toolkit.lp62Cx32_cx_sqrt_inv_5, Toolkit.lp62Cx32_cx_sqrt_6, Toolkit.lp62Cx32_cx_sqrt_inv_6, Toolkit.lp62Cx32_cx_sqrt_7, Toolkit.lp62Cx32_cx_sqrt_inv_7, Toolkit.lp62Cx32_cx_sqrt_8, Toolkit.lp62Cx32_cx_sqrt_inv_8, Toolkit.lp62Cx32_cx_sqrt_9, Toolkit.lp62Cx32_cx_sqrt_inv_9, Toolkit.lp62Cx32_cx_sqrt_10, Toolkit.lp62Cx32_cx_sqrt_inv_10, Toolkit.lp62Cx32_cx_sqrt_11, Toolkit.lp62Cx32_cx_sqrt_inv_11, Toolkit.lp62Cx32_cx_sqrt_12, Toolkit.lp62Cx32_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx32_cx_sqrt_eq_zero, Toolkit.lp62Cx32_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx32_cx_sqrt_2, Toolkit.lp62Cx32_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx32_cx_sqrt_3, Toolkit.lp62Cx32_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx32_cx_sqrt_4, Toolkit.lp62Cx32_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx32_cx_sqrt_5, Toolkit.lp62Cx32_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx32_cx_sqrt_6, Toolkit.lp62Cx32_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx32_cx_sqrt_7, Toolkit.lp62Cx32_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx32_cx_sqrt_8, Toolkit.lp62Cx32_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx32_cx_sqrt_9, Toolkit.lp62Cx32_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx32_cx_sqrt_10, Toolkit.lp62Cx32_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx32_cx_sqrt_11, Toolkit.lp62Cx32_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx32_cx_sqrt_12, Toolkit.lp62Cx32_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule8.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "A" then (1 : ℂ) else if s = "B" then (-1 : ℂ) else if s = "b" then (-1 : ℂ) else if s = "c" then (2 : ℂ) else if s = "e" then (4 : ℂ) else if s = "f" then (1 : ℂ) else if s = "p" then (1 : ℂ) else 0) "x"
      (substAt Interp.complex (fun s => if s = "A" then (1 : ℂ) else if s = "B" then (-1 : ℂ) else if s = "b" then (-1 : ℂ) else if s = "c" then (2 : ℂ) else if s = "e" then (4 : ℂ) else if s = "f" then (1 : ℂ) else if s = "p" then (1 : ℂ) else 0) rule8.substs "x" h (1 : ℂ))))).getD 0)) ?_ ?_
  · simp [rule8, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx32_cx_sqrt_eq_zero, Toolkit.lp62Cx32_cx_sqrt_one, Toolkit.lp62Cx32_cx_sqrt_2, Toolkit.lp62Cx32_cx_sqrt_inv_2, Toolkit.lp62Cx32_cx_sqrt_3, Toolkit.lp62Cx32_cx_sqrt_inv_3, Toolkit.lp62Cx32_cx_sqrt_4, Toolkit.lp62Cx32_cx_sqrt_inv_4, Toolkit.lp62Cx32_cx_sqrt_5, Toolkit.lp62Cx32_cx_sqrt_inv_5, Toolkit.lp62Cx32_cx_sqrt_6, Toolkit.lp62Cx32_cx_sqrt_inv_6, Toolkit.lp62Cx32_cx_sqrt_7, Toolkit.lp62Cx32_cx_sqrt_inv_7, Toolkit.lp62Cx32_cx_sqrt_8, Toolkit.lp62Cx32_cx_sqrt_inv_8, Toolkit.lp62Cx32_cx_sqrt_9, Toolkit.lp62Cx32_cx_sqrt_inv_9, Toolkit.lp62Cx32_cx_sqrt_10, Toolkit.lp62Cx32_cx_sqrt_inv_10, Toolkit.lp62Cx32_cx_sqrt_11, Toolkit.lp62Cx32_cx_sqrt_inv_11, Toolkit.lp62Cx32_cx_sqrt_12, Toolkit.lp62Cx32_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx32_cx_sqrt_eq_zero, Toolkit.lp62Cx32_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx32_cx_sqrt_2, Toolkit.lp62Cx32_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx32_cx_sqrt_3, Toolkit.lp62Cx32_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx32_cx_sqrt_4, Toolkit.lp62Cx32_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx32_cx_sqrt_5, Toolkit.lp62Cx32_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx32_cx_sqrt_6, Toolkit.lp62Cx32_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx32_cx_sqrt_7, Toolkit.lp62Cx32_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx32_cx_sqrt_8, Toolkit.lp62Cx32_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx32_cx_sqrt_9, Toolkit.lp62Cx32_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx32_cx_sqrt_10, Toolkit.lp62Cx32_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx32_cx_sqrt_11, Toolkit.lp62Cx32_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx32_cx_sqrt_12, Toolkit.lp62Cx32_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule8, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx32_cx_sqrt_eq_zero, Toolkit.lp62Cx32_cx_sqrt_one, Toolkit.lp62Cx32_cx_sqrt_2, Toolkit.lp62Cx32_cx_sqrt_inv_2, Toolkit.lp62Cx32_cx_sqrt_3, Toolkit.lp62Cx32_cx_sqrt_inv_3, Toolkit.lp62Cx32_cx_sqrt_4, Toolkit.lp62Cx32_cx_sqrt_inv_4, Toolkit.lp62Cx32_cx_sqrt_5, Toolkit.lp62Cx32_cx_sqrt_inv_5, Toolkit.lp62Cx32_cx_sqrt_6, Toolkit.lp62Cx32_cx_sqrt_inv_6, Toolkit.lp62Cx32_cx_sqrt_7, Toolkit.lp62Cx32_cx_sqrt_inv_7, Toolkit.lp62Cx32_cx_sqrt_8, Toolkit.lp62Cx32_cx_sqrt_inv_8, Toolkit.lp62Cx32_cx_sqrt_9, Toolkit.lp62Cx32_cx_sqrt_inv_9, Toolkit.lp62Cx32_cx_sqrt_10, Toolkit.lp62Cx32_cx_sqrt_inv_10, Toolkit.lp62Cx32_cx_sqrt_11, Toolkit.lp62Cx32_cx_sqrt_inv_11, Toolkit.lp62Cx32_cx_sqrt_12, Toolkit.lp62Cx32_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, substEnv, substAt, List.lookup] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx32_cx_sqrt_eq_zero, Toolkit.lp62Cx32_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx32_cx_sqrt_2, Toolkit.lp62Cx32_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx32_cx_sqrt_3, Toolkit.lp62Cx32_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx32_cx_sqrt_4, Toolkit.lp62Cx32_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx32_cx_sqrt_5, Toolkit.lp62Cx32_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx32_cx_sqrt_6, Toolkit.lp62Cx32_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx32_cx_sqrt_7, Toolkit.lp62Cx32_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx32_cx_sqrt_8, Toolkit.lp62Cx32_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx32_cx_sqrt_9, Toolkit.lp62Cx32_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx32_cx_sqrt_10, Toolkit.lp62Cx32_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx32_cx_sqrt_11, Toolkit.lp62Cx32_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx32_cx_sqrt_12, Toolkit.lp62Cx32_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

def rule1_nondegenerate : CRule where
  id := "integration.rubi_3_2_2_r1_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n"))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "i") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "n"))) (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int (-2)),
    .ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.int 0)]
  priority := 3770
  description := "RUBI 3.2.2 #1"
  provenance := migrated "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:1" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#1"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule1_nondegenerate.conditions rule1_nondegenerate.body rule1_nondegenerate.result rule1_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rule1_nondegenerate.result) (rule1_nondegenerate.integrals[0]!.2) (lastCoefficient rule1_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rule1_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule1_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "m" + (1))) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.real.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have negPred : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) :=
    (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule1_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g0
  have g1 := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0)) (by simp [rule1_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g1
  have g2 := hc (.eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0)) (by simp [rule1_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g2
  have g4 := hc (.gt (.var "m") (.int (-2))) (by simp [rule1_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g4
  have G4 : ((-2):ℤ) < m := by
    change ((-2):ℝ) < env "m" at g4
    rw [em] at g4
    exact_mod_cast g4
  have g5 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int 0)) (by simp [rule1_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g5
  have g6 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.int 0)) (by simp [rule1_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g6
  have hd := hF.self_of_nhds
  trigSimp [rule1_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at hd
  have hlog : 0 < ((env "e" * ((((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹)) ^ (n)))) := by
    change Interp.real.lnDefined _; clear * - hd; tauto
  have hnzlog : ((env "e" * ((((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹)) ^ (n)))) ≠ 0 := ne_of_gt hlog
  have hoklog : Calc.real.lnOk ((env "e" * ((((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹)) ^ (n)))) := hlog
  have logLeft := (mul_ne_zero_iff.mp hnzlog).1
  have logRight := (mul_ne_zero_iff.mp hnzlog).2
  have align : env "b"*(env "f" + env "g"*t) = env "g"*(env "a" + env "b"*t) := by linear_combination g1
  have align2 : env "d"*(env "h" + env "i"*t) = env "i"*(env "c" + env "d"*t) := by linear_combination g2
  have hV : (env "c" + env "d"*t) ≠ 0 := by clear * - hd; tauto
  have src0 : m<0 → ((env "f" + (env "g" * t))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → ((env "f" + (env "g" * t)))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "f" + (env "g" * t)))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have nd0S5 : (m + 1)<0 → ((env "f" + (env "g" * t)))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "f" + (env "g" * t)))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : n<0 → (((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S4 : n<0 → (((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹))≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (((env "a" + (env "b" * t)) * ((env "c" + (env "d" * t)))⁻¹))≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule1_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rule1_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rule1_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rule1_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigObligation (trigSimp [rule1_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef])
  · trigSimp [rule1_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, sinhDef, coshDef, d, negPred]
    have sy : (env "f" + env "g"*t)^(m+1) = (env "f" + env "g"*t)^m*(env "f" + env "g"*t) := by
      exact OSR.NextInv.shiftPower src0
    simp only [sy]
    generalize (env "f" + env "g"*t)^m = Yp
    have wn := consecutive_deriv (((env "a" + env "b"*t)*(env "c" + env "d"*t)⁻¹)) (n-1)
    rw [show n-1+1=n by omega, ← en] at wn
    generalize ((env "a" + env "b"*t)*(env "c" + env "d"*t)⁻¹)^(n-1) = N0 at wn ⊢
    generalize ((env "a" + env "b"*t)*(env "c" + env "d"*t)⁻¹)^n = N at wn hnzlog logRight ⊢
    have hlin : env "b"*env "d"*(env "g"*(env "h"+env "i"*t)-env "i"*(env "f"+env "g"*t)) =
        env "i"*env "g"*(env "b"*env "c"-env "a"*env "d") := by
      linear_combination env "g"*env "b"*g2 - env "i"*env "d"*g1
    have hfac : env "b"*env "d"*(env "h"+env "i"*t)*(env "f"+env "g"*t) =
        env "i"*env "g"*(env "c"+env "d"*t)*(env "a"+env "b"*t) := by
      linear_combination (env "d"*(env "h"+env "i"*t))*align +
        (env "g"*(env "a"+env "b"*t))*align2
    have hv' : env "c" + t*env "d" ≠ 0 := by simpa only [mul_comm t _] using hV
    field_simp [hV] at wn
    field_simp [*]
    linear_combination Yp*N*(env "A"+env "B"*Interp.real.ln (env "e"*N))*(env "c"+t*env "d")^2*hlin +
      Yp*env "B"*env "i"*env "g"*(env "c"+t*env "d")*(env "b"*env "c"-env "a"*env "d")*wn -
      Yp*env "B"*env "n"*N0*(env "b"*env "c"-env "a"*env "d")*hfac

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_3_2_2_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_3_2_2_r2_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.int (-1)))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "i") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "n"))) (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.int (-1)))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "A", "B", "m", "n", "mn"]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int (-2)),
    .ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.int 0)]
  priority := 11950
  description := "RUBI 3.2.2 #2"
  provenance := migrated "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:2" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#2"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.result rule2_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rule2_nondegenerate.result) (rule2_nondegenerate.integrals[0]!.2) (lastCoefficient rule2_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rule2_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hmn : Interp.real.toInt? (env "mn") with _ | mn
  · have h := hF.self_of_nhds
    trigSimp [rule2_nondegenerate, Defined, eval, hmn] at h
  have emn := (Interp.real.toInt?_eq _ _).mp hmn
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule2_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "m" + (1))) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.real.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have negPred : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) :=
    (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hc (.eq (.app2 .add (.var "n") (.var "mn")) (.int 0)) (by simp [rule2_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g0
  have g2 := hc (.gt (.var "n") (.int 0)) (by simp [rule2_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g2
  have G2 : ((0):ℤ) < n := by
    change ((0):ℝ) < env "n" at g2
    rw [en] at g2
    exact_mod_cast g2
  have g3 := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule2_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g3
  have g4 := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0)) (by simp [rule2_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g4
  have g5 := hc (.eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0)) (by simp [rule2_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g5
  have g7 := hc (.gt (.var "m") (.int (-2))) (by simp [rule2_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g7
  have G7 : ((-2):ℤ) < m := by
    change ((-2):ℝ) < env "m" at g7
    rw [em] at g7
    exact_mod_cast g7
  have g8 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int 0)) (by simp [rule2_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g8
  have g9 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.int 0)) (by simp [rule2_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at g9
  have hd := hF.self_of_nhds
  trigSimp [rule2_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2] at hd
  have relMN : mn = -n := by
    have hr : (mn:ℝ) = -n := by rw [← emn, ← en]; linear_combination g0
    exact_mod_cast hr
  trigSimp [relMN, zpow_neg] at hd
  have hlog : 0 < (((env "e" * (((env "a" + (env "b" * t))) ^ (n))) * ((((env "c" + (env "d" * t))) ^ (n)))⁻¹)) := by
    change Interp.real.lnDefined _; clear * - hd; tauto
  have hnzlog : (((env "e" * (((env "a" + (env "b" * t))) ^ (n))) * ((((env "c" + (env "d" * t))) ^ (n)))⁻¹)) ≠ 0 := ne_of_gt hlog
  have hoklog : Calc.real.lnOk (((env "e" * (((env "a" + (env "b" * t))) ^ (n))) * ((((env "c" + (env "d" * t))) ^ (n)))⁻¹)) := hlog
  have align : env "b"*(env "f" + env "g"*t) = env "g"*(env "a" + env "b"*t) := by linear_combination g4
  have align2 : env "d"*(env "h" + env "i"*t) = env "i"*(env "c" + env "d"*t) := by linear_combination g5
  have hV : (env "c" + env "d"*t) ≠ 0 := by
    by_contra hz
    simp [hz,zero_zpow _ (show n ≠ 0 by omega)] at hnzlog
  have hU : (env "a" + env "b"*t) ≠ 0 := by
    by_contra hz
    simp [hz,zero_zpow _ (show n ≠ 0 by omega)] at hnzlog
  have hVn : (env "c" + env "d"*t)^n ≠ 0 := zpow_ne_zero _ hV
  have src0 : m<0 → ((env "f" + (env "g" * t))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → ((env "f" + (env "g" * t)))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "f" + (env "g" * t)))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have nd0S5 : (m + 1)<0 → ((env "f" + (env "g" * t)))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "f" + (env "g" * t)))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : n<0 → ((env "a" + (env "b" * t))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S4 : n<0 → ((env "a" + (env "b" * t)))≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : ((env "a" + (env "b" * t)))≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have src3 : n<0 → ((env "c" + (env "d" * t))) ≠ 0 := fun _ => hV
  have nd3S4 : n<0 → ((env "c" + (env "d" * t)))≠0 := by
    intro h
    negativeDomain src3
  have od3S4 : ((env "c" + (env "d" * t)))≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd3S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd3S4 od3S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule2_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, relMN, zpow_neg, sinhDef, coshDef])
  · trigObligation (trigSimp [rule2_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, relMN, zpow_neg, sinhDef, coshDef])
  · trigObligation (trigSimp [rule2_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, relMN, zpow_neg, sinhDef, coshDef])
  · trigObligation (trigSimp [rule2_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, relMN, zpow_neg, sinhDef, coshDef])
  · trigObligation (trigSimp [rule2_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, relMN, zpow_neg, sinhDef, coshDef])
  · trigSimp [rule2_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hmn, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, relMN, zpow_neg, sinhDef, coshDef, d, negPred]
    have sy : (env "f" + env "g"*t)^(m+1) = (env "f" + env "g"*t)^m*(env "f" + env "g"*t) := by
      exact OSR.NextInv.shiftPower src0
    simp only [sy]
    generalize (env "f" + env "g"*t)^m = Yp
    have wu := consecutive_deriv ((env "a" + env "b"*t)) (n-1)
    rw [show n-1+1=n by omega, ← en] at wu
    generalize (env "a" + env "b"*t)^(n-1) = u0 at wu ⊢
    generalize (env "a" + env "b"*t)^n = u1 at wu hnzlog ⊢
    have wv := consecutive_deriv ((env "c" + env "d"*t)) (n-1)
    rw [show n-1+1=n by omega, ← en] at wv
    generalize (env "c" + env "d"*t)^(n-1) = v0 at wv ⊢
    generalize (env "c" + env "d"*t)^n = v1 at wv hnzlog hVn ⊢
    have heU := (mul_ne_zero_iff.mp hnzlog).1
    obtain ⟨he, hu⟩ := mul_ne_zero_iff.mp heU
    have hlin : env "b"*env "d"*(env "g"*(env "h"+env "i"*t)-env "i"*(env "f"+env "g"*t)) =
        env "i"*env "g"*(env "b"*env "c"-env "a"*env "d") := by
      linear_combination env "g"*env "b"*g5 - env "i"*env "d"*g4
    have hfac : env "b"*env "d"*(env "h"+env "i"*t)*(env "f"+env "g"*t) =
        env "i"*env "g"*(env "c"+env "d"*t)*(env "a"+env "b"*t) := by
      linear_combination (env "d"*(env "h"+env "i"*t))*align +
        (env "g"*(env "a"+env "b"*t))*align2
    have hder : (env "b"*env "c"-env "a"*env "d")*env "n"*u1*v1 =
        (env "c"+env "d"*t)*(env "a"+env "b"*t)*env "n"*(v1*u0*env "b"-u1*v0*env "d") := by
      linear_combination (env "b"*(env "c"+env "d"*t)*v1)*wu -
        (env "d"*(env "a"+env "b"*t)*u1)*wv
    field_simp [*]
    linear_combination Yp*u1*v1*(env "A"+env "B"*Interp.real.ln (env "e"*u1/v1))*hlin +
      Yp*env "B"*env "i"*env "g"*hder -
      Yp*env "B"*env "n"*(v1*u0*env "b"-u1*v0*env "d")*hfac

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

def leftFactor : Expr → Expr
  | .app2 .mul k _ => k
  | k => k

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

def rule18_nondegenerate : CRule where
  id := "integration.rubi_3_2_2_r16_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "h") (.var "m")) (.pow (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "A", "B", "n", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0),
    .int (.var "m"),
    .ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0)]
  priority := 3780
  description := "RUBI 3.2.2 #16"
  provenance := migrated "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:16" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#16"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1200000 in
theorem rule18_nondegenerate_real : rule18_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule18_nondegenerate.conditions rule18_nondegenerate.body rule18_nondegenerate.result rule18_nondegenerate.integrals
  refine antiderivRec_lin1_def (I := Interp.real) _ (rule18_nondegenerate.integrals[0]!.2) (leftFactor rule18_nondegenerate.result) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rule18_nondegenerate, Defined, eval, hm] at h
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule18_nondegenerate, Defined, eval, hn] at h
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rule18_nondegenerate, Defined, eval, hp] at h
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some 2 := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [rule18_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g0
  have g1 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [rule18_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g1
  have g3 := hc (.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0)) (by simp [rule18_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g3
  have fac (w : ℝ) : env "b"*env "d" * (env "f"+env "g"*w+env "h"*w^2) =
      env "h"*(env "a"+env "b"*w)*(env "c"+env "d"*w) := by
    linear_combination g0 + w*g1
  have powfac (w : ℝ) := congrArg (fun y : ℝ => y^m) (fac w)
  have powfac' (w : ℝ) : (env "b")^m*(env "d")^m*(env "f"+env "g"*w+env "h"*w^2)^m =
      (env "h")^m*(env "a"+env "b"*w)^m*(env "c"+env "d"*w)^m := by
    simpa only [mul_zpow] using powfac w
  have dz (w : ℝ) (hq : m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0) (hm0 : m < 0) :
      env "h" ≠ 0 ∧ env "a"+env "b"*w ≠ 0 ∧ env "c"+env "d"*w ≠ 0 := by
    have hb : env "b" ≠ 0 := by clear * - g3 hm0; tauto
    have hd : env "d" ≠ 0 := by clear * - g3 hm0; tauto
    have hh := mul_ne_zero (mul_ne_zero hb hd) (hq hm0)
    rw [fac w] at hh
    exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).1,
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).2, (mul_ne_zero_iff.mp hh).2⟩
  have hq (w : ℝ) (hw : Defined Interp.real (Function.update env "x" w) rule18_nondegenerate.body) :
      m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0 := by
    trigSimp [rule18_nondegenerate, Defined, eval, hm, hn, hp, i2, im1] at hw
    tauto
  refine ⟨?_, ?_, ?_⟩
  · have dd := dz t (hq t hF.self_of_nhds)
    trigSimp [rule18_nondegenerate, leftFactor, Defined, eval, hm, hn, hp, i2, im1]
    tauto
  · filter_upwards [hF] with w hw
    have dd := dz w (hq w hw)
    trigSimp [rule18_nondegenerate, Defined, eval, hm, hn, hp, i2, im1] at hw ⊢
    tauto
  · trigSimp [rule18_nondegenerate, eval, leftFactor, hm, hn, hp, i2, im1]
    have hnz : env "b" ^ m ≠ 0 ∧ env "d" ^ m ≠ 0 := by clear * - g3; tauto
    have hpow := powfac' t
    field_simp [hnz.1, hnz.2]
    grobner

set_option maxHeartbeats 1200000 in
theorem rule18_nondegenerate_complex : rule18_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule18_nondegenerate.conditions rule18_nondegenerate.body rule18_nondegenerate.result rule18_nondegenerate.integrals
  refine antiderivRec_lin1_def (I := Interp.complex) _ (rule18_nondegenerate.integrals[0]!.2) (leftFactor rule18_nondegenerate.result) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.complex.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rule18_nondegenerate, Defined, eval, hm] at h
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule18_nondegenerate, Defined, eval, hn] at h
  rcases hp : Interp.complex.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rule18_nondegenerate, Defined, eval, hp] at h
  have im1 : Interp.complex.toInt? (-1:ℂ) = some (-1) := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.complex.toInt? (2:ℂ) = some 2 := (Interp.complex.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [rule18_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g0
  have g1 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [rule18_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g1
  have g3 := hc (.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0)) (by simp [rule18_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g3
  have fac (w : ℂ) : env "b"*env "d" * (env "f"+env "g"*w+env "h"*w^2) =
      env "h"*(env "a"+env "b"*w)*(env "c"+env "d"*w) := by
    linear_combination g0 + w*g1
  have powfac (w : ℂ) := congrArg (fun y : ℂ => y^m) (fac w)
  have powfac' (w : ℂ) : (env "b")^m*(env "d")^m*(env "f"+env "g"*w+env "h"*w^2)^m =
      (env "h")^m*(env "a"+env "b"*w)^m*(env "c"+env "d"*w)^m := by
    simpa only [mul_zpow] using powfac w
  have dz (w : ℂ) (hq : m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0) (hm0 : m < 0) :
      env "h" ≠ 0 ∧ env "a"+env "b"*w ≠ 0 ∧ env "c"+env "d"*w ≠ 0 := by
    have hb : env "b" ≠ 0 := by clear * - g3 hm0; tauto
    have hd : env "d" ≠ 0 := by clear * - g3 hm0; tauto
    have hh := mul_ne_zero (mul_ne_zero hb hd) (hq hm0)
    rw [fac w] at hh
    exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).1,
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).2, (mul_ne_zero_iff.mp hh).2⟩
  have hq (w : ℂ) (hw : Defined Interp.complex (Function.update env "x" w) rule18_nondegenerate.body) :
      m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0 := by
    trigSimp [rule18_nondegenerate, Defined, eval, hm, hn, hp, i2, im1] at hw
    tauto
  refine ⟨?_, ?_, ?_⟩
  · have dd := dz t (hq t hF.self_of_nhds)
    trigSimp [rule18_nondegenerate, leftFactor, Defined, eval, hm, hn, hp, i2, im1]
    tauto
  · filter_upwards [hF] with w hw
    have dd := dz w (hq w hw)
    trigSimp [rule18_nondegenerate, Defined, eval, hm, hn, hp, i2, im1] at hw ⊢
    tauto
  · trigSimp [rule18_nondegenerate, eval, leftFactor, hm, hn, hp, i2, im1]
    have hnz : env "b" ^ m ≠ 0 ∧ env "d" ^ m ≠ 0 := by clear * - g3; tauto
    have hpow := powfac' t
    field_simp [hnz.1, hnz.2]
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_3_2_2_r17 with non-degeneracy conditions (numerically checked) -/
def rule19_nondegenerate : CRule where
  id := "integration.rubi_3_2_2_r17_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "h") (.var "m")) (.pow (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.int (-1))))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "A", "B", "n", "p", "m", "mn"]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0),
    .int (.var "m"),
    .ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0)]
  priority := 5570
  description := "RUBI 3.2.2 #17"
  provenance := migrated "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:17" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#17"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1200000 in
theorem rule19_nondegenerate_real : rule19_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule19_nondegenerate.conditions rule19_nondegenerate.body rule19_nondegenerate.result rule19_nondegenerate.integrals
  refine antiderivRec_lin1_def (I := Interp.real) _ (rule19_nondegenerate.integrals[0]!.2) (leftFactor rule19_nondegenerate.result) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rule19_nondegenerate, Defined, eval, hm] at h
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule19_nondegenerate, Defined, eval, hn] at h
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rule19_nondegenerate, Defined, eval, hp] at h
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some 2 := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hc (.eq (.app2 .add (.var "n") (.var "mn")) (.int 0)) (by simp [rule19_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g0
  have g3 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [rule19_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g3
  have g4 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [rule19_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g4
  have g6 := hc (.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0)) (by simp [rule19_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, i2, im1] at g6
  have hmn : Interp.real.toInt? (env "mn") = some (-n) := by
    apply (Interp.real.toInt?_eq _ _).mpr
    rw [Int.cast_neg, ← (Interp.real.toInt?_eq _ _).mp hn]
    linear_combination g0
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rule19_nondegenerate])
  simp [Cond.Holds, Defined, eval] at gn
  have npos : 0 < n := by
    change (0:ℝ) < env "n" at gn; rw [(Interp.real.toInt?_eq _ _).mp hn] at gn; exact_mod_cast gn
  have fac (w : ℝ) : env "b"*env "d" * (env "f"+env "g"*w+env "h"*w^2) =
      env "h"*(env "a"+env "b"*w)*(env "c"+env "d"*w) := by
    linear_combination g3 + w*g4
  have powfac (w : ℝ) := congrArg (fun y : ℝ => y^m) (fac w)
  have powfac' (w : ℝ) : (env "b")^m*(env "d")^m*(env "f"+env "g"*w+env "h"*w^2)^m =
      (env "h")^m*(env "a"+env "b"*w)^m*(env "c"+env "d"*w)^m := by
    simpa only [mul_zpow] using powfac w
  have dz (w : ℝ) (hq : m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0) (hm0 : m < 0) :
      env "h" ≠ 0 ∧ env "a"+env "b"*w ≠ 0 ∧ env "c"+env "d"*w ≠ 0 := by
    have hb : env "b" ≠ 0 := by clear * - g6 hm0; tauto
    have hd : env "d" ≠ 0 := by clear * - g6 hm0; tauto
    have hh := mul_ne_zero (mul_ne_zero hb hd) (hq hm0)
    rw [fac w] at hh
    exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).1,
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).2, (mul_ne_zero_iff.mp hh).2⟩
  have hq (w : ℝ) (hw : Defined Interp.real (Function.update env "x" w) rule19_nondegenerate.body) :
      m < 0 → env "f"+env "g"*w+env "h"*w^2 ≠ 0 := by
    trigSimp [rule19_nondegenerate, Defined, eval, hm, hn, hp, i2, im1, hmn, zpow_neg] at hw
    tauto
  refine ⟨?_, ?_, ?_⟩
  · have dd := dz t (hq t hF.self_of_nhds)
    trigSimp [rule19_nondegenerate, leftFactor, Defined, eval, hm, hn, hp, i2, im1, hmn, zpow_neg]
    tauto
  · filter_upwards [hF] with w hw
    have dd := dz w (hq w hw)
    trigSimp [rule19_nondegenerate, Defined, eval, hm, hn, hp, i2, im1, hmn, zpow_neg] at hw ⊢
    have hv : env "c"+env "d"*w ≠ 0 := by clear * - hw npos; tauto
    have hpV := zpow_ne_zero n hv
    clear * - hw dd hpV npos
    tauto
  · trigSimp [rule19_nondegenerate, eval, leftFactor, hm, hn, hp, i2, im1, hmn, zpow_neg]
    have hnz : env "b" ^ m ≠ 0 ∧ env "d" ^ m ≠ 0 := by clear * - g6; tauto
    have hpow := powfac' t
    field_simp [hnz.1, hnz.2]
    grobner

end

section
open OSR.Calculus OSR.IntegrationNum1

/-- The strengthened coefficient is already undefined at an admissible source point. -/
theorem rule5_counterexample_complex : ¬ rule5.Holds .complex := by
  intro original
  apply rule5_nondegenerate_counterexample_complex
  intro env guards
  apply original env
  intro c hc
  apply guards c
  simp only [rule5, List.mem_cons, List.not_mem_nil, or_false] at hc
  simp only [rule5_nondegenerate, Toolkit.rubi322r5Nondeg, List.mem_cons, List.not_mem_nil, or_false]
  tauto

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at A = 1, B = 1, a = 1, b = 1, c = 1, e = 1, f = 1, g = 1, h = 1, m = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi322r1_counterexample_real and rubi322r1_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule1_counterexample_real : ¬ rule1.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule1.conditions rule1.body rule1.result rule1.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "A" ∨ s = "B" ∨ s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "m" then 1 else 0) (1 : ℝ) (by simp [rule1, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (Eventually.of_forall fun w => by simp [rule1, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (fun h w => w * (((rule1.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "A" ∨ s = "B" ∨ s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "m" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule1, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at A = 1, B = 1, a = 1, b = 1, c = 1, e = 1, f = 1, g = 1, h = 1, m = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi322r1_counterexample_real and rubi322r1_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule1_counterexample_complex : ¬ rule1.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule1.conditions rule1.body rule1.result rule1.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "A" ∨ s = "B" ∨ s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "m" then 1 else 0) (1 : ℂ) (by simp [rule1, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (Eventually.of_forall fun w => by simp [rule1, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, Toolkit.integrationRec14_ivex2, Toolkit.integrationRec14_ivexm6, Toolkit.integrationRec14_ivexm1, Toolkit.integrationRec14_ivexm4])
    (fun h w => w * (((rule1.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "A" ∨ s = "B" ∨ s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "m" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule1, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at A = 1, B = 1, a = 1, c = 1, e = 1, f = 1, g = 1, m = 1, n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi322r16_counterexample_real and rubi322r16_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule18_counterexample_real : ¬ rule18.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule18.conditions rule18.body rule18.result rule18.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "A" ∨ s = "B" ∨ s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rule18, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule18, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (fun h w => w * (((rule18.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "A" ∨ s = "B" ∨ s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule18, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule18, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at A = 1, B = 1, a = 1, c = 1, e = 1, f = 1, g = 1, m = 1, n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi322r16_counterexample_real and rubi322r16_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule18_counterexample_complex : ¬ rule18.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule18.conditions rule18.body rule18.result rule18.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "A" ∨ s = "B" ∨ s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rule18, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule18, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (fun h w => w * (((rule18.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "A" ∨ s = "B" ∨ s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule18, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule18, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at A = 1, B = 1, a = 1/2, b = -2, c = 1, e = 1/2, m = 1, mn = -1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 0, but the result is not defined at x = 0 (Lean theorem rubi322r2_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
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
  refine not_antiderivRecHolds_result (fun s => if s = "A" then (1 : ℝ) else if s = "B" then (1 : ℝ) else if s = "a" then ((1 : ℝ) / 2) else if s = "b" then (-2 : ℝ) else if s = "c" then (1 : ℝ) else if s = "e" then ((1 : ℝ) / 2) else if s = "m" then (1 : ℝ) else if s = "mn" then (-1 : ℝ) else if s = "n" then (1 : ℝ) else 0) (0 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (0 : ℝ) - 1/16 < 0 by norm_num) (show (0 : ℝ) < 0 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule2.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "A" then (1 : ℝ) else if s = "B" then (1 : ℝ) else if s = "a" then ((1 : ℝ) / 2) else if s = "b" then (-2 : ℝ) else if s = "c" then (1 : ℝ) else if s = "e" then ((1 : ℝ) / 2) else if s = "m" then (1 : ℝ) else if s = "mn" then (-1 : ℝ) else if s = "n" then (1 : ℝ) else 0) "x" (0 : ℝ)))).getD 0)) ?_ ?_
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

/-- counterexample: at A = 3, a = -3, b = 4, c = 1/2, e = 1, h = -3, m = 1, mn = -1, n = 1, p = -1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi322r4_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule4_counterexample_real : ¬ rule4.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule4.conditions rule4.body rule4.result rule4.integrals rule4.substs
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
  refine not_antiderivSubstHolds_result (fun s => if s = "A" then (3 : ℝ) else if s = "a" then (-3 : ℝ) else if s = "b" then (4 : ℝ) else if s = "c" then ((1 : ℝ) / 2) else if s = "e" then (1 : ℝ) else if s = "h" then (-3 : ℝ) else if s = "m" then (1 : ℝ) else if s = "mn" then (-1 : ℝ) else if s = "n" then (1 : ℝ) else if s = "p" then (-1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule4, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule4, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule4.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "A" then (3 : ℝ) else if s = "a" then (-3 : ℝ) else if s = "b" then (4 : ℝ) else if s = "c" then ((1 : ℝ) / 2) else if s = "e" then (1 : ℝ) else if s = "h" then (-3 : ℝ) else if s = "m" then (1 : ℝ) else if s = "mn" then (-1 : ℝ) else if s = "n" then (1 : ℝ) else if s = "p" then (-1 : ℝ) else 0) "x"
      (substAt Interp.real (fun s => if s = "A" then (3 : ℝ) else if s = "a" then (-3 : ℝ) else if s = "b" then (4 : ℝ) else if s = "c" then ((1 : ℝ) / 2) else if s = "e" then (1 : ℝ) else if s = "h" then (-3 : ℝ) else if s = "m" then (1 : ℝ) else if s = "mn" then (-1 : ℝ) else if s = "n" then (1 : ℝ) else if s = "p" then (-1 : ℝ) else 0) rule4.substs "x" h (1 : ℝ))))).getD 0)) ?_ ?_
  · simp [rule4, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule4, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, substEnv, substAt, List.lookup] at h

/-- counterexample: at a = -1/2, d = -2, e = 1/2, i = -2, m = 2, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi322r3_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule3_counterexample_real : ¬ rule3.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule3.conditions rule3.body rule3.result rule3.integrals rule3.substs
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
  refine not_antiderivSubstHolds_result (fun s => if s = "a" then ((-1 : ℝ) / 2) else if s = "d" then (-2 : ℝ) else if s = "e" then ((1 : ℝ) / 2) else if s = "i" then (-2 : ℝ) else if s = "m" then (2 : ℝ) else if s = "p" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule3.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then ((-1 : ℝ) / 2) else if s = "d" then (-2 : ℝ) else if s = "e" then ((1 : ℝ) / 2) else if s = "i" then (-2 : ℝ) else if s = "m" then (2 : ℝ) else if s = "p" then (2 : ℝ) else 0) "x"
      (substAt Interp.real (fun s => if s = "a" then ((-1 : ℝ) / 2) else if s = "d" then (-2 : ℝ) else if s = "e" then ((1 : ℝ) / 2) else if s = "i" then (-2 : ℝ) else if s = "m" then (2 : ℝ) else if s = "p" then (2 : ℝ) else 0) rule3.substs "x" h (1 : ℝ))))).getD 0)) ?_ ?_
  · simp [rule3, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, substEnv, substAt, List.lookup] at h

/-- counterexample: at A = -3, B = -3, a = 1, b = 3, c = -1, e = 1, h = 1/2, mn = -1, n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = -1, but the result is not defined at x = -1 (Lean theorem rubi322r8_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule9_counterexample_real : ¬ rule9.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule9.conditions rule9.body rule9.result rule9.integrals rule9.substs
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
  refine not_antiderivSubstHolds_result (fun s => if s = "A" then (-3 : ℝ) else if s = "B" then (-3 : ℝ) else if s = "a" then (1 : ℝ) else if s = "b" then (3 : ℝ) else if s = "c" then (-1 : ℝ) else if s = "e" then (1 : ℝ) else if s = "h" then ((1 : ℝ) / 2) else if s = "mn" then (-1 : ℝ) else if s = "n" then (1 : ℝ) else if s = "p" then (1 : ℝ) else 0) (-1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule9, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) - 1/16 < -1 by norm_num) (show (-1 : ℝ) < -1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule9, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule9.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "A" then (-3 : ℝ) else if s = "B" then (-3 : ℝ) else if s = "a" then (1 : ℝ) else if s = "b" then (3 : ℝ) else if s = "c" then (-1 : ℝ) else if s = "e" then (1 : ℝ) else if s = "h" then ((1 : ℝ) / 2) else if s = "mn" then (-1 : ℝ) else if s = "n" then (1 : ℝ) else if s = "p" then (1 : ℝ) else 0) "x"
      (substAt Interp.real (fun s => if s = "A" then (-3 : ℝ) else if s = "B" then (-3 : ℝ) else if s = "a" then (1 : ℝ) else if s = "b" then (3 : ℝ) else if s = "c" then (-1 : ℝ) else if s = "e" then (1 : ℝ) else if s = "h" then ((1 : ℝ) / 2) else if s = "mn" then (-1 : ℝ) else if s = "n" then (1 : ℝ) else if s = "p" then (1 : ℝ) else 0) rule9.substs "x" h (-1 : ℝ))))).getD 0)) ?_ ?_
  · simp [rule9, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule9, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule9, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, substEnv, substAt, List.lookup] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at A = 1, B = -1, b = -1, c = 2, e = 4, f = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi322r7_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule8_counterexample_real : ¬ rule8.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule8.conditions rule8.body rule8.result rule8.integrals rule8.substs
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
  refine not_antiderivSubstHolds_result (fun s => if s = "A" then (1 : ℝ) else if s = "B" then (-1 : ℝ) else if s = "b" then (-1 : ℝ) else if s = "c" then (2 : ℝ) else if s = "e" then (4 : ℝ) else if s = "f" then (1 : ℝ) else if s = "p" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule8, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule8, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule8.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "A" then (1 : ℝ) else if s = "B" then (-1 : ℝ) else if s = "b" then (-1 : ℝ) else if s = "c" then (2 : ℝ) else if s = "e" then (4 : ℝ) else if s = "f" then (1 : ℝ) else if s = "p" then (1 : ℝ) else 0) "x"
      (substAt Interp.real (fun s => if s = "A" then (1 : ℝ) else if s = "B" then (-1 : ℝ) else if s = "b" then (-1 : ℝ) else if s = "c" then (2 : ℝ) else if s = "e" then (4 : ℝ) else if s = "f" then (1 : ℝ) else if s = "p" then (1 : ℝ) else 0) rule8.substs "x" h (1 : ℝ))))).getD 0)) ?_ ?_
  · simp [rule8, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule8, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, substEnv, substAt, List.lookup] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at B = 3, a = 4, d = 2, e = 4, f = 1/2, i = 4, m = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi322r5_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule5_counterexample_real : ¬ rule5.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule5.conditions rule5.body rule5.result rule5.integrals rule5.substs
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
  refine not_antiderivSubstHolds_result (fun s => if s = "B" then (3 : ℝ) else if s = "a" then (4 : ℝ) else if s = "d" then (2 : ℝ) else if s = "e" then (4 : ℝ) else if s = "f" then ((1 : ℝ) / 2) else if s = "i" then (4 : ℝ) else if s = "m" then (-2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule5, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule5, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule5.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "B" then (3 : ℝ) else if s = "a" then (4 : ℝ) else if s = "d" then (2 : ℝ) else if s = "e" then (4 : ℝ) else if s = "f" then ((1 : ℝ) / 2) else if s = "i" then (4 : ℝ) else if s = "m" then (-2 : ℝ) else 0) "x"
      (substAt Interp.real (fun s => if s = "B" then (3 : ℝ) else if s = "a" then (4 : ℝ) else if s = "d" then (2 : ℝ) else if s = "e" then (4 : ℝ) else if s = "f" then ((1 : ℝ) / 2) else if s = "i" then (4 : ℝ) else if s = "m" then (-2 : ℝ) else 0) rule5.substs "x" h (1 : ℝ))))).getD 0)) ?_ ?_
  · simp [rule5, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule5, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, substEnv, substAt, List.lookup] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at A = 1, B = 1, a = 1, c = 1, e = 1, f = 1, g = 1, m = 1, mn = -1, n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi322r17_counterexample_real and rubi322r17_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule19_counterexample_real : ¬ rule19.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule19.conditions rule19.body rule19.result rule19.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "mn" then -1 else if s = "A" ∨ s = "B" ∨ s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rule19, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule19, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (fun h w => w * (((rule19.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "mn" then -1 else if s = "A" ∨ s = "B" ∨ s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule19, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule19, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg, recEnv] at h <;> norm_num at h

/-- counterexample: at A = 1, B = 1, a = 1, c = 1, e = 1, f = 1, g = 1, m = 1, mn = -1, n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi322r17_counterexample_real and rubi322r17_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule19_counterexample_complex : ¬ rule19.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule19.conditions rule19.body rule19.result rule19.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "mn" then -1 else if s = "A" ∨ s = "B" ∨ s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rule19, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule19, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (fun h w => w * (((rule19.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "mn" then -1 else if s = "A" ∨ s = "B" ∨ s = "a" ∨ s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule19, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule19, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg, recEnv] at h <;> norm_num at h

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.2.2 #11: rewriting as the same integral. -/
theorem rubi322r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions
      rule12.body rule12.result
      rule12.integrals := by
  intro env _ t hF
  simp [rule12, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "i" = i, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule12_fractional_real : rule12.HoldsF .real :=
  rubi322r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  rubi322r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.2.2 #1: rewriting as another integral. -/
theorem rubi322r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule1_nondegenerate.conditions
      rule1_nondegenerate.body rule1_nondegenerate.result
      rule1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "i" = i, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, he1, he2, hi1, ho1, ⟨hn2, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f + g * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => e * P.pow ((a + b * v) * (c + d * v)⁻¹) n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => (a + b * v) * (c + d * v)⁻¹) hbc.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_inv hbb0))).const_mul _)).const_mul
    _).const_add _)).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (f + g * t) (m + 1) = P.pow (f + g * t) m * (f + g * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n) = ln1 at *
  generalize P.pow ((a + b * t) * (c + d * t)⁻¹) n = W1 at *
  generalize P.pow (f + g * t) (m + 1) = W2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : (a + b * t) * (c + d * t)⁻¹ = z3 at *
  obtain rfl : f = a * g * b⁻¹ := by field_simp; linear_combination he1
  obtain rfl : h = c * i * d⁻¹ := by field_simp; linear_combination he2
  have hab : a + t * b ≠ 0 := by
    rw [mul_comm t b]
    exact left_ne_zero_of_mul hbc0
  have hab' : a + b * t ≠ 0 := left_ne_zero_of_mul hbc0
  have hee : e ≠ 0 := left_ne_zero_of_mul hbd0
  have hWW : W1 ≠ 0 := right_ne_zero_of_mul hbd0
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

theorem rule1_nondegenerate_fractional_real : rule1_nondegenerate.HoldsF .real :=
  rubi322r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule14_fractional_real : rule14.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S3_2_2
