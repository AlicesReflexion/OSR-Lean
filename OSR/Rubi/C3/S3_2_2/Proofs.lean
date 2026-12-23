module

public import Mathlib.Analysis.Real.Pi.Bounds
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
public import OSR.Rewrite
public import OSR.Rubi.C3.S3_2_2.Stated
public import OSR.Rubi.C4.S4_7_8.Proofs1
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.Logarithmic
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_2_2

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
       all_goals first | (apply _root_.OSR.Rubi.S4_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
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

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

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
      exact Toolkit.real_zpow_add_one_of src0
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
      exact Toolkit.real_zpow_add_one_of src0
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

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S3_2_2.rule1_fractional_real : OSR.Rubi.S3_2_2.rule1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S3_2_2.rule1_nondegenerate) rfl [(.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S3_2_2.rule1, OSR.Rubi.S3_2_2.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h3 := h (.int (.var "m")) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h4 := h (.gt (.var "m") (.int (-2))) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h5 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h7 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S3_2_2.rule1_nondegenerate_fractional_real

theorem OSR.Rubi.S3_2_2.rule1_real : OSR.Rubi.S3_2_2.rule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S3_2_2.rule1_nondegenerate) rfl [(.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S3_2_2.rule1, OSR.Rubi.S3_2_2.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h3 := h (.int (.var "m")) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h4 := h (.gt (.var "m") (.int (-2))) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h5 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h7 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule1])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S3_2_2.rule1_nondegenerate_real

theorem OSR.Rubi.S3_2_2.rule18_complex : OSR.Rubi.S3_2_2.rule18.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S3_2_2.rule18_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0))]
    (by simp [OSR.Rubi.S3_2_2.rule18, OSR.Rubi.S3_2_2.rule18_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule18])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule18])
      have h2 := h (.int (.var "m")) (by simp [OSR.Rubi.S3_2_2.rule18])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule18])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule18])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule18])
      obtain ⟨-, n2, h2⟩ := h2
      replace h2 := (OSR.intValue?_eq _ _).1 h2
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h2
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h2, OSR.Interp.complex] at h0 h1 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S3_2_2.rule18_nondegenerate_complex

theorem OSR.Rubi.S3_2_2.rule18_real : OSR.Rubi.S3_2_2.rule18.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S3_2_2.rule18_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0))]
    (by simp [OSR.Rubi.S3_2_2.rule18, OSR.Rubi.S3_2_2.rule18_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule18])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule18])
      have h2 := h (.int (.var "m")) (by simp [OSR.Rubi.S3_2_2.rule18])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule18])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule18])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule18])
      obtain ⟨-, n2, h2⟩ := h2
      replace h2 := (OSR.intValue?_eq _ _).1 h2
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h2
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h2, OSR.Interp.real] at h0 h1 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S3_2_2.rule18_nondegenerate_real

theorem OSR.Rubi.S3_2_2.rule19_real : OSR.Rubi.S3_2_2.rule19.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S3_2_2.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "d") (.var "m"))) (.int 0))]
    (by simp [OSR.Rubi.S3_2_2.rule19, OSR.Rubi.S3_2_2.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule19])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule19])
      have h2 := h (.int (.var "m")) (by simp [OSR.Rubi.S3_2_2.rule19])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule19])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule19])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule19])
      obtain ⟨-, n2, h2⟩ := h2
      replace h2 := (OSR.intValue?_eq _ _).1 h2
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h2
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h2, OSR.Interp.real] at h0 h1 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S3_2_2.rule19_nondegenerate_real

theorem OSR.Rubi.S3_2_2.rule2_real : OSR.Rubi.S3_2_2.rule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S3_2_2.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S3_2_2.rule2, OSR.Rubi.S3_2_2.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule2])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule2])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule2])
      have h3 := h (.int (.var "m")) (by simp [OSR.Rubi.S3_2_2.rule2])
      have h4 := h (.gt (.var "m") (.int (-2))) (by simp [OSR.Rubi.S3_2_2.rule2])
      have h5 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule2])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule2])
      have h7 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule2])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S3_2_2.rule2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S3_2_2.rule2_nondegenerate_real

theorem OSR.Rubi.S3_2_2.rule3_complex : OSR.Rubi.S3_2_2.rule3.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S3_2_2.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S3_2_2.rule3, OSR.Rubi.S3_2_2.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S3_2_2.rule3_nondegenerate_complex

theorem OSR.Rubi.S3_2_2.rule3_real : OSR.Rubi.S3_2_2.rule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S3_2_2.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S3_2_2.rule3, OSR.Rubi.S3_2_2.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S3_2_2.rule3_nondegenerate_real

theorem OSR.Rubi.S3_2_2.rule8_real : OSR.Rubi.S3_2_2.rule8.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S3_2_2.rule8_nondegenerate) rfl []
    (by simp [OSR.Rubi.S3_2_2.rule8, OSR.Rubi.S3_2_2.rule8_nondegenerate]) (by simp)
    OSR.Rubi.S3_2_2.rule8_nondegenerate_real

theorem OSR.Rubi.S3_2_2.rule9_real : OSR.Rubi.S3_2_2.rule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S3_2_2.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S3_2_2.rule9, OSR.Rubi.S3_2_2.rule9_nondegenerate]) (by simp)
    OSR.Rubi.S3_2_2.rule9_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S3_2_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule13_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "h" = h, env "i" = i, env "q" = q,
      env "A" = A, env "B" = B, env "e" = e, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "d" = d, env "mn" = mn, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain rfl : mn = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨⟨H12, H13⟩, ⟨⟨H14, H15⟩, H16⟩, H17⟩ := hF
  have hp1 := L.int_pow (v := a + b * x) (e := (k1 : 𝕜)) (r := (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hz1 : (c + d * x) ^ (-k1) = ((c + d
      * x) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H15) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.int_pow (v := c + d * x) (e := -(k1 : 𝕜)) (r := ((c + d
      * x) ^ k1)⁻¹) (-k1) (L.pow.ne_zero _ _ H15)
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H15))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H16 H17 ⊢
  exact ⟨⟨H12, H13⟩, ⟨⟨hp1.1, hp3.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H15))⟩, H16⟩, H17⟩

theorem rule13_fractional_real : rule13.HoldsF .real := rule13_linear Laws.real

theorem rule13_fractional_complex : rule13.HoldsF .complex := rule13_linear Laws.complex

theorem rule15_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "w0" = w0, env "w1" = w1, env "m" = m, env "y0" = y0, env "y1" = y1, env "q" = q,
      env "A" = A, env "B" = B, env "e" = e, env "u0" = u0, env "u1" = u1, env "n" = n,
      env "v0" = v0, env "v1" = v1, env "mn" = mn, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : mn = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨⟨H11, H12⟩, ⟨⟨H13, H14⟩, H15⟩, H16⟩ := hF
  have hp1 := L.int_pow (v := u0 + u1 * x) (e := (k1 : 𝕜)) (r := (u0 + u1
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (rfl)
  have hz1 : (v0 + v1 * x) ^ (-k1) = ((v0 + v1
      * x) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H14) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.int_pow (v := v0 + v1 * x) (e := -(k1 : 𝕜)) (r := ((v0 + v1
      * x) ^ k1)⁻¹) (-k1) (L.pow.ne_zero _ _ H14)
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := v0 + v1 * x) (e := (k1 : 𝕜)) (r := (v0 + v1
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H14))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H15 H16 ⊢
  exact ⟨⟨H11, H12⟩, ⟨⟨hp1.1, hp3.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H14))⟩, H15⟩, H16⟩

theorem rule15_fractional_real : rule15.HoldsF .real := rule15_linear Laws.real

theorem rule15_fractional_complex : rule15.HoldsF .complex := rule15_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule18_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.reduction (derivative% rule18) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff,
      Smooth] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "h" = h₀, env "m" = m, env "A" = A, env "B" = B,
      env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  have hn1 : b * d ≠ 0 := by
    rw [show b * d = b * d by ring]
    exact mul_ne_zero (H6) (H7)
  obtain rfl : f = a * c * h₀ / (b * d) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hn2 : b * d ≠ 0 := by
    rw [show b * d = b * d by ring]
    exact mul_ne_zero (H6) (H7)
  obtain rfl : g = h₀ * (a * d + b * c) / (b * d) := (eq_div_iff (hn2)).2
      (by linear_combination hq2)
  have hv1 : c + d * x ≠ 0 := hF.2.1.1.1
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hn3 : a + b * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show (a + b * x) * (c + d * x)⁻¹ = (a + b * x) * (1 / (c + d * x)) by
        field_simp, h, zero_mul])
  have hz1 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_shift (n := k1) H6 (-1) 0 (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) H7 (-1) 0 (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.int_pow (v := a * c * h₀ / (b * d) + h₀ * (a * d + b * c) /
      (b * d) * x + h₀ * x ^ 2) (e := (k1 : 𝕜)) (r := h₀ ^ k1 * (a + b * x) ^ k1 *
      (c + d * x) ^ k1 * (b ^ k1)⁻¹ * (d ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a * c * h₀ / (b * d) + h₀ * (a * d + b * c) / (b * d) * x + h₀ * x ^ 2 = h₀ *
          (a + b * x) * (c + d * x) * b ^ (-1 : ℤ) * d ^ (-1 : ℤ) by
          (field_simp <;> ring), mul_zpow, mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b,
            ← zpow_mul d, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2])
  have hp2 := L.int_pow (v := h₀) (e := (k1 : 𝕜)) (r := h₀ ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := b) (e := (k1 : 𝕜)) (r := b ^ k1) k1 (H6)
      (by ring) (rfl)
  have hp4 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H7)
      (by ring) (rfl)
  have hn4 : a + b * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hp5 := L.int_pow (v := a + b * x) (e := (k1 : 𝕜)) (r := (a + b * x) ^ k1) k1 (hn4)
      (by ring) (rfl)
  have hp6 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d * x) ^ k1) k1 (hv1)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨hp5.1, hp6.1⟩, ⟨⟨hv1, H12⟩, H13⟩, H14⟩, ⟨hp2.1, ⟨hp3.1, hp4.1⟩, mul_ne_zero
      ((zpow_ne_zero k1 H6)) ((zpow_ne_zero k1 H7))⟩, ?_⟩
  ring

theorem rule18_fractional_real : rule18.HoldsF .real := rule18_reduction Laws.real

theorem rule18_fractional_complex : rule18.HoldsF .complex := rule18_reduction Laws.complex

theorem rule19_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.reduction (derivative% rule19) rfl (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff,
      Smooth] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "h" = h₀, env "m" = m, env "A" = A, env "B" = B,
      env "e" = e, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "d" = d, env "mn" = mn,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, hq2, hq3, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : mn = -(k1 : 𝕜) := by linear_combination hq1
  have hn1 : b * d ≠ 0 := by
    rw [show b * d = b * d by ring]
    exact mul_ne_zero (H6) (H7)
  obtain rfl : f = a * c * h₀ / (b * d) := (eq_div_iff (hn1)).2 (by linear_combination hq2)
  have hn2 : b * d ≠ 0 := by
    rw [show b * d = b * d by ring]
    exact mul_ne_zero (H6) (H7)
  obtain rfl : g = h₀ * (a * d + b * c) / (b * d) := (eq_div_iff (hn2)).2
      (by linear_combination hq3)
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hz1 : b ^ (-k2) = (b ^ k2)⁻¹ := zpow_shift (n := k2) H6 (-1) 0 (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : d ^ (-k2) = (d ^ k2)⁻¹ := zpow_shift (n := k2) H7 (-1) 0 (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.int_pow (v := a * c * h₀ / (b * d) + h₀ * (a * d + b * c) /
      (b * d) * x + h₀ * x ^ 2) (e := (k2 : 𝕜)) (r := h₀ ^ k2 * (a + b * x) ^ k2 *
      (c + d * x) ^ k2 * (b ^ k2)⁻¹ * (d ^ k2)⁻¹) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a * c * h₀ / (b * d) + h₀ * (a * d + b * c) / (b * d) * x + h₀ * x ^ 2 = h₀ *
          (a + b * x) * (c + d * x) * b ^ (-1 : ℤ) * d ^ (-1 : ℤ) by
          (field_simp <;> ring), mul_zpow, mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b,
            ← zpow_mul d, show (-1 : ℤ) * k2 = -k2 by ring, hz1, hz2])
  have hp2 := L.int_pow (v := a + b * x) (e := (k1 : 𝕜)) (r := (a + b * x) ^ k1) k1
      (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz3 : (c + d * x) ^ (-k1) = ((c + d * x) ^ k1)⁻¹ := zpow_shift (n := k1)
      (L.pow.ne_zero _ _ H12) (-1) 0 (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := c + d * x) (e := -(k1 : 𝕜)) (r := ((c + d * x) ^ k1)⁻¹) (-k1)
      (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (hz3)
  have hp4 := L.int_pow (v := h₀) (e := (k2 : 𝕜)) (r := h₀ ^ k2) k2 (H2)
      (by ring) (rfl)
  have hp5 := L.int_pow (v := b) (e := (k2 : 𝕜)) (r := b ^ k2) k2 (H6)
      (by ring) (rfl)
  have hp6 := L.int_pow (v := d) (e := (k2 : 𝕜)) (r := d ^ k2) k2 (H7)
      (by ring) (rfl)
  have hp7 := L.int_pow (v := a + b * x) (e := (k2 : 𝕜)) (r := (a + b * x) ^ k2) k2
      ((L.pow.ne_zero _ _ H11))
      (by ring) (rfl)
  have hp8 := L.int_pow (v := c + d * x) (e := (k2 : 𝕜)) (r := (c + d * x) ^ k2) k2
      ((L.pow.ne_zero _ _ H12))
      (by ring) (rfl)
  have hp9 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d * x) ^ k1) k1
      ((L.pow.ne_zero _ _ H12))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H13 H14 ⊢
  refine ⟨⟨⟨hp7.1, hp8.1⟩, ⟨⟨hp2.1, hp9.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H12))⟩, H13⟩, H14⟩,
      ⟨hp4.1, ⟨hp5.1, hp6.1⟩, mul_ne_zero ((zpow_ne_zero k2 H6)) ((zpow_ne_zero k2 H7))⟩, ?_⟩
  ring

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_reduction Laws.real

theorem rule19_fractional_complex : rule19.HoldsF .complex := rule19_reduction Laws.complex

theorem rule3_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule3.x rule3.conditions rule3.body rule3.result rule3.integrals
        rule3.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have hq := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hq₂ := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hm := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hn := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 4) rfl))
  have hb := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 11) rfl))
  have hd := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 12) rfl))
  simp [Dom, val, CondVal] at h0 hq hq₂ hm hn hb hd
  obtain ⟨k, hm⟩ := hm
  obtain ⟨j, hn⟩ := hn
  have i1 : (k : 𝕂) + j + 1 = ((k + j + 1 : ℤ) : 𝕂) := by push_cast; rfl
  have i2 : (k : 𝕂) + j + 2 = ((k + j + 2 : ℤ) : 𝕂) := by push_cast; rfl
  refine ⟨fun _ => ((env "b") * (env "c") + -((env "a") * (env "d"))) ^ (k + j + 1) * ((env "g") *
      ((env "b"))⁻¹) ^ k * ((env "i") * ((env "d"))⁻¹) ^ j, fun v => ((env "a") + (env "b") * v) *
      ((env "c") + (env "d") * v)⁻¹, fun v hF => ?_⟩
  simp only [rule3, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  rw [hm, hn] at hF ⊢
  obtain ⟨⟨k₁, k₅⟩, ⟨⟨hu, k₂⟩, k₃⟩, k₄⟩ := hF
  have hf : (env "f") + (env "g") * v = (env "g") * ((env "b"))⁻¹ * ((env "a") + (env "b") * v) :=
      by field_simp; linear_combination hq
  have h1 := L.pow.ne_zero _ _ k₁
  rw [hf] at h1
  have hW := right_ne_zero_of_mul h1
  have hg := left_ne_zero_of_mul h1
  have hh : (env "h") + (env "i") * v = (env "i") * ((env "d"))⁻¹ * ((env "c") + (env "d") * v) :=
      by field_simp; linear_combination hq₂
  have hi := left_ne_zero_of_mul (hh ▸ L.pow.ne_zero _ _ k₅)
  have hy : (env "b") + -((env "d") * (((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹)) = ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ := by field_simp; ring
  have hy0 : ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hu)
  have hder : HasStrictDerivAt (fun v => ((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹) (((env "b") * (env "c") + -((env "a") * (env "d"))) * (((env "c") +
      (env "d") * v) ^ 2)⁻¹) v := by
    refine ((hasStrictDerivAt_affine _ _ v).fun_mul
      (show HasStrictDerivAt (fun v => ((env "c") + (env "d") * v)⁻¹) (-(((env "c") +
          (env "d") * v) ^ 2)⁻¹ * (env "d")) v from
        (hasStrictDerivAt_inv hu).comp v (hasStrictDerivAt_affine _ _ v))).congr_deriv ?_
    field_simp; ring
  rw [hy]
  simp only [i2, L.pow.pow_int]
  refine ⟨hasDerivAt_const _ _, hu, fun E hE _ => ?_, ⟨⟨L.pow.int_defined _ _ (mul_ne_zero hW
      (inv_ne_zero hu)), ⟨k₂, k₃⟩, k₄⟩, L.pow.int_defined _ _ hy0, zpow_ne_zero _ hy0⟩, _,
    hder, mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hu)), ?_⟩
  · simp only [hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "c" (by decide)
      (by decide), hE "d" (by decide) (by decide), hE "g" (by decide) (by decide), hE "i"
      (by decide) (by decide), hE "m" (by decide) (by decide), hE "q" (by decide) (by decide), hm,
      hn, i1, L.pow.pow_int, and_true]
    exact ⟨⟨L.pow.int_defined _ _ h0, hb, L.pow.int_defined _ _ hg⟩, hd, L.pow.int_defined _ _ hi⟩
  · generalize P.pow ((env "A") + (env "B") * I.ln ((env "e") * P.pow (((env "a") +
      (env "b") * v) * ((env "c") + (env "d") * v)⁻¹) (env "n"))) (env "p") = T
    rw [hf, hh]
    generalize ((env "b") * (env "c") + -((env "a") * (env "d"))) = D' at h0 ⊢
    generalize ((env "c") + (env "d") * v) = U' at hu ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hu, zpow_ofNat]
    field_simp

theorem rule3_fractional_real : rule3.HoldsF .real := rule3_subst Laws.real

theorem rule3_fractional_complex : rule3.HoldsF .complex := rule3_subst Laws.complex

theorem rule8_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule8.x rule8.conditions rule8.body rule8.result rule8.integrals
        rule8.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have hm := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hn := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hq := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 5) rfl))
  have hd := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 13) rfl))
  simp [Dom, val, CondVal] at h0 hm hn hq hd
  obtain ⟨k, hm⟩ := hm
  obtain ⟨j, hn⟩ := hn
  have i1 : (j : 𝕂) + 1 = ((j + 1 : ℤ) : 𝕂) := by push_cast; rfl
  have i2 : (k : 𝕂) + j + 2 = ((k + j + 2 : ℤ) : 𝕂) := by push_cast; rfl
  refine ⟨fun _ => ((env "b") * (env "c") + -((env "a") * (env "d"))) ^ (j + 1) * ((env "i") *
      ((env "d"))⁻¹) ^ j, fun v => ((env "a") + (env "b") * v) * ((env "c") + (env "d") * v)⁻¹,
      fun v hF => ?_⟩
  simp only [rule8, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  rw [hm, hn] at hF ⊢
  obtain ⟨⟨k₁, k₅⟩, ⟨⟨hu, k₂⟩, k₃⟩, k₄⟩ := hF
  have hh : (env "h") + (env "i") * v = (env "i") * ((env "d"))⁻¹ * ((env "c") + (env "d") * v) :=
      by field_simp; linear_combination hq
  have hi := left_ne_zero_of_mul (hh ▸ L.pow.ne_zero _ _ k₅)
  have h1 := L.pow.ne_zero _ _ k₁
  have hM : (env "b") * (env "f") + -((env "a") * (env "g")) + ((env "c") *
      (env "g") + -((env "d") * (env "f"))) * (((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹) = ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "f") +
      (env "g") * v) * ((env "c") + (env "d") * v)⁻¹ := by field_simp; ring
  rw [hM]
  have hy : (env "b") + -((env "d") * (((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹)) = ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ := by field_simp; ring
  have hy0 : ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hu)
  have hder : HasStrictDerivAt (fun v => ((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹) (((env "b") * (env "c") + -((env "a") * (env "d"))) * (((env "c") +
      (env "d") * v) ^ 2)⁻¹) v := by
    refine ((hasStrictDerivAt_affine _ _ v).fun_mul
      (show HasStrictDerivAt (fun v => ((env "c") + (env "d") * v)⁻¹) (-(((env "c") +
          (env "d") * v) ^ 2)⁻¹ * (env "d")) v from
        (hasStrictDerivAt_inv hu).comp v (hasStrictDerivAt_affine _ _ v))).congr_deriv ?_
    field_simp; ring
  rw [hy]
  simp only [i2, L.pow.pow_int]
  refine ⟨hasDerivAt_const _ _, hu, fun E hE _ => ?_, ⟨⟨L.pow.int_defined _ _ (mul_ne_zero
      (mul_ne_zero h0 h1) (inv_ne_zero hu)), ⟨k₂, k₃⟩, k₄⟩, L.pow.int_defined _ _ hy0,
      zpow_ne_zero _ hy0⟩, _,
    hder, mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hu)), ?_⟩
  · simp only [hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "c" (by decide)
      (by decide), hE "d" (by decide) (by decide), hE "i" (by decide) (by decide), hE "q"
      (by decide) (by decide), hn, i1, L.pow.pow_int, and_true]
    exact ⟨L.pow.int_defined _ _ h0, hd, L.pow.int_defined _ _ hi⟩
  · generalize P.pow ((env "A") + (env "B") * I.ln ((env "e") * P.pow (((env "a") +
      (env "b") * v) * ((env "c") + (env "d") * v)⁻¹) (env "n"))) (env "p") = T
    rw [hh]
    generalize ((env "b") * (env "c") + -((env "a") * (env "d"))) = D' at h0 ⊢
    generalize ((env "c") + (env "d") * v) = U' at hu ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hu, zpow_ofNat]
    field_simp

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_subst Laws.real

theorem rule8_fractional_complex : rule8.HoldsF .complex := rule8_subst Laws.complex

end

end OSR.Rubi.S3_2_2
