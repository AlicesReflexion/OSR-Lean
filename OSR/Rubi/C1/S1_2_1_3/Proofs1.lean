module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.C1.S1_2_1_3.Lemmas
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PerfectSquarePower
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSR.Rubi.C1.S1_2_1_2.RuleLemmas

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_3

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem twoFactors_holds (C : Calc I) : rule4_constant.HoldsIn I := by
  exact Toolkit.extract C S1_2_1_2.rule1_constant.conditions Toolkit.Statements.twoPowers Toolkit.Statements.quadratic Toolkit.Statements.constantFactor_scalar (by decide)
    (by simp [Toolkit.Statements.twoPowers, Toolkit.Statements.onePower, Toolkit.Statements.linearParts_affine, Defined, Ok, Expr.varList, imp_iff_not_or, or_comm]) Toolkit.constantQuadratic

theorem rule4_constant_real : rule4_constant.Holds .real :=
  twoFactors_holds Calc.real

theorem rule4_constant_complex : rule4_constant.Holds .complex :=
  twoFactors_holds Calc.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem r1213c8_proof (I : Interp K) : AntiderivRecHolds I "x"
    rule8.conditions rule8.body rule8.result rule8.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : env "m"=env "n" := by
    have H := (guards (.eq (.var "m") (.var "n")) (by simp [rule8])).2.2
    simpa [eval] using H
  have E1 : ((env "e"*env "f")+(env "d"*env "g"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int (0))) (by simp [rule8])).2.2
    simpa [eval] using H
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rule8,Defined,eval,E0,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule8,Defined,eval,E0,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "d"*env "f")+(env "e"*env "g"*(z^2)))=(env "d"+(env "e"*z))*(env "f"+(env "g"*z)) := by
    linear_combination -z*E1
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rule8,Defined,eval,E0,hn,hp,i2,i3,i4] at hz
    normalise [rule8,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rule8,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_zpow]

theorem rule8_real : rule8.Holds .real := r1213c8_proof Interp.real

theorem rule8_complex : rule8.Holds .complex := r1213c8_proof Interp.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1213c9_proof  (I : Interp K) : AntiderivRecHolds I "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  constructor
  · intro j mem
    simplifyExpr [rule9,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rule9,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rule9.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule9.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rule9,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule9,Defined,eval,im,i2,i4,recEnv]
    · have h := (h1.const_mul ((env "b"))).add (h2.const_mul ((1:K)))
      have hs := source.self_of_nhds
      simplifyExpr [rule9,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rule9,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [rule9,Defined,eval,im,i2,i4]
        ring

theorem rule9_real : rule9.Holds .real := r1213c9_proof _

theorem rule9_complex : rule9.Holds .complex := r1213c9_proof _

end

section
open OSR OSR.Calculus

def rule4_nondegenerate : CRule := {rule4 with
  id := rule4.id ++ "_nondegenerate", conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "p")] ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1213c4Nondeg_weighted [CharZero K] (I : Interp K) :
    WeightedStep I rule4_nondegenerate.conditions rule4_nondegenerate.body rule4_nondegenerate.integrals[0].2 _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rule4_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,Cond.Holds] at rel
  have guard := gs rule4_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,Cond.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm,hn] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm,hn,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm,hn,hp,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := square_power (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind

theorem rule4_nondegenerate_real : rule4_nondegenerate.Holds .real := scaled (C:=_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient) (by decide) (r1213c4Nondeg_weighted _)

theorem rule4_nondegenerate_complex : rule4_nondegenerate.Holds .complex := scaled (C:=_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient) (by decide) (r1213c4Nondeg_weighted _)

theorem r1213c2_weighted  :
    WeightedStep Interp.real rule2.conditions rule2.body rule2.integrals[0].2 _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs rule2.conditions[0] (by exact List.getElem_mem ..)
  project [rule2,weightedEnv,Defined,eval,im,i2,Interp.real,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio,Cond.Holds] at rel
  have ratioPos := gs rule2.conditions[1] (by exact List.getElem_mem ..)
  project [rule2,weightedEnv,Defined,eval,im,i2,Interp.real,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio,Cond.Holds] at ratioPos
  rcases hm : intValue? (env "m") with _|jm
  · project [rule2,weightedEnv,Defined,eval,im,i2,Interp.real,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio,hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [rule2,weightedEnv,Defined,eval,im,i2,Interp.real,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio,hm,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rule2,weightedEnv,Defined,eval,im,i2,Interp.real,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio,hm,hn,hp] at source
  have vm := (intValue?_eq _ _).1 hm
  have vj := (intValue?_eq _ _).1 hn
  have hsum : intValue? (env "m"+env "n")=some (jm+jn) := (intValue?_eq _ _).2 (by rw [vm,vj];push_cast;ring)
  project [rule2,weightedEnv,Defined,eval,im,i2,Interp.real,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio,hm,hn,hp,hsum] at source ⊢
  have hg := ratioPos.1
  have he : env "e"≠0 := left_ne_zero_of_mul (ne_of_gt ratioPos.2)
  have fac := proportional (env "f") (env "g") (env "d") (env "e") z hg (by linear_combination -rel)
  have first (neg : jm<0) : env "f"+env "g"*z≠0 := by
    have h : env "d"+env "e"*z≠0 := by grind
    rw [fac] at h
    exact right_ne_zero_of_mul h
  obtain ⟨dom,val⟩ := sumlaw (env "f"+env "g"*z) jm jn first (by grind)
  rw [fac,mul_zpow,val]
  grind

theorem rule2_real : rule2.Holds .real := scaled (C:=_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio) (by decide) (r1213c2_weighted)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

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

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

def rule5_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_3_r5_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "g")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)]
  priority := 3440
  description := "RUBI 1.2.1.3 #5"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#5"

def rule6_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_3_r7_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 2))) (.int 0)]
  priority := 3460
  description := "RUBI 1.2.1.3 #7"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:7" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#7"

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

set_option maxHeartbeats 1000000 in
theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
    rule5_nondegenerate.result
  intro env hc t hF
  have hr0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hr1 : (env "m" + (2 * env "p")) + 3 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hr2 : ((2 * env "c") * env "f") + (((-1) * env "b") * env "g") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)) (by simp [rule5_nondegenerate])
  have hn3_0 : env "b" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : (env "e" * env "f") + (((-1) * env "d") * env "g") ≠ 0 := by
    have h := hc3
    simp [Cond.Holds, Defined, eval] at h
    intro h0; apply h.2; linear_combination h0
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "c") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  have hdc : env "c" ≠ 0 := by
    intro hzc
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "a") * hzc
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule5_nondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule5_nondegenerate, Defined, eval, Interp.real, emm1, emk1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn3_0 hn3_1 hn3_2 hda hdc ⊢
    tauto
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w)
        rule5_nondegenerate.result) =
            fun w => ((((((-1) * env "f") * env "g") * ((env "d" + (env "e" * w))) ^ (m + 1)) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            (((env "b" * (env "p" + 1)) *
            ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹) := by
      funext w
      simp [rule5_nondegenerate, eval, Interp.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule5_nondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rule5_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((hasDerivAt_const t ((((-1) * env "f") *
        env "g"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((env "b" * (env "p" + 1)) * ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hr1c : (((m : ℤ) : ℝ) + (2 * ((k : ℤ) : ℝ))) + 3 - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hr1
    have hn3_1c : ((k : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (0) * hr0 +
            (-env "a"*env "e"*env "f"*env "g"/3 + env "b"*env "d"*env "g"^2*t/3 -
            env "b"*env "e"*env "f"^2/3 - env "b"*env "e"*env "f"*env "g"*t -
            2*env "c"*env "d"*env "f"*env "g"*t/3 - env "c"*env "e"*env "f"*env "g"*t^2) * hr1c +
            (0) * hr2
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "e"*env "f"^2*Pk/2 +
            env "b"*env "d"*env "f"*env "g"*Pk*t*((k : ℤ) : ℝ)/2 +
            3*env "b"*env "d"*env "f"*env "g"*Pk*t/4 + env "b"*env "e"*env "f"^2*Pk*t/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2*((k : ℤ) : ℝ)/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2) * hr0 +
            (env "a"*env "b"^2*env "d"*env "g"^2*Pk*t/2 -
            env "a"*env "b"^2*env "e"*env "f"^2*Pk/2 -
            env "a"*env "b"^2*env "e"*env "f"*env "g"*Pk*t -
            env "b"^3*env "d"*env "f"*env "g"*Pk*t/4 + env "b"^3*env "d"*env "g"^2*Pk*t^2/2 -
            env "b"^3*env "e"*env "f"^2*Pk*t/2 - 5*env "b"^3*env "e"*env "f"*env "g"*Pk*t^2/4 -
            env "b"^2*env "c"*env "d"*env "f"*env "g"*Pk*t^2 +
            env "b"^2*env "c"*env "d"*env "g"^2*Pk*t^3/2 -
            env "b"^2*env "c"*env "e"*env "f"^2*Pk*t^2/2 -
            2*env "b"^2*env "c"*env "e"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "d"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "e"*env "f"*env "g"*Pk*t^4) * hr1c +
            (env "a"^2*env "e"*env "f"*Pk + env "a"*env "b"*env "d"*env "g"*Pk*t/2 +
            env "a"*env "b"*env "e"*env "f"*Pk*t + env "b"^2*env "d"*env "g"*Pk*t^2/2 +
            env "b"^2*env "e"*env "f"*Pk*t^2/4 + env "b"*env "c"*env "d"*env "g"*Pk*t^3/2) * hr2
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (-env "d"*env "e"*env "f"^2*Pm - env "e"^2*env "f"^2*Pm*t) * hr0 +
            (-env "a"*env "b"*env "d"*env "e"*env "f"*env "g"*Pm -
            env "a"*env "b"*env "e"^2*env "f"*env "g"*Pm*t -
            env "b"^2*env "d"*env "e"*env "f"*env "g"*Pm*t -
            env "b"^2*env "e"^2*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "d"*env "e"*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "e"^2*env "f"*env "g"*Pm*t^3) * hr1c +
            (-2*env "a"*env "d"*env "e"*env "f"*Pm - 2*env "a"*env "e"^2*env "f"*Pm*t -
            env "b"*env "d"^2*env "g"*Pm*t - env "b"*env "d"*env "e"*env "g"*Pm*t^2) * hr2
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : env "e" * env "f" + -(env "d" * env "g") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        field_simp
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "d"*env "e"*env "f"^2*Pk*Pm*((m : ℤ) : ℝ)/2 +
            env "a"*env "d"*env "e"*env "f"^2*Pk*Pm/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t*((m : ℤ) : ℝ)/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((k : ℤ) : ℝ)/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((m : ℤ) : ℝ)/4 +
            3*env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t*((m : ℤ) : ℝ)/2 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((k : ℤ) : ℝ) +
            3*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ)/4 +
            7*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/4 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2*((m : ℤ) : ℝ)/2 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((k : ℤ) : ℝ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℝ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3) * hr0 +
            (env "a"*env "b"^2*env "d"^2*env "g"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"^2*Pk*Pm/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t +
            env "a"*env "b"^2*env "d"*env "e"*env "g"^2*Pk*Pm*t^2/2 -
            env "a"*env "b"^2*env "e"^2*env "f"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^2 -
            env "b"^3*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"^3*env "d"^2*env "g"^2*Pk*Pm*t^2/2 -
            env "b"^3*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 -
            3*env "b"^3*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/2 +
            env "b"^3*env "d"*env "e"*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^3*env "e"^2*env "f"^2*Pk*Pm*t^2/2 -
            5*env "b"^3*env "e"^2*env "f"*env "g"*Pk*Pm*t^3/4 -
            env "b"^2*env "c"*env "d"^2*env "f"*env "g"*Pk*Pm*t^2 +
            env "b"^2*env "c"*env "d"^2*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^2*env "c"*env "d"*env "e"*env "f"^2*Pk*Pm*t^2/2 -
            3*env "b"^2*env "c"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^3 +
            env "b"^2*env "c"*env "d"*env "e"*env "g"^2*Pk*Pm*t^4/2 -
            env "b"^2*env "c"*env "e"^2*env "f"^2*Pk*Pm*t^3/2 -
            2*env "b"^2*env "c"*env "e"^2*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "d"^2*env "f"*env "g"*Pk*Pm*t^3 -
            2*env "b"*env "c"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^5) * hr1c +
            (env "a"^2*env "d"*env "e"*env "f"*Pk*Pm*((m : ℤ) : ℝ) +
            env "a"^2*env "d"*env "e"*env "f"*Pk*Pm +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t*((m : ℤ) : ℝ) +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t*((m : ℤ) : ℝ)/2 +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t/2 +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t*((m : ℤ) : ℝ) +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ)/2 +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2/2 +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2*((m : ℤ) : ℝ) +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ)/2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2/2 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2*((m : ℤ) : ℝ)/4 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2/4 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℝ)/2 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3/2 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3*((m : ℤ) : ℝ)/4 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3/4 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3*((m : ℤ) : ℝ)/2 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4*((m : ℤ) : ℝ)/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4/2) * hr2

set_option maxHeartbeats 1000000 in
theorem rule5_nondegenerate_complex : rule5_nondegenerate.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
    rule5_nondegenerate.result
  intro env hc t hF
  have hr0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hr1 : (env "m" + (2 * env "p")) + 3 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hr2 : ((2 * env "c") * env "f") + (((-1) * env "b") * env "g") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)) (by simp [rule5_nondegenerate])
  have hn3_0 : env "b" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : (env "e" * env "f") + (((-1) * env "d") * env "g") ≠ 0 := by
    have h := hc3
    simp [Cond.Holds, Defined, eval] at h
    intro h0; apply h.2; linear_combination h0
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "c") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  have hdc : env "c" ≠ 0 := by
    intro hzc
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "a") * hzc
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule5_nondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule5_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule5_nondegenerate, Defined, eval, Interp.complex, emm1, emk1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn3_0 hn3_1 hn3_2 hda hdc ⊢
    tauto
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w)
        rule5_nondegenerate.result) =
            fun w => ((((((-1) * env "f") * env "g") * ((env "d" + (env "e" * w))) ^ (m + 1)) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            (((env "b" * (env "p" + 1)) *
            ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹) := by
      funext w
      simp [rule5_nondegenerate, eval, Interp.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule5_nondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rule5_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((hasDerivAt_const t ((((-1) * env "f") *
        env "g"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((env "b" * (env "p" + 1)) * ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hr1c : (((m : ℤ) : ℂ) + (2 * ((k : ℤ) : ℂ))) + 3 - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hr1
    have hn3_1c : ((k : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (0) * hr0 +
            (-env "a"*env "e"*env "f"*env "g"/3 + env "b"*env "d"*env "g"^2*t/3 -
            env "b"*env "e"*env "f"^2/3 - env "b"*env "e"*env "f"*env "g"*t -
            2*env "c"*env "d"*env "f"*env "g"*t/3 - env "c"*env "e"*env "f"*env "g"*t^2) * hr1c +
            (0) * hr2
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "e"*env "f"^2*Pk/2 +
            env "b"*env "d"*env "f"*env "g"*Pk*t*((k : ℤ) : ℂ)/2 +
            3*env "b"*env "d"*env "f"*env "g"*Pk*t/4 + env "b"*env "e"*env "f"^2*Pk*t/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2*((k : ℤ) : ℂ)/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2) * hr0 +
            (env "a"*env "b"^2*env "d"*env "g"^2*Pk*t/2 -
            env "a"*env "b"^2*env "e"*env "f"^2*Pk/2 -
            env "a"*env "b"^2*env "e"*env "f"*env "g"*Pk*t -
            env "b"^3*env "d"*env "f"*env "g"*Pk*t/4 + env "b"^3*env "d"*env "g"^2*Pk*t^2/2 -
            env "b"^3*env "e"*env "f"^2*Pk*t/2 - 5*env "b"^3*env "e"*env "f"*env "g"*Pk*t^2/4 -
            env "b"^2*env "c"*env "d"*env "f"*env "g"*Pk*t^2 +
            env "b"^2*env "c"*env "d"*env "g"^2*Pk*t^3/2 -
            env "b"^2*env "c"*env "e"*env "f"^2*Pk*t^2/2 -
            2*env "b"^2*env "c"*env "e"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "d"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "e"*env "f"*env "g"*Pk*t^4) * hr1c +
            (env "a"^2*env "e"*env "f"*Pk + env "a"*env "b"*env "d"*env "g"*Pk*t/2 +
            env "a"*env "b"*env "e"*env "f"*Pk*t + env "b"^2*env "d"*env "g"*Pk*t^2/2 +
            env "b"^2*env "e"*env "f"*Pk*t^2/4 + env "b"*env "c"*env "d"*env "g"*Pk*t^3/2) * hr2
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (-env "d"*env "e"*env "f"^2*Pm - env "e"^2*env "f"^2*Pm*t) * hr0 +
            (-env "a"*env "b"*env "d"*env "e"*env "f"*env "g"*Pm -
            env "a"*env "b"*env "e"^2*env "f"*env "g"*Pm*t -
            env "b"^2*env "d"*env "e"*env "f"*env "g"*Pm*t -
            env "b"^2*env "e"^2*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "d"*env "e"*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "e"^2*env "f"*env "g"*Pm*t^3) * hr1c +
            (-2*env "a"*env "d"*env "e"*env "f"*Pm - 2*env "a"*env "e"^2*env "f"*Pm*t -
            env "b"*env "d"^2*env "g"*Pm*t - env "b"*env "d"*env "e"*env "g"*Pm*t^2) * hr2
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : env "e" * env "f" + -(env "d" * env "g") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        field_simp
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "d"*env "e"*env "f"^2*Pk*Pm*((m : ℤ) : ℂ)/2 +
            env "a"*env "d"*env "e"*env "f"^2*Pk*Pm/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t*((m : ℤ) : ℂ)/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((k : ℤ) : ℂ)/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((m : ℤ) : ℂ)/4 +
            3*env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t*((m : ℤ) : ℂ)/2 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((k : ℤ) : ℂ) +
            3*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ)/4 +
            7*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/4 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2*((m : ℤ) : ℂ)/2 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((k : ℤ) : ℂ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℂ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3) * hr0 +
            (env "a"*env "b"^2*env "d"^2*env "g"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"^2*Pk*Pm/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t +
            env "a"*env "b"^2*env "d"*env "e"*env "g"^2*Pk*Pm*t^2/2 -
            env "a"*env "b"^2*env "e"^2*env "f"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^2 -
            env "b"^3*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"^3*env "d"^2*env "g"^2*Pk*Pm*t^2/2 -
            env "b"^3*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 -
            3*env "b"^3*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/2 +
            env "b"^3*env "d"*env "e"*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^3*env "e"^2*env "f"^2*Pk*Pm*t^2/2 -
            5*env "b"^3*env "e"^2*env "f"*env "g"*Pk*Pm*t^3/4 -
            env "b"^2*env "c"*env "d"^2*env "f"*env "g"*Pk*Pm*t^2 +
            env "b"^2*env "c"*env "d"^2*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^2*env "c"*env "d"*env "e"*env "f"^2*Pk*Pm*t^2/2 -
            3*env "b"^2*env "c"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^3 +
            env "b"^2*env "c"*env "d"*env "e"*env "g"^2*Pk*Pm*t^4/2 -
            env "b"^2*env "c"*env "e"^2*env "f"^2*Pk*Pm*t^3/2 -
            2*env "b"^2*env "c"*env "e"^2*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "d"^2*env "f"*env "g"*Pk*Pm*t^3 -
            2*env "b"*env "c"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^5) * hr1c +
            (env "a"^2*env "d"*env "e"*env "f"*Pk*Pm*((m : ℤ) : ℂ) +
            env "a"^2*env "d"*env "e"*env "f"*Pk*Pm +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t*((m : ℤ) : ℂ) +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t*((m : ℤ) : ℂ)/2 +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t/2 +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t*((m : ℤ) : ℂ) +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ)/2 +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2/2 +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2*((m : ℤ) : ℂ) +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ)/2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2/2 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2*((m : ℤ) : ℂ)/4 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2/4 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℂ)/2 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3/2 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3*((m : ℤ) : ℂ)/4 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3/4 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3*((m : ℤ) : ℂ)/2 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4*((m : ℤ) : ℂ)/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4/2) * hr2

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
    rule6_nondegenerate.result rule6_nondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hr1 : (env "m" + (2 * env "p")) + 3 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hn2 : ((2 * env "c") * env "f") + (((-1) * env "b") * env "g") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn2v : ((2 * env "c") * env "f") + (-env "b" * env "g") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn3 : ((2 * env "c") * env "d") + (((-1) * env "b") * env "e") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn3v : ((2 * env "c") * env "d") + (-env "b" * env "e") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 2))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn4_0 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc4
  have hdc : env "c" ≠ 0 := by
    intro hzc
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "a") * hzc
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn2 (by linear_combination (2*env "f") * hzc + (-env "g") * hzb)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule6_nondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkk, emm1, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule6_nondegenerate, Defined, eval, recEnv, Interp.real, emm1, emk1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn2 hn3 hn4_0 hdc ⊢
    try tauto
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 1) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkk, emm1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule6_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule6_nondegenerate.result) =
            fun w => ((((((-2) * env "c") * ((env "e" * env "f") + (((-1) * env "d") * env "g"))) *
            ((env "d" + (env "e" * w))) ^ (m + 1)) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            (((env "p" + 1) *
            ((((2 * env "c") * env "d") + (((-1) * env "b") * env "e"))) ^ 2))⁻¹) +
            ((((2 * env "c") * env "f") + (((-1) * env "b") * env "g")) *
            ((((2 * env "c") * env "d") + (((-1) * env "b") * env "e")))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule6_nondegenerate, eval, recEnv, Interp.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule6_nondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rule6_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((((-2) * env "c") *
        ((env "e" * env "f") +
        (((-1) * env "d") * env "g"))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((env "p" + 1) * ((((2 * env "c") * env "d") + (((-1) * env "b") * env "e"))) ^ 2))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hr1c : (((m : ℤ) : ℝ) + (2 * ((k : ℤ) : ℝ))) + 3 - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hr1
    have hn4_0c : ((k : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn4_0
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdn0 : 2 * env "c" * env "d" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "d"*env "e"*env "g"/2 + env "e"^2*env "f"/2) * hr0 +
            (env "b"^2*env "d"*env "e"*env "g"/2 - env "b"^2*env "e"^2*env "f"/2 +
            2*env "b"*env "c"*env "d"*env "e"*env "g"*t - 2*env "b"*env "c"*env "e"^2*env "f"*t +
            2*env "c"^2*env "d"*env "e"*env "g"*t^2 - 2*env "c"^2*env "e"^2*env "f"*t^2) * hr1c
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : 2 * env "c" * env "d" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "a"*env "d"*env "e"*env "g"*Pk/2 +
            env "a"*env "e"^2*env "f"*Pk/2 - env "b"*env "d"*env "e"*env "g"*Pk*t*((k : ℤ) : ℝ) -
            2*env "b"*env "d"*env "e"*env "g"*Pk*t + env "b"*env "e"^2*env "f"*Pk*t*((k : ℤ) : ℝ) +
            2*env "b"*env "e"^2*env "f"*Pk*t -
            env "c"*env "d"*env "e"*env "g"*Pk*t^2*((k : ℤ) : ℝ) -
            2*env "c"*env "d"*env "e"*env "g"*Pk*t^2 +
            env "c"*env "e"^2*env "f"*Pk*t^2*((k : ℤ) : ℝ) + 2*env "c"*env "e"^2*env "f"*Pk*t^2) *
            hr0 + (env "a"*env "b"^2*env "d"*env "e"*env "g"*Pk/2 -
            env "a"*env "b"^2*env "e"^2*env "f"*Pk/2 + env "b"^3*env "d"*env "e"*env "g"*Pk*t -
            env "b"^3*env "e"^2*env "f"*Pk*t + 3*env "b"^2*env "c"*env "d"*env "e"*env "g"*Pk*t^2 -
            3*env "b"^2*env "c"*env "e"^2*env "f"*Pk*t^2 +
            4*env "b"*env "c"^2*env "d"*env "e"*env "g"*Pk*t^3 -
            4*env "b"*env "c"^2*env "e"^2*env "f"*Pk*t^3 +
            2*env "c"^3*env "d"*env "e"*env "g"*Pk*t^4 - 2*env "c"^3*env "e"^2*env "f"*Pk*t^4) *
            hr1c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        have hdn0 : 2 * env "c" * env "d" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "d"^2*env "e"*env "g"*Pm*((m : ℤ) : ℝ)/2 -
            env "d"^2*env "e"*env "g"*Pm/2 + env "d"*env "e"^2*env "f"*Pm*((m : ℤ) : ℝ)/2 +
            env "d"*env "e"^2*env "f"*Pm/2 - env "d"*env "e"^2*env "g"*Pm*t*((m : ℤ) : ℝ)/2 -
            env "d"*env "e"^2*env "g"*Pm*t/2 + env "e"^3*env "f"*Pm*t*((m : ℤ) : ℝ)/2 +
            env "e"^3*env "f"*Pm*t/2) * hr0 +
            (env "b"^2*env "d"^2*env "e"*env "g"*Pm/2 - env "b"^2*env "d"*env "e"^2*env "f"*Pm/2 +
            env "b"^2*env "d"*env "e"^2*env "g"*Pm*t/2 - env "b"^2*env "e"^3*env "f"*Pm*t/2 +
            2*env "b"*env "c"*env "d"^2*env "e"*env "g"*Pm*t -
            2*env "b"*env "c"*env "d"*env "e"^2*env "f"*Pm*t +
            2*env "b"*env "c"*env "d"*env "e"^2*env "g"*Pm*t^2 -
            2*env "b"*env "c"*env "e"^3*env "f"*Pm*t^2 +
            2*env "c"^2*env "d"^2*env "e"*env "g"*Pm*t^2 -
            2*env "c"^2*env "d"*env "e"^2*env "f"*Pm*t^2 +
            2*env "c"^2*env "d"*env "e"^2*env "g"*Pm*t^3 - 2*env "c"^2*env "e"^3*env "f"*Pm*t^3) *
            hr1c
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : env "d" * 2 * env "c" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "a"*env "d"^2*env "e"*env "g"*Pk*Pm*((m : ℤ) : ℝ)/2 -
            env "a"*env "d"^2*env "e"*env "g"*Pk*Pm/2 +
            env "a"*env "d"*env "e"^2*env "f"*Pk*Pm*((m : ℤ) : ℝ)/2 +
            env "a"*env "d"*env "e"^2*env "f"*Pk*Pm/2 -
            env "a"*env "d"*env "e"^2*env "g"*Pk*Pm*t*((m : ℤ) : ℝ)/2 -
            env "a"*env "d"*env "e"^2*env "g"*Pk*Pm*t/2 +
            env "a"*env "e"^3*env "f"*Pk*Pm*t*((m : ℤ) : ℝ)/2 +
            env "a"*env "e"^3*env "f"*Pk*Pm*t/2 -
            env "b"*env "d"^2*env "e"*env "g"*Pk*Pm*t*((k : ℤ) : ℝ) -
            env "b"*env "d"^2*env "e"*env "g"*Pk*Pm*t*((m : ℤ) : ℝ) -
            2*env "b"*env "d"^2*env "e"*env "g"*Pk*Pm*t +
            env "b"*env "d"*env "e"^2*env "f"*Pk*Pm*t*((k : ℤ) : ℝ) +
            env "b"*env "d"*env "e"^2*env "f"*Pk*Pm*t*((m : ℤ) : ℝ) +
            2*env "b"*env "d"*env "e"^2*env "f"*Pk*Pm*t -
            env "b"*env "d"*env "e"^2*env "g"*Pk*Pm*t^2*((k : ℤ) : ℝ) -
            env "b"*env "d"*env "e"^2*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ) -
            2*env "b"*env "d"*env "e"^2*env "g"*Pk*Pm*t^2 +
            env "b"*env "e"^3*env "f"*Pk*Pm*t^2*((k : ℤ) : ℝ) +
            env "b"*env "e"^3*env "f"*Pk*Pm*t^2*((m : ℤ) : ℝ) +
            2*env "b"*env "e"^3*env "f"*Pk*Pm*t^2 -
            env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2*((k : ℤ) : ℝ) -
            env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ) -
            2*env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2 +
            env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2*((k : ℤ) : ℝ) +
            env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2*((m : ℤ) : ℝ) +
            2*env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2 -
            env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3*((k : ℤ) : ℝ) -
            env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3*((m : ℤ) : ℝ) -
            2*env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3 +
            env "c"*env "e"^3*env "f"*Pk*Pm*t^3*((k : ℤ) : ℝ) +
            env "c"*env "e"^3*env "f"*Pk*Pm*t^3*((m : ℤ) : ℝ) +
            2*env "c"*env "e"^3*env "f"*Pk*Pm*t^3) * hr0 +
            (env "a"*env "b"^2*env "d"^2*env "e"*env "g"*Pk*Pm/2 -
            env "a"*env "b"^2*env "d"*env "e"^2*env "f"*Pk*Pm/2 +
            env "a"*env "b"^2*env "d"*env "e"^2*env "g"*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "e"^3*env "f"*Pk*Pm*t/2 +
            env "b"^3*env "d"^2*env "e"*env "g"*Pk*Pm*t -
            env "b"^3*env "d"*env "e"^2*env "f"*Pk*Pm*t +
            env "b"^3*env "d"*env "e"^2*env "g"*Pk*Pm*t^2 - env "b"^3*env "e"^3*env "f"*Pk*Pm*t^2 +
            3*env "b"^2*env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2 -
            3*env "b"^2*env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2 +
            3*env "b"^2*env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3 -
            3*env "b"^2*env "c"*env "e"^3*env "f"*Pk*Pm*t^3 +
            4*env "b"*env "c"^2*env "d"^2*env "e"*env "g"*Pk*Pm*t^3 -
            4*env "b"*env "c"^2*env "d"*env "e"^2*env "f"*Pk*Pm*t^3 +
            4*env "b"*env "c"^2*env "d"*env "e"^2*env "g"*Pk*Pm*t^4 -
            4*env "b"*env "c"^2*env "e"^3*env "f"*Pk*Pm*t^4 +
            2*env "c"^3*env "d"^2*env "e"*env "g"*Pk*Pm*t^4 -
            2*env "c"^3*env "d"*env "e"^2*env "f"*Pk*Pm*t^4 +
            2*env "c"^3*env "d"*env "e"^2*env "g"*Pk*Pm*t^5 -
            2*env "c"^3*env "e"^3*env "f"*Pk*Pm*t^5) * hr1c

set_option maxHeartbeats 1000000 in
theorem rule6_nondegenerate_complex : rule6_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
    rule6_nondegenerate.result rule6_nondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hr1 : (env "m" + (2 * env "p")) + 3 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hn2 : ((2 * env "c") * env "f") + (((-1) * env "b") * env "g") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn2v : ((2 * env "c") * env "f") + (-env "b" * env "g") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn3 : ((2 * env "c") * env "d") + (((-1) * env "b") * env "e") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn3v : ((2 * env "c") * env "d") + (-env "b" * env "e") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 2))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn4_0 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc4
  have hdc : env "c" ≠ 0 := by
    intro hzc
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "a") * hzc
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn2 (by linear_combination (2*env "f") * hzc + (-env "g") * hzb)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule6_nondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule6_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkk, emm1, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule6_nondegenerate, Defined, eval, recEnv, Interp.complex, emm1, emk1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn2 hn3 hn4_0 hdc ⊢
    try tauto
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 1) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkk, emm1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule6_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule6_nondegenerate.result) =
            fun w => ((((((-2) * env "c") * ((env "e" * env "f") + (((-1) * env "d") * env "g"))) *
            ((env "d" + (env "e" * w))) ^ (m + 1)) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            (((env "p" + 1) *
            ((((2 * env "c") * env "d") + (((-1) * env "b") * env "e"))) ^ 2))⁻¹) +
            ((((2 * env "c") * env "f") + (((-1) * env "b") * env "g")) *
            ((((2 * env "c") * env "d") + (((-1) * env "b") * env "e")))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule6_nondegenerate, eval, recEnv, Interp.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule6_nondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rule6_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((((-2) * env "c") *
        ((env "e" * env "f") +
        (((-1) * env "d") * env "g"))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((env "p" + 1) * ((((2 * env "c") * env "d") + (((-1) * env "b") * env "e"))) ^ 2))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hr1c : (((m : ℤ) : ℂ) + (2 * ((k : ℤ) : ℂ))) + 3 - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hr1
    have hn4_0c : ((k : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn4_0
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdn0 : 2 * env "c" * env "d" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "d"*env "e"*env "g"/2 + env "e"^2*env "f"/2) * hr0 +
            (env "b"^2*env "d"*env "e"*env "g"/2 - env "b"^2*env "e"^2*env "f"/2 +
            2*env "b"*env "c"*env "d"*env "e"*env "g"*t - 2*env "b"*env "c"*env "e"^2*env "f"*t +
            2*env "c"^2*env "d"*env "e"*env "g"*t^2 - 2*env "c"^2*env "e"^2*env "f"*t^2) * hr1c
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : 2 * env "c" * env "d" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "a"*env "d"*env "e"*env "g"*Pk/2 +
            env "a"*env "e"^2*env "f"*Pk/2 - env "b"*env "d"*env "e"*env "g"*Pk*t*((k : ℤ) : ℂ) -
            2*env "b"*env "d"*env "e"*env "g"*Pk*t + env "b"*env "e"^2*env "f"*Pk*t*((k : ℤ) : ℂ) +
            2*env "b"*env "e"^2*env "f"*Pk*t -
            env "c"*env "d"*env "e"*env "g"*Pk*t^2*((k : ℤ) : ℂ) -
            2*env "c"*env "d"*env "e"*env "g"*Pk*t^2 +
            env "c"*env "e"^2*env "f"*Pk*t^2*((k : ℤ) : ℂ) + 2*env "c"*env "e"^2*env "f"*Pk*t^2) *
            hr0 + (env "a"*env "b"^2*env "d"*env "e"*env "g"*Pk/2 -
            env "a"*env "b"^2*env "e"^2*env "f"*Pk/2 + env "b"^3*env "d"*env "e"*env "g"*Pk*t -
            env "b"^3*env "e"^2*env "f"*Pk*t + 3*env "b"^2*env "c"*env "d"*env "e"*env "g"*Pk*t^2 -
            3*env "b"^2*env "c"*env "e"^2*env "f"*Pk*t^2 +
            4*env "b"*env "c"^2*env "d"*env "e"*env "g"*Pk*t^3 -
            4*env "b"*env "c"^2*env "e"^2*env "f"*Pk*t^3 +
            2*env "c"^3*env "d"*env "e"*env "g"*Pk*t^4 - 2*env "c"^3*env "e"^2*env "f"*Pk*t^4) *
            hr1c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        have hdn0 : 2 * env "c" * env "d" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "d"^2*env "e"*env "g"*Pm*((m : ℤ) : ℂ)/2 -
            env "d"^2*env "e"*env "g"*Pm/2 + env "d"*env "e"^2*env "f"*Pm*((m : ℤ) : ℂ)/2 +
            env "d"*env "e"^2*env "f"*Pm/2 - env "d"*env "e"^2*env "g"*Pm*t*((m : ℤ) : ℂ)/2 -
            env "d"*env "e"^2*env "g"*Pm*t/2 + env "e"^3*env "f"*Pm*t*((m : ℤ) : ℂ)/2 +
            env "e"^3*env "f"*Pm*t/2) * hr0 +
            (env "b"^2*env "d"^2*env "e"*env "g"*Pm/2 - env "b"^2*env "d"*env "e"^2*env "f"*Pm/2 +
            env "b"^2*env "d"*env "e"^2*env "g"*Pm*t/2 - env "b"^2*env "e"^3*env "f"*Pm*t/2 +
            2*env "b"*env "c"*env "d"^2*env "e"*env "g"*Pm*t -
            2*env "b"*env "c"*env "d"*env "e"^2*env "f"*Pm*t +
            2*env "b"*env "c"*env "d"*env "e"^2*env "g"*Pm*t^2 -
            2*env "b"*env "c"*env "e"^3*env "f"*Pm*t^2 +
            2*env "c"^2*env "d"^2*env "e"*env "g"*Pm*t^2 -
            2*env "c"^2*env "d"*env "e"^2*env "f"*Pm*t^2 +
            2*env "c"^2*env "d"*env "e"^2*env "g"*Pm*t^3 - 2*env "c"^2*env "e"^3*env "f"*Pm*t^3) *
            hr1c
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : env "d" * 2 * env "c" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "a"*env "d"^2*env "e"*env "g"*Pk*Pm*((m : ℤ) : ℂ)/2 -
            env "a"*env "d"^2*env "e"*env "g"*Pk*Pm/2 +
            env "a"*env "d"*env "e"^2*env "f"*Pk*Pm*((m : ℤ) : ℂ)/2 +
            env "a"*env "d"*env "e"^2*env "f"*Pk*Pm/2 -
            env "a"*env "d"*env "e"^2*env "g"*Pk*Pm*t*((m : ℤ) : ℂ)/2 -
            env "a"*env "d"*env "e"^2*env "g"*Pk*Pm*t/2 +
            env "a"*env "e"^3*env "f"*Pk*Pm*t*((m : ℤ) : ℂ)/2 +
            env "a"*env "e"^3*env "f"*Pk*Pm*t/2 -
            env "b"*env "d"^2*env "e"*env "g"*Pk*Pm*t*((k : ℤ) : ℂ) -
            env "b"*env "d"^2*env "e"*env "g"*Pk*Pm*t*((m : ℤ) : ℂ) -
            2*env "b"*env "d"^2*env "e"*env "g"*Pk*Pm*t +
            env "b"*env "d"*env "e"^2*env "f"*Pk*Pm*t*((k : ℤ) : ℂ) +
            env "b"*env "d"*env "e"^2*env "f"*Pk*Pm*t*((m : ℤ) : ℂ) +
            2*env "b"*env "d"*env "e"^2*env "f"*Pk*Pm*t -
            env "b"*env "d"*env "e"^2*env "g"*Pk*Pm*t^2*((k : ℤ) : ℂ) -
            env "b"*env "d"*env "e"^2*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ) -
            2*env "b"*env "d"*env "e"^2*env "g"*Pk*Pm*t^2 +
            env "b"*env "e"^3*env "f"*Pk*Pm*t^2*((k : ℤ) : ℂ) +
            env "b"*env "e"^3*env "f"*Pk*Pm*t^2*((m : ℤ) : ℂ) +
            2*env "b"*env "e"^3*env "f"*Pk*Pm*t^2 -
            env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2*((k : ℤ) : ℂ) -
            env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ) -
            2*env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2 +
            env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2*((k : ℤ) : ℂ) +
            env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2*((m : ℤ) : ℂ) +
            2*env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2 -
            env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3*((k : ℤ) : ℂ) -
            env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3*((m : ℤ) : ℂ) -
            2*env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3 +
            env "c"*env "e"^3*env "f"*Pk*Pm*t^3*((k : ℤ) : ℂ) +
            env "c"*env "e"^3*env "f"*Pk*Pm*t^3*((m : ℤ) : ℂ) +
            2*env "c"*env "e"^3*env "f"*Pk*Pm*t^3) * hr0 +
            (env "a"*env "b"^2*env "d"^2*env "e"*env "g"*Pk*Pm/2 -
            env "a"*env "b"^2*env "d"*env "e"^2*env "f"*Pk*Pm/2 +
            env "a"*env "b"^2*env "d"*env "e"^2*env "g"*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "e"^3*env "f"*Pk*Pm*t/2 +
            env "b"^3*env "d"^2*env "e"*env "g"*Pk*Pm*t -
            env "b"^3*env "d"*env "e"^2*env "f"*Pk*Pm*t +
            env "b"^3*env "d"*env "e"^2*env "g"*Pk*Pm*t^2 - env "b"^3*env "e"^3*env "f"*Pk*Pm*t^2 +
            3*env "b"^2*env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2 -
            3*env "b"^2*env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2 +
            3*env "b"^2*env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3 -
            3*env "b"^2*env "c"*env "e"^3*env "f"*Pk*Pm*t^3 +
            4*env "b"*env "c"^2*env "d"^2*env "e"*env "g"*Pk*Pm*t^3 -
            4*env "b"*env "c"^2*env "d"*env "e"^2*env "f"*Pk*Pm*t^3 +
            4*env "b"*env "c"^2*env "d"*env "e"^2*env "g"*Pk*Pm*t^4 -
            4*env "b"*env "c"^2*env "e"^3*env "f"*Pk*Pm*t^4 +
            2*env "c"^3*env "d"^2*env "e"*env "g"*Pk*Pm*t^4 -
            2*env "c"^3*env "d"*env "e"^2*env "f"*Pk*Pm*t^4 +
            2*env "c"^3*env "d"*env "e"^2*env "g"*Pk*Pm*t^5 -
            2*env "c"^3*env "e"^3*env "f"*Pk*Pm*t^5) * hr1c

end

section
open Calculus

/-- RUBI 1.2.1.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 5 (OSR legacy ID). -/
def rule5_source : CRule := { rule5 with
  id := "integration.source_1_2_1_3_r5"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:5"
  priority := 101288
  description := "RUBI 1.2.1.3, source rule 5 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:5"
    "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#5" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := OSR.Rubi.S1_2_1_3.rule5.conditions ++
    [.ne (.var "e") (.int 0), .ne (.var "m") (.int 0), .ne (.var "f") (.int 0), .ne (.var "g") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Distribute the quadratic across the residuals without changing either exponent. -/
theorem r1213c9_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result
      rule9.integrals := by
  intro env _ t hF
  simp [rule9, DefinedF, evalF, recEnv] at hF ⊢
  refine ⟨hF, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul (env "b")).add h2 using 1
  ring

theorem rule9_fractional_real : rule9.HoldsF .real :=
  r1213c9_holdsF Interp.real PowerExt.real

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  r1213c9_holdsF Interp.complex PowerExt.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem twoFactors_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule4_constant.conditions rule4_constant.body rule4_constant.result
      rule4_constant.integrals := by
  intro env hcs t hF
  simp [rule4_constant, Toolkit.Statements.twoPowers, Toolkit.Statements.onePower, Toolkit.Statements.constantFactor_scalar, Toolkit.Statements.quadratic, Toolkit.Statements.linearParts_affine, DefinedF, evalF,
    CondF, recEnv, K.pow_two] at hcs hF ⊢
  obtain ⟨hb, -, hc⟩ := hcs
  simp [hc] at hb hF ⊢
  simp [hb] at hF ⊢
  refine ⟨hF.1, fun Φ h1 => ⟨hF.2, ?_⟩⟩
  simpa only [mul_comm (P.pow (env "a") (env "p"))] using
    h1.const_mul (P.pow (env "a") (env "p"))

theorem rule4_constant_fractional_real : rule4_constant.HoldsF .real :=
  twoFactors_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule4_constant_fractional_complex : rule4_constant.HoldsF .complex :=
  twoFactors_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #4: the quadratic has discriminant `0`, and `p` is an integer. -/
theorem perfectSquare_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, evalF, recEnv, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h, hp, he, hm, hg, hn, ha, hb, hc, hp0⟩ := hcs
  obtain ⟨k, rfl⟩ := eq_intCast hp
  obtain ⟨hD, hQ⟩ := hF
  have hL := fun x hx => Toolkit.perfectSquare_pow K k h hc x hx
  have hck := zpow_ne_zero k hc
  refine ⟨⟨hD, hQ.mono fun x hx => (hL x hx).1⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simpa [K.pow_int] using And.intro (K.int_defined c k hc) (Or.inl hck)
  · rw [(hL t hQ.self_of_nhds).2]
    exact (hΦ.const_mul _).congr_deriv (by ring)

theorem rule4_fractional_real : rule4.HoldsF .real :=
  perfectSquare_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule4_fractional_complex : rule4.HoldsF .complex :=
  perfectSquare_holdsF Interp.complex PowerExt.complex PowerCalc.complex

theorem rubi1213r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
      rule5_nondegenerate.result := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, evalF, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨hq, hm, hf, hn⟩ := hcs
  obtain ⟨hL, hQ⟩ := hF
  let D := b * (p + 1) * (e * f + -(d * g))
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hn.1.1 hn.1.2) hn.2
  refine ⟨⟨⟨hL.mono fun _ h => K.defined_add_one h, hQ.mono fun _ h => K.defined_add_one h⟩,
    Or.inl hn⟩, ?_⟩
  have h1 := K.hasDerivAt_comp (f := fun v => d + e * v) (K.defined_add_one hL.self_of_nhds)
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have h2 := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2)
    (K.defined_add_one hQ.self_of_nhds) (Toolkit.hasDerivAt_quadratic_of a b c t)
  rw [K.pow_neg_one]
  convert ((h1.const_mul (-(f * g))).mul h2).mul_const D⁻¹ using 1
  · funext v
    simp only [Pi.mul_apply]
    ring
  simp only [add_sub_cancel_right, K.pow_add_one _ (K.ne_zero _ _ hL.self_of_nhds),
    K.pow_add_one _ (K.ne_zero _ _ hQ.self_of_nhds)]
  apply Eq.symm; apply (mul_inv_eq_iff_eq_mul₀ hD).2
  generalize P.pow (d + e * t) m = X, P.pow (a + b * t + c * t ^ 2) p = Y
  dsimp [D]
  have hm' : m + 1 = -2 * (p + 1) := by linear_combination hm
  rw [hm']
  have hc : c ≠ 0 := by
    intro h
    have hb2 : b ^ 2 = 0 := by simpa [h] using hq
    exact (pow_ne_zero 2 hn.1.1) hb2
  have hbf : b * f - 2 * a * g = 0 := by
    apply (mul_eq_zero.mp (show 2 * c * (b * f - 2 * a * g) = 0 by
      linear_combination g * hq + b * hf)).resolve_left (mul_ne_zero two_ne_zero hc)
  linear_combination X * Y * (p + 1) *
    (-(e * f) * hbf + -(d * g * t) * hf)

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi1213r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  rubi1213r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

theorem rubi1213r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
      rule6_nondegenerate.result rule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF, recEnv, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨hq, hm, -, hh, hp, -⟩ := hcs
  obtain ⟨hL, hQ⟩ := hF
  have hL' := hL.mono fun _ h => K.defined_add_one h
  have hQ' := hQ.mono fun _ h => K.defined_add_one h
  refine ⟨⟨hL', hQ⟩, fun Φ h1 => ⟨⟨⟨⟨hL', hQ'⟩, Or.inl ⟨hp, hh⟩⟩, Or.inl hh⟩, ?_⟩⟩
  let H := 2 * c * d + -(b * e)
  let J := 2 * c * f + -(b * g)
  let R := e * f + -(d * g)
  let D := (p + 1) * H ^ 2
  have hD : D ≠ 0 := mul_ne_zero hp (pow_ne_zero _ hh)
  have h2 := K.hasDerivAt_comp (f := fun v => d + e * v) hL'.self_of_nhds
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have h3 := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2)
    hQ'.self_of_nhds (Toolkit.hasDerivAt_quadratic_of a b c t)
  simp only [K.pow_neg_one]
  change HasDerivAt (fun v => -(2 * c * R * P.pow (d + e * v) (m + 1) *
    P.pow (a + b * v + c * v ^ 2) (p + 1) * D⁻¹) + J * H⁻¹ * Φ "I1" v) _ t
  convert ((((h2.const_mul (-(2 * c * R))).mul h3).mul_const D⁻¹).add
    (h1.const_mul (J * H⁻¹))) using 1
  · funext v
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  simp only [add_sub_cancel_right, mul_one, K.pow_add_one _ (K.ne_zero _ _ hL.self_of_nhds),
    K.pow_add_one _ (K.ne_zero _ _ hQ.self_of_nhds)]
  generalize P.pow (d + e * t) m = X, P.pow (a + b * t + c * t ^ 2) p = Y
  have hm' : m + 1 = -2 * (p + 1) := by linear_combination hm
  have hshift : 2 * c * ((b + 2 * c * t) * (d + e * t) - 2 * e * (a + b * t + c * t ^ 2)) =
      H * (b + 2 * c * t) := by
    dsimp [H]
    linear_combination e * hq
  rw [hm']
  have hInv : (p + 1) * D⁻¹ * H = H⁻¹ := by
    dsimp [D]
    field_simp [hp, hh]
  calc
    _ = X * Y * H⁻¹ * (J * (d + e * t) - R * (b + 2 * c * t)) := by
      have hi := mul_inv_cancel₀ (show H ≠ 0 from hh)
      apply (mul_left_cancel₀ (show H ≠ 0 from hh))
      have h₁ : J * (d + e * t) - R * (b + 2 * c * t) = H * (f + g * t) := by
        dsimp [J, R, H]
        ring
      rw [h₁]
      linear_combination -X * Y * (f + g * t) * H * hi
    _ = _ := by
      linear_combination X * Y * R * (p + 1) * D⁻¹ * hshift + X * Y * R * (b + 2 * c * t) * hInv

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi1213r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi1213r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
theorem r1213c8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ d e f g m z : 𝕜, I.lt 0 d → I.lt 0 f → e * f + d * g = 0 →
      (¬∃ j : ℤ, m = j) → P.powDefined (d + e * z) m → P.powDefined (f + g * z) m →
      P.powDefined ((d + e * z) * (f + g * z)) m ∧
      P.pow ((d + e * z) * (f + g * z)) m = P.pow (d + e * z) m * P.pow (f + g * z) m) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body
      rule8.result rule8.integrals := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, evalF, recEnv, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨rfl, hrel, hd, hf⟩ := hcs
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  have factor (z : 𝕜) : d * f + e * g * z ^ 2 = (d + e * z) * (f + g * z) := by
    linear_combination -z * hrel
  have step (z : 𝕜) (h₁ : P.powDefined (d + e * z) m) (h₂ : P.powDefined (f + g * z) m) :
      P.powDefined (d * f + e * g * z ^ 2) m ∧
      P.pow (d * f + e * g * z ^ 2) m = P.pow (d + e * z) m * P.pow (f + g * z) m := by
    rw [factor]
    by_cases hi : ∃ j : ℤ, m = j
    · obtain ⟨j, rfl⟩ := hi
      have h₁₀ := K.ne_zero _ _ h₁
      have h₂₀ := K.ne_zero _ _ h₂
      have h₀ := mul_ne_zero h₁₀ h₂₀
      exact ⟨K.int_defined _ j h₀, by rw [K.pow_int _ j, K.pow_int _ j, K.pow_int _ j, mul_zpow]⟩
    · have hi' : ¬∃ j, I.toInt? m = some j := fun ⟨j, hj⟩ => hi ⟨j, (I.toInt?_eq _ _).1 hj⟩
      exact combine d e f g m z (hd.resolve_left hi') (hf.resolve_left hi') hrel hi h₁ h₂
  refine ⟨⟨?_, hQ⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hM] with z h₁ h₂
    exact (step z h₁ h₂).1
  rwa [(step t hL.self_of_nhds hM.self_of_nhds).2] at h

theorem rule8_fractional_real : rule8.HoldsF .real :=
  r1213c8_holdsF Interp.real PowerExt.real PowerCalc.real S1_2.real_conjugate

theorem rule8_fractional_complex : rule8.HoldsF .complex :=
  r1213c8_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_2.complex_conjugate

theorem complex_add_powers (u m n : ℂ) (hm : PowerExt.complex.powDefined u m)
    (hn : PowerExt.complex.powDefined u n) : PowerExt.complex.powDefined u (m + n) ∧
    PowerExt.complex.pow u (m + n) = PowerExt.complex.pow u m * PowerExt.complex.pow u n := by
  refine ⟨?_, Complex.cpow_add _ _ (PowerCalc.complex.ne_zero _ _ hm)⟩
  by_cases hu : u ∈ Complex.slitPlane
  · exact Or.inl hu
  obtain ⟨h0, j, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, k, rfl⟩ := hn.resolve_left hu
  exact Or.inr ⟨h0, j + k, by push_cast; rfl⟩

omit [CharZero 𝕜] in
theorem r1213c2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (scale : ∀ r u m : 𝕜, I.lt 0 r → P.powDefined (r * u) m →
      r ≠ 0 ∧ P.powDefined r m ∧ P.powDefined u m ∧ P.pow (r * u) m = P.pow r m * P.pow u m)
    (combine : ∀ u m n : 𝕜, P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n) ∧ P.pow u (m + n) = P.pow u m * P.pow u n) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body
      rule2.result rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF, recEnv, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hrel, hg, hr⟩ := hcs
  have hg0 := K.ne_of_closed_neg_one hg
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  let r := e * g⁻¹
  have factor (z : 𝕜) : d + e * z = r * (f + g * z) := by
    dsimp [r]
    field_simp
    linear_combination -hrel
  have step (z : 𝕜) (h₁ : P.powDefined (d + e * z) m) (h₂ : P.powDefined (f + g * z) n) :
      P.powDefined r m ∧ P.powDefined (f + g * z) (m + n) ∧
      P.pow (d + e * z) m * P.pow (f + g * z) n = P.pow r m * P.pow (f + g * z) (m + n) := by
    rw [factor] at h₁ ⊢
    obtain ⟨-, hR, hM', hpow⟩ := scale r (f + g * z) m hr h₁
    obtain ⟨hh, hsum⟩ := combine (f + g * z) m n hM' h₂
    exact ⟨hR, hh, by rw [hpow, hsum, mul_assoc]⟩
  refine ⟨⟨?_, hQ⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hM] with z h₁ h₂
    exact (step z h₁ h₂).2.1
  obtain ⟨hR, -, heq⟩ := step t hL.self_of_nhds hM.self_of_nhds
  refine ⟨⟨hg, hR⟩, ?_⟩
  rw [heq, mul_assoc]
  exact h.const_mul (P.pow r m)

theorem rule2_fractional_real : rule2.HoldsF .real := by
  apply r1213c2_holdsF Interp.real PowerExt.real PowerCalc.real _ real_add_powers
  intro r u m hr hm
  change 0 < r at hr
  refine ⟨hr.ne', Or.inl hr, ?_⟩
  rcases hm with h | ⟨h, j, rfl⟩
  · have hu := pos_of_mul_pos_right h hr.le
    exact ⟨Or.inl hu, Real.mul_rpow hr.le hu.le⟩
  · exact ⟨Or.inr ⟨right_ne_zero_of_mul h, j, rfl⟩,
      by simp [PowerExt.real, Real.rpow_intCast, mul_zpow]⟩

theorem rule2_fractional_complex : rule2.HoldsF .complex := by
  apply r1213c2_holdsF Interp.complex PowerExt.complex PowerCalc.complex _ complex_add_powers
  intro r u m hr hm
  change (0 : ℂ).im = 0 ∧ r.im = 0 ∧ (0 : ℂ).re < r.re at hr
  obtain ⟨-, hi, hp⟩ := hr
  have hr' : r = (r.re : ℂ) := Complex.ext rfl (by simpa using hi)
  have hs : r ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hp)
  have h0 := PowerCalc.complex.ne_zero _ _ hm
  have hu := right_ne_zero_of_mul h0
  refine ⟨left_ne_zero_of_mul h0, Or.inl hs, ?_⟩
  rcases hm with h | ⟨h, j, rfl⟩
  · have harg : (r * u).arg = u.arg := by rw [hr', Complex.arg_real_mul _ hp]
    have hu' : u ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
      ⟨harg ▸ Complex.slitPlane_arg_ne_pi h, hu⟩
    refine ⟨Or.inl hu', Complex.mul_cpow ?_ _⟩
    rw [show r.arg = 0 from Complex.arg_eq_zero_iff.mpr ⟨hp.le, hi⟩, zero_add]
    exact u.arg_mem_Ioc
  · exact ⟨Or.inr ⟨hu, j, rfl⟩, by simp [PowerExt.complex, Complex.cpow_intCast, mul_zpow]⟩

omit [CharZero 𝕜] in
theorem rubi1213r91_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body
      rule15.result rule15.integrals := by
  intro env _ t hF
  simp [rule15, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rubi1213r91_holdsF Interp.real PowerExt.real

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rubi1213r91_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem rubi1213r96_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body
      rule20.result rule20.integrals := by
  intro env _ t hF
  simp [rule20, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rule20_fractional_real : rule20.HoldsF .real :=
  rubi1213r96_holdsF Interp.real PowerExt.real

theorem rule20_fractional_complex : rule20.HoldsF .complex :=
  rubi1213r96_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem rubi1213r101_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body
      rule25.result rule25.integrals := by
  intro env _ t hF
  simp [rule25, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rule25_fractional_real : rule25.HoldsF .real :=
  rubi1213r101_holdsF Interp.real PowerExt.real

theorem rule25_fractional_complex : rule25.HoldsF .complex :=
  rubi1213r101_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem rubi1213r91_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule15.conditions rule15.body
      rule15.result rule15.integrals := by
  intro env _ t hF
  simp [rule15, Defined, eval, recEnv] at hF ⊢
  exact hF

theorem rule15_real : rule15.Holds .real :=
  rubi1213r91_holds Interp.real

theorem rule15_complex : rule15.Holds .complex :=
  rubi1213r91_holds Interp.complex

omit [CharZero 𝕜] in
theorem rubi1213r96_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule20.conditions rule20.body
      rule20.result rule20.integrals := by
  intro env _ t hF
  simp [rule20, Defined, eval, recEnv] at hF ⊢
  exact hF

theorem rule20_real : rule20.Holds .real :=
  rubi1213r96_holds Interp.real

theorem rule20_complex : rule20.Holds .complex :=
  rubi1213r96_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR.Lp47AlgebraWeighted (WeightedStep weightedEnv single scaled)
open OSR.Lp49AlgebraKernels (split_quadratic sumlaw)
open OSR.Lp48AlgebraKernels (proportional)

theorem r1213c2_complex_step :
    WeightedStep Interp.complex rule2.conditions rule2.body rule2.integrals[0].2 _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio := by
  intro env gs z w source
  have im : intValue? (-1:ℂ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℂ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs rule2.conditions[0] (by exact List.getElem_mem ..)
  simp [rule2, Defined, eval, Interp.complex, Cond.Holds] at rel
  have ratioPos := gs rule2.conditions[1] (by exact List.getElem_mem ..)
  simp [rule2, Defined, eval, im, Interp.complex, Cond.Holds] at ratioPos
  rcases hm : intValue? (env "m") with _|jm
  · simp [rule2, weightedEnv, Defined, eval, i2, Interp.complex, hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · simp [rule2, weightedEnv, Defined, eval, i2, Interp.complex, hm, hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · simp [rule2, weightedEnv, Defined, eval, i2, Interp.complex, hm, hn, hp] at source
  have vm := (intValue?_eq _ _).1 hm
  have vj := (intValue?_eq _ _).1 hn
  have hsum : intValue? (env "m"+env "n")=some (jm+jn) := (intValue?_eq _ _).2 (by rw [vm,vj];push_cast;ring)
  simp [rule2,weightedEnv,Defined,eval,im,i2,Interp.complex,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio,hm,hn,hp,hsum] at source ⊢
  have hg := ratioPos.1
  have he : env "e"≠0 := by
    intro h
    simp [h] at ratioPos
  have fac := proportional (env "f") (env "g") (env "d") (env "e") z hg (by linear_combination -rel)
  have first (neg : jm<0) : env "f"+env "g"*z≠0 := by
    have h : env "d"+env "e"*z≠0 := by grind
    rw [fac] at h
    exact right_ne_zero_of_mul h
  obtain ⟨dom,val⟩ := sumlaw (env "f"+env "g"*z) jm jn first (by grind)
  rw [fac,mul_zpow,val]
  grind

theorem rule2_complex : rule2.Holds .complex :=
  scaled (C := _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio) (by decide) r1213c2_complex_step

end

end OSR.Rubi.S1_2_1_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_1_3.rule4_complex : OSR.Rubi.S1_2_1_3.rule4.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_3.rule4_nondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [OSR.Rubi.S1_2_1_3.rule4, OSR.Rubi.S1_2_1_3.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule4])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_1_3.rule4])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule4])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule4])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_3.rule4_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_3.rule4_real : OSR.Rubi.S1_2_1_3.rule4.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_3.rule4_nondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [OSR.Rubi.S1_2_1_3.rule4, OSR.Rubi.S1_2_1_3.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule4])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_1_3.rule4])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule4])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule4])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_3.rule4_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule21_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨-, -, Hg1, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + -1 * 2) (r := P.pow (f + g * x) n * ((f + g
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨hp1.1, hp2.1⟩, H7⟩, ⟨pow_ne_zero _ (H4), pow_ne_zero _ (H4)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : a + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule21_fractional_real : rule21.HoldsF .real := rule21_linear Laws.real

theorem rule21_fractional_complex : rule21.HoldsF .complex := rule21_linear Laws.complex

theorem rule22_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule22, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨-, -, Hg1, Hg2, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨hp1.1, hp2.1⟩, H7⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : a + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule22_fractional_real : rule22.HoldsF .real := rule22_linear Laws.real

theorem rule22_fractional_complex : rule22.HoldsF .complex := rule22_linear Laws.complex

theorem rule24_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule24, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H6, H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H6 (by ring)
  have hz1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := hz1
  have hp1 := L.half_pow (v := d + e * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (d + e * x) 2
      * ((d + e * x) ^ k1 * (d + e * x)⁻¹)) (k1 - 1) H6
      (by push_cast; ring) (by rw [hb1])
  have hp2 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (d + e
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H6))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  have hn1 : I.root (f + g * x) 2 ≠ 0 := fun h => H8 (by linear_combination (a + b * x + c
      * x ^ 2) * h)
  have hn2 : I.root (d + e * x) 2 * I.root (f + g * x) 2 ≠ 0 := by
    rw [show I.root (d + e * x) 2 * I.root (f + g * x) 2 = I.root (d + e * x) 2 * I.root (f + g
        * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H6))) (hn1)
  have hn3 : a + b * x + c * x ^ 2 ≠ 0 := fun h => H8 (by linear_combination I.root (f + g * x) 2
      * h)
  have hn4 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H7⟩, hn2⟩, hp2.1, hn4⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H6))
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  generalize I.root (d + e * x) 2 = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : (-(e * x) + X1 ^ 2) + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule24_fractional_real : rule24.HoldsF .real := rule24_linear Laws.real

theorem rule24_fractional_complex : rule24.HoldsF .complex := rule24_linear Laws.complex

theorem rule1_old_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1_old.conditions rule1_old.body rule1_old.result rule1_old.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1_old, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : f = d * g / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) H1 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.int_pow (v := d * g / e + g * x) (e := (k1 : 𝕜)) (r := g ^ k1 * (d + e * x) ^ k1
      * (e ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show d * g / e + g * x = g * (d + e * x) * e ^ (-1 : ℤ) by (field_simp), mul_zpow,
          mul_zpow, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hp2 := L.int_pow (v := g * e⁻¹) (e := (k1 : 𝕜)) (r := g ^ k1
      * (e ^ k1)⁻¹) k1 (mul_ne_zero (H3) (inv_ne_zero (H1)))
      (by ring) (by
      rw [show g * e⁻¹ = g * e ^ (-1 : ℤ) by (field_simp), mul_zpow, ← zpow_mul e,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hb1 : (d + e * x) ^ k1 = (d + e * x) ^ k1 := rfl
  have hp3 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜)) (r := P.pow (d + e * x) m * (d + e
      * x) ^ k1) 1 k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp3.1, H10⟩, ⟨H1, hp2.1⟩, ?_⟩
  ring

theorem rule1_old_fractional_real : rule1_old.HoldsF .real := rule1_old_linear Laws.real

theorem rule1_old_fractional_complex : rule1_old.HoldsF .complex := rule1_old_linear Laws.complex

theorem rule10_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule10, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : d = -(e * f) / g := (eq_div_iff (H4)).2 (by linear_combination hq1)
  have hF := hN.self_of_nhds
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hr1 : -(e * f) / g + e * x ≠ 0 := L.radicand_linear (a := -(e
      * f) / g) (b := e) (f := fun y => -(e * f) / g + e * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H2
  have hr2 : f + g * x ≠ 0 := L.radicand_linear (a := f) (b := g) (f := fun y => f + g * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H4
  have hn1 : I.root (-(e * f) / g + e * x) 2 * I.root (f + g * x) 2 ≠ 0 := by
    rw [show I.root (-(e * f) / g + e * x) 2 * I.root (f + g * x) 2 = I.root (-(e * f) / g + e
        * x) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H7 hr1)) ((L.root_ne H8 hr2))
  refine ⟨⟨⟨⟨H7, H8⟩, hn1⟩, ⟨H7, H8⟩, mul_ne_zero (hn1) (H9)⟩, ⟨H6, H6⟩, ?_⟩
  have hq_1 : g * I.root (-(e * f) / g + e * x) 2 ^ 2 = -(e * f) + e * g * x := by
    rw [L.root_sq _ H7]; field_simp
  have hx1 : I.root (-(e * f) / g + e * x) 2 ≠ 0 := (L.root_ne H7 hr1)
  have hx2 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H8 hr2)
  have hw0 := L.root_sq _ H8
  generalize I.root (-(e * f) / g + e * x) 2 = Y1 at *
  generalize I.root (f + g * x) 2 = Y2 at *
  linear_combination (norm := (field_simp; ring))
      (-Y1 / (Y2 * (a + b * x + c * x ^ 2))) * hw0 + ((-f - g * x) / (g * Y1 * Y2 * (a + b
          * x + c * x ^ 2))) * hq_1

theorem rule10_fractional_real : rule10.HoldsF .real := rule10_linear NearLaws.real

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_linear NearLaws.complex

/-- RUBI 1.2.1.3 #99, with c f^2 - b f g + a g^2 ≠ 0. -/
def rule23_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_3_r99_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:99"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.var "x"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "b", "c"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.var "m") (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2)))) (.int 0)]
  priority := 201803
  description := "RUBI 1.2.1.3 #99"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:99" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#99"

theorem rule23_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions rule23_nondegenerate.body rule23_nondegenerate.result rule23_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule23_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨-, -, Hg1, -, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, H7⟩, ⟨hp1.1, hp2.1⟩, H8⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : c * f ^ 2 + -1 * b * f * g + a * g ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : a + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real := rule23_nondegenerate_linear Laws.real

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex := rule23_nondegenerate_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.reduction (derivative% rule14) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, Ho2, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b * x + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by ring) (rfl)
  have hz1 : (d + e * x) ^ (2 * k1) = ((d + e
      * x) ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 2 0 (by ring)
          (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (d + e * x) ^ (2 * k1) = ((d + e * x) ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜)) (r := P.pow (d + e * x) m
      * ((d + e * x) ^ k1) ^ 2) 1 (2 * k1) H6 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_shift (n := k1) H2 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹ := hz3
  have hp6 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜) + -1) (r := P.pow (d + e * x) m
      * (((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹)) 1 (2 * k1 - 1) H6 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.int_pow (v := d + e * x) (e := 2 * (k1 : 𝕜)) (r := ((d + e * x) ^ k1) ^ 2) (2
      * k1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp9 := L.int_pow (v := d + e * x) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := ((d + e
      * x) ^ k1) ^ 2 * (d + e * x)⁻¹) (2 * k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H6, H7⟩, ⟨⟨hp5.1, hp1.1⟩, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩,
      hp5.1, mul_ne_zero (mul_ne_zero (H3) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H3) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize (a + b * x + c * x ^ 2) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + n + 2 * (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule14_fractional_real : rule14.HoldsF .real := rule14_reduction Laws.real

theorem rule14_fractional_complex : rule14.HoldsF .complex := rule14_reduction Laws.complex

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.reduction (derivative% rule16) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨-, Ho1, Hg1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp2.1, H6⟩, ⟨⟨H5, mul_ne_zero (H4) ((L.root_of_pos _ Hg1).2)⟩, H4⟩, ?_⟩
  have hx1 : m ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : a + b * x + c * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule16_fractional_real : rule16.HoldsF .real := rule16_reduction Laws.real

theorem rule16_fractional_complex : rule16.HoldsF .complex := rule16_reduction Laws.complex

/-- `rule18` where the denominators of the result are not zero. -/
def rule18_nondegenerate : CRule := {rule18 with
  id := rule18.id ++ "_nondegenerate"
  conditions := rule18.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "e")
      (.int 2)) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))
      (.var "e"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

theorem rule18_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule18_nondegenerate.conditions rule18_nondegenerate.body
        rule18_nondegenerate.result rule18_nondegenerate.integrals := by
  refine L.reduction (derivative% rule18_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18_nondegenerate, rule18, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨-, Ho1, Ho2, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H5 (by linear_combination h)
  have hn3 : (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (m + 1) * (a * e ^ 2 - b * d
        * e + c * d ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨hp1.1, H7⟩, ⟨⟨hp1.1, hn3⟩, hn4⟩, ?_⟩
  have hn5 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  generalize eD3 : a + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule18_nondegenerate_fractional_real : rule18_nondegenerate.HoldsF .real :=
    rule18_nondegenerate_reduction Laws.real .real

theorem rule18_nondegenerate_fractional_complex : rule18_nondegenerate.HoldsF .complex :=
    rule18_nondegenerate_reduction Laws.complex .complex

end

end OSR.Rubi.S1_2_1_3
