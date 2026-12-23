module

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
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_3.Lemmas
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OppositeArguments
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_3

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rule60_real : rule60.Holds .real := by
  intro env guards t source
  have H := source.self_of_nhds
  simplifyExpr [rule60,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at H
  have pos : 0 < t := by tauto
  have sq : (Real.sqrt (t))^2 = t := Real.sq_sqrt pos.le
  have fourth : (Real.sqrt (t))^4 = (t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
  have r0 := (Real.sqrt_pos.mpr pos).ne'
  have nz : (1:ℝ)≠0 := by norm_num
  have residue : 0<((env "a")+((env "b")*((Real.sqrt (t))^2))+((env "c")*((Real.sqrt (t))^4))) := by
    simplifyExpr [sq,fourth]
    tauto
  have cv : ContinuousAt (fun u:ℝ=>((env "a")+((env "b")*(u^2))+((env "c")*(u^4)))) (Real.sqrt (t)) := by fun_prop
  have nearH := cv.tendsto.eventually (eventually_gt_nhds residue)
  constructor
  · intro i mem
    simp only [rule60,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simplifyExpr [rule60] at eq
      subst g
      simplifyExpr [rule60,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env rule60.substs "x" "I1" t), _
      have eq : substAt Interp.real env rule60.substs "x" "I1" t=(Real.sqrt (t)) := by simplifyExpr [rule60,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      rw [eq]
      filter_upwards [nearH] with u hu
      simplifyExpr [rule60,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero']
      exact ⟨le_of_lt hu,hu⟩
  · intro Φ deriv
    have slope := deriv (rule60.integrals[0]) (by exact List.getElem_mem ..)
    simplifyExpr [rule60,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero'] at slope
    have dl : HasDerivAt (fun z:ℝ=>z) (1:ℝ) t := by exact hasDerivAt_id t
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t dl
    have hh := (slope.comp t rt).const_mul (2:ℝ)
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule60,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',substEnv,nz]
    · convert hh using 1
      · funext z
        simplifyExpr [rule60,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',substEnv,Function.comp_def]
      · simplifyExpr [rule60,substAt,Defined,eval,Interp.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Real.sqrt_eq_zero',sq,fourth]
        field_simp [*]

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1213c66_weighted  :
    WeightedStep Interp.real rule66.conditions rule66.body rule66.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs rule66.conditions[0] (by exact List.getElem_mem ..)
  project [rule66,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at rel
  have ha := gs rule66.conditions[1] (by exact List.getElem_mem ..)
  project [rule66,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ha
  have hd := gs rule66.conditions[2] (by exact List.getElem_mem ..)
  project [rule66,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at hd
  have hc := gs rule66.conditions[3] (by exact List.getElem_mem ..)
  project [rule66,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at hc
  rcases hm : intValue? (env "m") with _|jm
  · project [rule66,weightedEnv,Defined,eval,im,i2,Interp.real,hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [rule66,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rule66,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hn,hp] at source
  have vm := (intValue?_eq _ _).1 hm
  have vj := (intValue?_eq _ _).1 hp
  have hsum : intValue? (env "m"+env "p")=some (jm+jp) := (intValue?_eq _ _).2 (by rw [vm,vj];push_cast;ring)
  project [rule66,weightedEnv,Defined,eval,im,i2,Interp.real,hm,hn,hp,hsum] at source ⊢
  have d0 := ne_of_gt hd
  have e0 : env "e"≠0 := by
    intro h
    rw [h] at rel
    simp [hc.ne,d0] at rel
  have fac := split_quadratic (env "a") (env "b") (env "c") (env "d") (env "e") z d0 e0 rel
  have parts (h : jp<0) : env "d"+env "e"*z≠0 ∧ env "a"*(env "d")⁻¹+env "c"*(env "e")⁻¹*z≠0 := by
    have hh : env "a"+env "b"*z+env "c"*z^2≠0 := by grind
    rw [fac] at hh
    exact ⟨left_ne_zero_of_mul hh,right_ne_zero_of_mul hh⟩
  obtain ⟨dom,val⟩ := sumlaw (env "d"+env "e"*z) jm jp (by grind) (fun h => (parts h).1)
  rw [fac,mul_zpow,val]
  grind

theorem rule66_real : rule66.Holds .real := single (r1213c66_weighted)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.lp53RefR3_repo, locator := legacy, revision := some Toolkit.lp53RefR3_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def r47 : CRule where
  id := "integration.release4173_1_2_1_3_r94"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:94"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "e")) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.var "a") (.var "g"))) (.app2 .mul (.app2 .mul (.int (2)) (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.var "b") (.var "g")))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (3)) (.var "c")) (.var "g")) (.pow (.var "x") (.int (2)))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.var "m")), .gt (.int (-1)) (.var "m")]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  priority := 1308
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#94", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r51 : CRule where
  id := "integration.release4173_1_2_1_3_r98"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:98"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3))))) (.app2 .mul (.app2 .mul (.int (2)) (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.app2 .add (.var "m") (.int (2)))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "g")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (5)))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.var "m")), .gt (.int (-1)) (.var "m")]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  priority := 1312
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#98", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r52 : CRule where
  id := "integration.release4173_1_2_1_3_r101"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:101"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.pow (.var "e") (.int (2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2)))))) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "g")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "g")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (3))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "e") (.int (2)))) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int (2)))) (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "e")) (.var "f")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2)))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "d") (.int (3)))) (.var "g")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.var "a") (.var "g")))) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (3))))))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "e")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (3))) (.var "d")) (.var "g")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1))))))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.pow (.var "e") (.int (2)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (3))) (.var "c")) (.var "d")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.var "m")), .ge (.var "m") (.int (2))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  priority := 1315
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#101", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r53 : CRule where
  id := "integration.release4173_1_2_1_3_r105"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:105"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.int (2))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1))))) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2)))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int (2)))) (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.var "a") (.var "g")))) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "g")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.var "b") (.var "g")))) (.app2 .add (.var "m") (.int (2)))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "e") (.int (2)))) (.var "g")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (5)))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.var "m")), .ge (.int (-2)) (.var "m")]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  priority := 1319
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#105", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r54 : CRule where
  id := "integration.release4173_1_2_1_3_r107"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:107"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "e")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "e")) (.var "f")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "d") (.int (2)))) (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int (2)))) (.var "g")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "e")) (.var "f")) (.var "m")) (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1))))))) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.var "e") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1)))))))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "e")) (.var "g")) (.var "m")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.app2 .mul (.int (4)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1))))))))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.var "m")), .gt (.var "m") (.int (1))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  priority := 1320
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#107", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r56 : CRule where
  id := "integration.release4173_1_2_1_3_r109"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:109"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1))))) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2)))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.var "f")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "a") (.var "g")) (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.int (2)) (.var "m"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.var "m") (.int (2)))))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (5)))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.var "m")), .ge (.int (-2)) (.var "m")]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  priority := 1322
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#109", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r57 : CRule where
  id := "integration.release4173_1_2_1_4_r33"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q.m:33"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "f") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int (1)) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))) (.var "x"))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2))) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int (2)))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .ne (.app2 .add (.pow (.var "e") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "d")) (.var "f"))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 1357
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q.m#33", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r60 : CRule where
  id := "integration.release4173_1_2_1_5_r26"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m:26"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "h"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "g")) (.var "c")))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .mul (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1)))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.var "q")) (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "g")) (.var "c")))) (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "f")) (.var "q")) (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "g")) (.var "c")))) (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.var "q")) (.int (3))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "g")) (.var "c")))) (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.app2 .mul (.int (2)) (.var "q"))) (.int (3)))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .ne (.app2 .add (.pow (.var "e") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "d")) (.var "f"))) (.int (0)), .gt (.int (-1)) (.var "p"), .gt (.var "q") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p", "q"]
  priority := 1383
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#26", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r61 : CRule where
  id := "integration.release4173_1_2_1_5_r28"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m:28"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "h"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "g")) (.var "c")))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .mul (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "g")) (.var "c")))) (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "f")) (.var "q")) (.app2 .add (.app2 .mul (.var "g") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "h")))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "g")) (.var "c")))) (.app2 .add (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.app2 .mul (.int (2)) (.var "q"))) (.int (3)))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .gt (.int (-1)) (.var "p"), .gt (.var "q") (.int (0))]
  independent := ["a", "b", "c", "d", "f", "g", "h", "p", "q"]
  priority := 1385
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#28", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r70 : CRule where
  id := "integration.release4173_1_2_2_3_r30"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:30"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "c"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "e")))) (.pow (.var "x") (.int (2)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3))) (.var "d")) (.pow (.var "b") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.int (5))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.int (7))) (.app2 .add (.app2 .mul (.var "d") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "e")))) (.var "c")) (.pow (.var "x") (.int (2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "p"), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "c", "d", "e", "p"]
  priority := 1529
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#30", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r71 : CRule where
  id := "integration.release4173_1_2_2_3_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:31"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.int (5)))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.int (7)))) (.pow (.var "x") (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "p"), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "c", "d", "e", "p"]
  priority := 1530
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r77 : CRule where
  id := "integration.release4173_1_2_2_4_r28"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:28"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.var "m")) (.int (1)))) (.pow (.var "x") (.int (2)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.var "m")) (.int (1)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.var "p")) (.pow (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.var "m")) (.int (1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3)))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.var "m")) (.int (1)))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.gt (.var "p") (.int (0)), .ne (.app2 .add (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.var "m")) (.int (1))) (.int (0)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "p")), .or (.int (.var "p")) (.int (.var "m"))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  priority := 1634
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#28", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r78 : CRule where
  id := "integration.release4173_1_2_2_4_r29"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:29"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "e"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "c")) (.var "d")))) (.pow (.var "x") (.int (2)))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (2))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "e")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.int (4))) (.var "m")) (.int (1)))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "c")) (.var "d")))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .gt (.int (-1)) (.var "p"), .gt (.var "m") (.int (1)), .int (.app2 .mul (.int (2)) (.var "p")), .or (.int (.var "p")) (.int (.var "m"))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  priority := 1635
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#29", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r79 : CRule where
  id := "integration.release4173_1_2_2_4_r30"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:30"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.var "x") (.int (2)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.int (4))) (.var "m")) (.int (1)))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.gt (.int (-1)) (.var "p"), .gt (.var "m") (.int (1)), .int (.app2 .mul (.int (2)) (.var "p")), .or (.int (.var "p")) (.int (.var "m"))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  priority := 1636
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#30", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r80 : CRule where
  id := "integration.release4173_1_2_2_4_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:31"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "c")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "e"))) (.var "c")) (.pow (.var "x") (.int (2)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "f")) (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.app2 .add (.var "p") (.int (1))))) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.app2 .add (.var "p") (.int (1))))) (.int (1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3))))) (.int (1)))) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "e")))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .gt (.int (-1)) (.var "p"), .int (.app2 .mul (.int (2)) (.var "p")), .or (.int (.var "p")) (.int (.var "m"))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  priority := 1637
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r81 : CRule where
  id := "integration.release4173_1_2_2_4_r32"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:32"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.var "f")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.app2 .add (.var "p") (.int (1))))) (.int (1)))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3))))) (.int (1)))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.gt (.int (-1)) (.var "p"), .int (.app2 .mul (.int (2)) (.var "p")), .or (.int (.var "p")) (.int (.var "m"))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  priority := 1638
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#32", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r87 : CRule where
  id := "integration.release4173_1_2_3_2_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m:16"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n"))) (.int (1))))) (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.app2 .mul (.int (2)) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n")))) (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n"))) (.int (1)))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1))))) (.int (1)))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .int (.var "p"), .gt (.int (-1)) (.var "p"), .gt (.var "m") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.app2 .mul (.int (-1)) (.int (1))))]
  independent := ["a", "b", "c", "d", "m", "n", "n2", "p"]
  priority := 1738
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r89 : CRule where
  id := "integration.release4173_1_2_3_2_r22"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m:22"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "d") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n"))) (.int (1))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n"))) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.var "d") (.app2 .mul (.int (2)) (.var "n"))) (.pow (.var "c") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .gt (.var "m") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.app2 .mul (.int (-1)) (.int (1))))]
  independent := ["a", "b", "c", "d", "m", "n", "n2"]
  priority := 1744
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#22", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r90 : CRule where
  id := "integration.release4173_1_2_3_2_r35"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m:35"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.app2 .add (.var "p") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (1)))) (.var "m")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (2)) (.var "n")) (.app2 .add (.var "p") (.int (1))))) (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "n")) (.var "p")) (.app2 .mul (.int (3)) (.var "n"))) (.var "m")) (.int (1)))) (.pow (.var "x") (.var "n"))))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.app2 .add (.var "p") (.int (1))), .gt (.int (0)) (.app2 .add (.var "p") (.int (1)))]
  independent := ["a", "b", "c", "d", "m", "n", "n2", "p"]
  priority := 1757
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#35", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r91 : CRule where
  id := "integration.release4173_1_2_3_4_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:31"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.app2 .add (.var "p") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "e"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "c")) (.var "d")))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "n")) (.pow (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.app2 .add (.var "p") (.int (1))))) (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))) (.app2 .mul (.int (-1)) (.int (1)))) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "e")))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "n")) (.var "p")) (.app2 .mul (.int (2)) (.var "n"))) (.var "m")) (.int (1))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "c")) (.var "d")))) (.pow (.var "x") (.var "n"))))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "p"), .gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))), .int (.var "p")]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "n2", "p"]
  priority := 1859
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r94 : CRule where
  id := "integration.release4173_1_2_3_4_r71"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:71"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "n")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.var "n"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "p"), .gt (.var "m") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "n2", "p"]
  priority := 1899
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#71", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r100 : CRule where
  id := "integration.release4173_1_2_2_8_r1"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p.m:1"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "e") (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.pow (.var "d") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int (2)))) (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int (2)))) (.int (-1))))), ("I2", (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.pow (.var "d") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int (2)))) (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int (2)))) (.int (-1)))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e"]
  priority := 2303
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p.m#1", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r101 : CRule where
  id := "integration.release4173_1_2_2_8_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p.m:2"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "e") (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.pow (.var "d") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int (2)))) (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int (2)))) (.int (-1))))), ("I2", (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.pow (.var "d") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int (2)))) (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int (2)))) (.int (-1)))))]
  conditions := []
  independent := ["a", "c", "d", "e"]
  priority := 2304
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem quadraticTransfer_holds (C : Calc I) (cs : List Cond) (hs : Cond.ne (.var "e") (.int 0) ∈ cs) :
    AntiderivRecHolds I "x" cs rule57_transfer.body rule57_transfer.result rule57_transfer.integrals := by
  refine antiderivRec_lin2 C _ (Toolkit.Statements.mixedTransfer_weighted (.var "m")) (Toolkit.Statements.mixedTransfer_weighted (Toolkit.Statements.increment "m"))
    (Toolkit.Statements.offset "d" "e" "f" "g") (Toolkit.Statements.ratio "e" "g") (by decide) (by decide) ?_
  intro env hcs t hF
  have he := hcs _ hs
  norm_num [Cond.Holds, Defined, eval] at he
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rule57_transfer, Toolkit.Statements.linearParts_affine, Toolkit.Statements.quadratic, Defined, eval, hm] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rule57_transfer, Toolkit.Statements.linearParts_affine, Toolkit.Statements.quadratic, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [rule57_transfer, Toolkit.Statements.quadratic, Toolkit.Statements.linearParts_affine, Defined, eval, hm, hp, two] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule57_transfer, Toolkit.Statements.mixedTransfer_weighted, Toolkit.Statements.quadratic, Toolkit.Statements.linearParts_affine, Toolkit.Statements.offset, Toolkit.Statements.ratio, Toolkit.Statements.increment,
    Defined, Ok, eval, Expr.varList, hm, hp, Toolkit.affineTransfer_readNext hm, Toolkit.toInt_neg_one, two, he]
  all_goals try solve | grind -ring
  rw [Toolkit.raisePower _ m h0.1, Toolkit.exchange (env "d") _ (env "f") (env "g") t he]
  ring

theorem rule57_transfer_real : rule57_transfer.Holds .real :=
  quadraticTransfer_holds Calc.real rule57_transfer.conditions (by simp [rule57_transfer])

theorem rule57_transfer_complex : rule57_transfer.Holds .complex :=
  quadraticTransfer_holds Calc.complex rule57_transfer.conditions (by simp [rule57_transfer])

theorem rule55_transfer_real : rule55_transfer.Holds .real :=
  quadraticTransfer_holds Calc.real rule55_transfer.conditions (by simp [rule55_transfer])

theorem rule55_transfer_complex : rule55_transfer.Holds .complex :=
  quadraticTransfer_holds Calc.complex rule55_transfer.conditions (by simp [rule55_transfer])

theorem rule54_transfer_real : rule54_transfer.Holds .real :=
  quadraticTransfer_holds Calc.real rule54_transfer.conditions (by simp [rule54_transfer])

theorem rule54_transfer_complex : rule54_transfer.Holds .complex :=
  quadraticTransfer_holds Calc.complex rule54_transfer.conditions (by simp [rule54_transfer])

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Transfer a linear factor by increasing the exponent of the first Toolkit.Statements.linearParts_affine base by one. -/
theorem quadraticTransfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cs : List Cond) (he_mem : Cond.ne (.var "e") (.int 0) ∈ cs) :
    AntiderivRecHoldsF I P "x" cs rule57_transfer.body rule57_transfer.result
      rule57_transfer.integrals := by
  intro env hcs t hF
  have he := hcs _ he_mem
  norm_num [CondF, DefinedF, evalF] at he
  simp [rule57_transfer, Toolkit.Statements.mixedTransfer_weighted, Toolkit.Statements.quadratic, Toolkit.Statements.linearParts_affine, Toolkit.Statements.combine, Toolkit.Statements.offset, Toolkit.Statements.ratio, Toolkit.Statements.increment,
    DefinedF, evalF, recEnv] at hF ⊢
  obtain ⟨hL, hQ⟩ := hF
  refine ⟨⟨⟨hL, hQ⟩, ⟨hL.mono fun _ h => K.defined_add_one h, hQ⟩⟩,
    fun Φ h1 h2 => ⟨Or.inl he, ?_⟩⟩
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
  rw [K.pow_add_one m (K.ne_zero _ _ hL.self_of_nhds)] at h2
  simp only [K.pow_neg_one]
  convert (h1.const_mul (f - d * (g * e⁻¹))).add (h2.const_mul (g * e⁻¹)) using 1
  rw [Toolkit.exchange d e f g t he]
  ring

theorem rule54_transfer_fractional_real : rule54_transfer.HoldsF .real :=
  quadraticTransfer_holdsF Interp.real PowerExt.real PowerCalc.real _ (by simp [rule54_transfer])

theorem rule54_transfer_fractional_complex : rule54_transfer.HoldsF .complex :=
  quadraticTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex _ (by simp [rule54_transfer])

theorem rule55_transfer_fractional_real : rule55_transfer.HoldsF .real :=
  quadraticTransfer_holdsF Interp.real PowerExt.real PowerCalc.real _ (by simp [rule55_transfer])

theorem rule55_transfer_fractional_complex : rule55_transfer.HoldsF .complex :=
  quadraticTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex _ (by simp [rule55_transfer])

theorem rule57_transfer_fractional_real : rule57_transfer.HoldsF .real :=
  quadraticTransfer_holdsF Interp.real PowerExt.real PowerCalc.real _ (by simp [rule57_transfer])

theorem rule57_transfer_fractional_complex : rule57_transfer.HoldsF .complex :=
  quadraticTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex _ (by simp [rule57_transfer])

/-- For a noninteger exponent, a positive quadratic forces both linear factors
to be positive: their positive intercepts and opposite slopes exclude two negative factors. -/
theorem rule66_fractional_real : rule66.HoldsF .real := by
  let K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule66.conditions rule66.body
    rule66.result rule66.integrals
  intro env hcs t hF
  simp [rule66, CondF, DefinedF, evalF, recEnv, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hrel, ha, hd, hc⟩ := hcs
  change 0 < a at ha
  change 0 < d at hd
  change c < 0 at hc
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  have hd0 : d ≠ 0 := ne_of_gt hd
  have he0 : e ≠ 0 := by
    intro hz
    have h : c * d ^ 2 = 0 := by simpa [hz] using hrel
    exact (mul_ne_zero (ne_of_lt hc) (pow_ne_zero _ hd0)) h
  have factor (z : ℝ) : (d + e * z) * (a * d⁻¹ + c * e⁻¹ * z) = a + b * z + c * z ^ 2 := by
    field_simp
    linear_combination z * hrel
  have step (z : ℝ) (h₁ : PowerExt.real.powDefined (d + e * z) m)
      (h₂ : PowerExt.real.powDefined (a + b * z + c * z ^ 2) p) :
      PowerExt.real.powDefined (d + e * z) (m + p) ∧
      PowerExt.real.powDefined (a * d⁻¹ + c * e⁻¹ * z) p ∧
      PowerExt.real.pow (d + e * z) (m + p) * PowerExt.real.pow (a * d⁻¹ + c * e⁻¹ * z) p =
        PowerExt.real.pow (d + e * z) m * PowerExt.real.pow (a + b * z + c * z ^ 2) p := by
    rw [← factor] at h₂ ⊢
    generalize hU : d + e * z = U, hV : a * d⁻¹ + c * e⁻¹ * z = V at h₁ h₂ ⊢
    have hUV : U * V ≠ 0 := K.ne_zero _ _ h₂
    have hpow : PowerExt.real.powDefined U p ∧ PowerExt.real.powDefined V p ∧
        PowerExt.real.pow (U * V) p = PowerExt.real.pow U p * PowerExt.real.pow V p := by
      rcases h₂ with hpos | ⟨-, j, rfl⟩
      · have hUpos : 0 < U := by
          by_contra! hUneg
          have hex : e * z ≤ -d := by linarith
          have hratio : c / e ^ 2 < 0 := div_neg_of_neg_of_pos hc (sq_pos_of_ne_zero he0)
          have hR : c * e⁻¹ * z = (c / e ^ 2) * (e * z) := by field_simp
          have hapos : 0 < a * d⁻¹ := mul_pos ha (inv_pos.mpr hd)
          have hVpos : 0 < V := by
            rw [← hV, hR]
            exact add_pos hapos (mul_pos_of_neg_of_neg hratio (lt_of_le_of_lt hex (by linarith)))
          exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hUneg hVpos.le)) hpos
        have hVpos := pos_of_mul_pos_right hpos hUpos.le
        exact ⟨Or.inl hUpos, Or.inl hVpos, Real.mul_rpow hUpos.le hVpos.le⟩
      · exact ⟨K.int_defined _ j (left_ne_zero_of_mul hUV), K.int_defined _ j (right_ne_zero_of_mul hUV),
          by simp [PowerExt.real, Real.rpow_intCast, mul_zpow]⟩
    obtain ⟨hUp, hVp, hprod⟩ := hpow
    obtain ⟨hs, hsum⟩ := real_add_powers U m p h₁ hUp
    exact ⟨hs, hVp, by rw [hprod, hsum, mul_assoc]⟩
  refine ⟨⟨⟨?_, hM⟩, ⟨⟨Or.inl hd0, Or.inl he0⟩, ?_⟩⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hQ] with z h₁ h₂
    exact (step z h₁ h₂).1
  · filter_upwards [hL, hQ] with z h₁ h₂
    exact (step z h₁ h₂).2.1
  have heq := (step t hL.self_of_nhds hQ.self_of_nhds).2.2
  convert h using 1
  linear_combination -PowerExt.real.pow (f + g * t) n * heq

omit [CharZero 𝕜] in
theorem rubi1213r121_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule52.conditions rule52.body
      rule52.result rule52.integrals := by
  intro env _ t hF
  simp [rule52, DefinedF, evalF, recEnv, mul_comm, and_comm] at hF ⊢
  exact hF

theorem rule52_fractional_real : rule52.HoldsF .real :=
  rubi1213r121_holdsF Interp.real PowerExt.real

theorem rule52_fractional_complex : rule52.HoldsF .complex :=
  rubi1213r121_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem rubi1213r121_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule52.conditions rule52.body
      rule52.result rule52.integrals := by
  intro env _ t hF
  simp [rule52, Defined, eval, recEnv, mul_comm, and_comm] at hF ⊢
  exact hF

theorem rule52_real : rule52.Holds .real :=
  rubi1213r121_holds Interp.real

theorem rule52_complex : rule52.Holds .complex :=
  rubi1213r121_holds Interp.complex

/-- The square-root substitution is valid on the complex slit plane. -/
theorem rule60_complex : rule60.Holds .complex := by
  intro env _ t source
  have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℂ) = some 4 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have root_slit {u : ℂ} (hn : FnC.sqrt u ≠ 0)
      (hu : u ∈ Complex.slitPlane ∨ u = 0) : u ∈ Complex.slitPlane := by
    apply hu.resolve_right
    intro h
    exact hn (by simp [h, FnC.sqrt])
  have H := source.self_of_nhds
  simp [rule60, Defined, eval, Interp.complex, i2, im] at H
  obtain ⟨⟨ht, hq⟩, hn, hqn⟩ := H
  have ht' := root_slit hn ht
  have hq' := root_slit hqn hq
  have sq : FnC.sqrt t ^ 2 = t := Complex.cpow_ofNat_inv_pow _ 2
  have fourth : FnC.sqrt t ^ 4 = t ^ 2 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq]
  have cv : ContinuousAt (fun u : ℂ => env "a" + env "b" * u ^ 2 + env "c" * u ^ 4) (FnC.sqrt t) := by
    fun_prop
  have nearH := cv.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds
    (show env "a" + env "b" * FnC.sqrt t ^ 2 + env "c" * FnC.sqrt t ^ 4 ∈ Complex.slitPlane by
      rwa [sq, fourth]))
  constructor
  · intro i mem
    simp only [rule60, List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simp [rule60] at eq
      subst g
      simp [rule60, Defined, eval, Interp.complex, i2, im] at hz ⊢
      exact hz.1.1
    · change ∀ᶠ u in 𝓝 (FnC.sqrt t), _
      filter_upwards [nearH] with u hu
      simp [rule60, Defined, eval, Interp.complex, i2]
      exact ⟨Or.inl hu, OSR.SymDeriv.FnC.sqrt_ne_zero hu⟩
  · intro Φ deriv
    have slope := deriv (rule60.integrals[0]) (by exact List.getElem_mem ..)
    simp [rule60, substAt, eval, Interp.complex, i2, i4, im, sq, fourth] at slope
    have rt := (OSR.SymDeriv.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id t) ht').hasDerivAt
    have hh := (slope.comp t rt).const_mul (2:ℂ)
    refine ⟨?_, ?_⟩
    · simp [rule60, Defined]
    · convert hh using 1
      · funext z
        simp [rule60, substEnv, substAt, eval, Interp.complex]
      · simp [rule60, eval, Interp.complex, i2, im]
        field_simp [hn, hqn]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR.Lp47AlgebraWeighted (WeightedStep weightedEnv single scaled)
open OSR.Lp49AlgebraKernels (split_quadratic sumlaw)
open OSR.Lp48AlgebraKernels (proportional)

theorem r1213c66_complex_step :
    WeightedStep Interp.complex rule66.conditions rule66.body rule66.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℂ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℂ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs rule66.conditions[0] (by exact List.getElem_mem ..)
  simp [rule66, Defined, eval, i2, Interp.complex, Cond.Holds] at rel
  have hd := gs rule66.conditions[2] (by exact List.getElem_mem ..)
  simp [rule66, Defined, eval, Interp.complex, Cond.Holds] at hd
  have hc := gs rule66.conditions[3] (by exact List.getElem_mem ..)
  simp [rule66, Defined, eval, Interp.complex, Cond.Holds] at hc
  rcases hm : intValue? (env "m") with _|jm
  · simp [rule66, weightedEnv, Defined, eval, i2, Interp.complex, hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · simp [rule66, weightedEnv, Defined, eval, i2, Interp.complex, hm,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · simp [rule66, weightedEnv, Defined, eval, i2, Interp.complex, hm,hn,hp] at source
  have vm := (intValue?_eq _ _).1 hm
  have vj := (intValue?_eq _ _).1 hp
  have hsum : intValue? (env "m"+env "p")=some (jm+jp) := (intValue?_eq _ _).2 (by rw [vm,vj];push_cast;ring)
  simp [rule66,weightedEnv,Defined,eval,im,i2,Interp.complex,hm,hn,hp,hsum] at source ⊢
  have d0 : env "d" ≠ 0 := by
    intro h
    simp [h] at hd
  have c0 : env "c" ≠ 0 := by
    intro h
    simp [h] at hc
  have e0 : env "e"≠0 := by
    intro h
    rw [h] at rel
    simp [c0,d0] at rel
  have fac := split_quadratic (env "a") (env "b") (env "c") (env "d") (env "e") z d0 e0 rel
  have parts (h : jp<0) : env "d"+env "e"*z≠0 ∧ env "a"*(env "d")⁻¹+env "c"*(env "e")⁻¹*z≠0 := by
    have hh : env "a"+env "b"*z+env "c"*z^2≠0 := by grind
    rw [fac] at hh
    exact ⟨left_ne_zero_of_mul hh,right_ne_zero_of_mul hh⟩
  obtain ⟨dom,val⟩ := sumlaw (env "d"+env "e"*z) jm jp (by grind) (fun h => (parts h).1)
  rw [fac,mul_zpow,val]
  grind

theorem rule66_complex : rule66.Holds .complex := single r1213c66_complex_step

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule76` where the denominators of the result are not zero. -/
def rule76_nondegenerate : CRule := {rule76 with
  id := rule76.id ++ "_nondegenerate"
  conditions := rule76.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul
      (.var "b") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1))
      (.var "c")) (.var "d")) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1))
      (.var "c")) (.var "e")) (.var "f"))) (.int 0)]}

theorem rule76_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule76_nondegenerate.conditions rule76_nondegenerate.body
        rule76_nondegenerate.result rule76_nondegenerate.integrals := by
  refine L.reduction (derivative% rule76_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule76_nondegenerate, rule76, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -(k1 : 𝕜) / 2 := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-(k1 : 𝕜) / 2) + -1 * 1) (r := P.pow (d + e
      * x) (-(k1 : 𝕜) / 2) * (d + e * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2) * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := (-(k1 : 𝕜) / 2) + -1 * 1 + -1) (r := P.pow (d + e
      * x) (-(k1 : 𝕜) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * e * g - c * d * g - c * e * f ≠ 0 := fun h => H8 (by linear_combination h)
  have hn4 : (n + 1) * (c * e * f + c * d * g + -1 * b * e * g) ≠ 0 := by
    rw [show (n + 1) * (c * e * f + c * d * g + -1 * b * e * g) = (-1) * (n + 1) * (b * e * g - c
        * d * g - c * e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  refine ⟨⟨⟨H9, hp2.1⟩, H11⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn6 : c * e * f + c * d * g + -1 * b * e * g ≠ 0 := fun h => hn3 (by linear_combination -h)
  generalize P.pow (d + e * x) (-(k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (f + g * x) n = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c * e * f + c * d * g + -1 * b * e * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule76_nondegenerate_fractional_real : rule76_nondegenerate.HoldsF .real :=
    rule76_nondegenerate_reduction Laws.real .real

theorem rule76_nondegenerate_fractional_complex : rule76_nondegenerate.HoldsF .complex :=
    rule76_nondegenerate_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule53` where the denominators of the result are not zero. -/
def rule53_nondegenerate : CRule := {rule53 with
  id := rule53.id ++ "_nondegenerate"
  conditions := rule53.conditions ++ [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "a"))
      (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]}

theorem rule53_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule53_nondegenerate.conditions rule53_nondegenerate.body
        rule53_nondegenerate.result rule53_nondegenerate.integrals := by
  refine L.reduction (derivative% rule53_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule53_nondegenerate, rule53, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨Ho1, Ho2, -, -, -, -, -, -, -, -, -, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H5 (by linear_combination h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : c * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show c * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * c
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (hn2)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule53_nondegenerate_fractional_real : rule53_nondegenerate.HoldsF .real :=
    rule53_nondegenerate_reduction Laws.real .real

theorem rule53_nondegenerate_fractional_complex : rule53_nondegenerate.HoldsF .complex :=
    rule53_nondegenerate_reduction Laws.complex .complex

theorem rule56_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule56.conditions rule56.body rule56.result rule56.integrals := by
  refine L.reduction (derivative% rule56) rfl (by decide) fun env hc x hF => ?_
  simp only [rule56, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨-, H1, -, -, -, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp4.1, H8⟩, ⟨⟨⟨H7, hp1.1⟩, mul_ne_zero (H5) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule56_fractional_real : rule56.HoldsF .real := rule56_reduction Laws.real

theorem rule56_fractional_complex : rule56.HoldsF .complex := rule56_reduction Laws.complex

/-- `rule58` where the denominators of the result are not zero. -/
def rule58_nondegenerate : CRule := {rule58 with
  id := rule58.id ++ "_nondegenerate"
  conditions := rule58.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "e")
      (.int 2)) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))
      (.var "e"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

theorem rule58_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule58_nondegenerate.conditions rule58_nondegenerate.body
        rule58_nondegenerate.result rule58_nondegenerate.integrals := by
  refine L.reduction (derivative% rule58_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule58_nondegenerate, rule58, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = (-1) * 2 * p + (k1 : 𝕜) - 3 := by linear_combination hi1
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-1) * 2 * p + (k1 : 𝕜) - 3 + 1) (r := P.pow (d + e
      * x) ((-1) * 2 * p + (k1 : 𝕜) - 3) * (d + e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := (-1) * 2
      * p + (k1 : 𝕜) - 3 + 1 + -1) (r := P.pow (d + e * x) ((-1) * 2 * p + (k1 : 𝕜) - 3)) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : 2 * p - (k1 : 𝕜) + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn3 : ((-1) * 2 * p + (k1 : 𝕜) - 3 + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show ((-1) * 2 * p + (k1 : 𝕜) - 3 + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (-1)
        * (a * e ^ 2 - b * d * e + c * d ^ 2) * (2 * p - (k1 : 𝕜) + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨⟨hp1.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : (-1) * 2 * p + (k1 : 𝕜) - 3 + 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * p + (k1 : 𝕜) - 3) = X2 at *
  generalize eD1 : (-1) * 2 * p + (k1 : 𝕜) - 3 + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule58_nondegenerate_fractional_real : rule58_nondegenerate.HoldsF .real :=
    rule58_nondegenerate_reduction Laws.real

theorem rule58_nondegenerate_fractional_complex : rule58_nondegenerate.HoldsF .complex :=
    rule58_nondegenerate_reduction Laws.complex

/-- `rule63` where the denominators of the result are not zero. -/
def rule63_nondegenerate : CRule := {rule63 with
  id := rule63.id ++ "_nondegenerate"
  conditions := rule63.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)]}

theorem rule63_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule63_nondegenerate.conditions rule63_nondegenerate.body
        rule63_nondegenerate.result rule63_nondegenerate.integrals := by
  refine L.reduction (derivative% rule63_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule63_nondegenerate, rule63, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, hq2, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H5
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = (-(k1 : 𝕜) - 1) / 2 := by linear_combination (1 / 2) * hq2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := ((-(k1 : 𝕜) - 1) / 2) + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b
      * x + c * x ^ 2) ((-(k1 : 𝕜) - 1) / 2) * (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := ((-(k1 : 𝕜) - 1) / 2) + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b
      * x + c * x ^ 2) ((-(k1 : 𝕜) - 1) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 2 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn3 : b * e - 2 * c * d ≠ 0 := fun h => H6 (by linear_combination h)
  have hn4 : e * ((-(k1 : 𝕜) - 1) / 2) * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c)
      * (d + e * x) ≠ 0 := by
    rw [show e * ((-(k1 : 𝕜) - 1) / 2) * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c)
        * (d + e * x) = ((-1) * ((k1 : 𝕜) + 1) * (b * e - 2 * c * d) ^ 2 * (d + e * x)) / (2
        * e) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2))
        (pow_ne_zero _ hn3)) (H9)) (mul_ne_zero (by norm_num) (H5))
  have hn5 : d * e * ((-(k1 : 𝕜) - 1) / 2) * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2)
      * c) ≠ 0 := by
    rw [show d * e * ((-(k1 : 𝕜) - 1) / 2) * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2)
        * c) = ((-1) * ((k1 : 𝕜) + 1) * d * (b * e - 2 * c * d) ^ 2) / (2
        * e) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H4))
        (pow_ne_zero _ hn3)) (mul_ne_zero (by norm_num) (H5))
  refine ⟨⟨hp5.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn4⟩, hn5⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn6 : b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c ≠ 0 := by
    rw [show b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c = ((b * e - 2 * c
        * d) ^ 2) / (e ^ 2) by (field_simp; ring)]
    exact div_ne_zero (pow_ne_zero _ hn3) (pow_ne_zero _ H5)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ((-(k1 : 𝕜) - 1) / 2) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c = D2 at *
  generalize eD3 : d + e * x = D3 at *
  have hm0 : -(k1 : 𝕜) - 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hm1 : -(b * e) + 2 * c * d ≠ 0 := fun h => hn3 (by linear_combination -h)
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule63_nondegenerate_fractional_real : rule63_nondegenerate.HoldsF .real :=
    rule63_nondegenerate_reduction Laws.real .real

theorem rule63_nondegenerate_fractional_complex : rule63_nondegenerate.HoldsF .complex :=
    rule63_nondegenerate_reduction Laws.complex .complex

/-- `rule64` where the denominators of the result are not zero. -/
def rule64_nondegenerate : CRule := {rule64 with
  id := rule64.id ++ "_nondegenerate"
  conditions := rule64.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)]}

theorem rule64_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule64_nondegenerate.conditions rule64_nondegenerate.body
        rule64_nondegenerate.result rule64_nondegenerate.integrals := by
  refine L.reduction (derivative% rule64_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule64_nondegenerate, rule64, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2, hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H6
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz1)
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : (f + g * x) ^ (k1 - 2) = (f + g * x) ^ k1 * ((f + g
      * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1 + -1) (r := (f + g * x) ^ k1
      * ((f + g * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz2)
  have hp5 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 2) (r := (f + g * x) ^ k1
      * ((f + g * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H7 (by linear_combination h)
  have hn3 : p ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn4 : p * (2 * c * d + -1 * b * e) * (d + e * x) ≠ 0 := by
    rw [show p * (2 * c * d + -1 * b * e) * (d + e * x) = (-1) * (b * e - 2 * c * d) * p * (d + e
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (H10)
  have hn5 : p * e ^ 2 * (2 * c * d + -1 * b * e) ≠ 0 := by
    rw [show p * e ^ 2 * (2 * c * d + -1 * b * e) = (-1) * p * e ^ 2 * (b * e - 2 * c * d) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (pow_ne_zero _ H6)) (hn2)
  refine ⟨⟨hp6.1, H9⟩, ⟨⟨⟨hp2.1, hp3.1⟩, hn4⟩, hn5⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : 2 * c * d + -1 * b * e = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule64_nondegenerate_fractional_real : rule64_nondegenerate.HoldsF .real :=
    rule64_nondegenerate_reduction Laws.real .real

theorem rule64_nondegenerate_fractional_complex : rule64_nondegenerate.HoldsF .complex :=
    rule64_nondegenerate_reduction Laws.complex .complex

/-- `rule68` where the denominators of the result are not zero. -/
def rule68_nondegenerate : CRule := {rule68 with
  id := rule68.id ++ "_nondegenerate"
  conditions := rule68.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "d") (.var "g"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f"))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c"))
      (.var "d"))) (.int 0)]}

theorem rule68_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule68_nondegenerate.conditions rule68_nondegenerate.body
        rule68_nondegenerate.result rule68_nondegenerate.integrals := by
  refine L.reduction (derivative% rule68_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule68_nondegenerate, rule68, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, ⟨k1, rfl⟩, -, ⟨k2, hi1⟩, Ho1, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H6
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hz1 : (f + g * x) ^ (k1 + 1) = (f + g * x) ^ k1 * (f + g
      * x) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + 1) (r := (f + g * x) ^ k1 * (f + g
      * x)) (k1 + 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + 1 + -1) (r := (f + g
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + -1) (r := P.pow (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2) (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : d * g - e * f ≠ 0 := fun h => H7 (by linear_combination h)
  have hn3 : (k1 : 𝕜) - (k2 : 𝕜) ≠ 0 := fun h => H4 (by linear_combination (-1 / 2) * h)
  have hn4 : b * e - 2 * c * d ≠ 0 := fun h => H8 (by linear_combination h)
  have hn5 : (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * (2 * c * d + -1 * b * e) * (e * f + -1 * d
      * g) ≠ 0 := by
    rw [show (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * (2 * c * d + -1 * b * e) * (e * f + -1 * d
        * g) = (-1 / 2) * (d * g - e * f) * ((k1 : 𝕜) - (k2 : 𝕜)) * (b * e - 2 * c
        * d) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (hn4)
  refine ⟨⟨hp1.1, H10⟩, ⟨⟨⟨hp2.1, H10⟩, hn5⟩, hn5⟩, ?_⟩
  have hx1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn6 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn4 (by linear_combination -h)
  have hn7 : e * f + -1 * d * g ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 = D2 at *
  generalize eD3 : 2 * c * d + -1 * b * e = D3 at *
  generalize eD4 : e * f + -1 * d * g = D4 at *
  generalize eD5 : d + e * x = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rule68_nondegenerate_fractional_real : rule68_nondegenerate.HoldsF .real :=
    rule68_nondegenerate_reduction Laws.real

theorem rule68_nondegenerate_fractional_complex : rule68_nondegenerate.HoldsF .complex :=
    rule68_nondegenerate_reduction Laws.complex

theorem rule71_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule71.conditions rule71.body rule71.result rule71.integrals := by
  refine L.reduction (derivative% rule71) rfl (by decide) fun env hc x hF => ?_
  simp only [rule71, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Hg1, Ho1, -, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (-p) + -1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d + e * x) (e := (-p) + 1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1
      * 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : g * (n + 1) ≠ 0 := by
    rw [show g * (n + 1) = g * (n + 1) by ring]
    exact mul_ne_zero (H4) (hn2)
  have hn4 : e * g * (n + 1) ≠ 0 := by
    rw [show e * g * (n + 1) = e * g * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H4)) (hn2)
  refine ⟨⟨⟨hp5.1, hp1.1⟩, hp6.1⟩, ⟨⟨⟨⟨H7, hp1.1⟩, H9⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : n + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule71_fractional_real : rule71.HoldsF .real := rule71_reduction Laws.real .real

theorem rule71_fractional_complex : rule71.HoldsF .complex := rule71_reduction Laws.complex .complex

theorem rule72_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule72.conditions rule72.body rule72.result rule72.integrals := by
  refine L.reduction (derivative% rule72) rfl (by decide) fun env hc x hF => ?_
  simp only [rule72, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Hg1, H1, -, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (-p) + -1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d + e * x) (e := (-p) + 1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1
      * 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : n + p + 1 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : g * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show g * ((-p) + -1 * n + -1 * 1) = (-1) * g * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn2)
  have hn4 : e ^ 2 * g * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show e ^ 2 * g * ((-p) + -1 * n + -1 * 1) = (-1) * g * e ^ 2 * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (pow_ne_zero _ H3)) (hn2)
  refine ⟨⟨⟨hp5.1, H10⟩, hp6.1⟩, ⟨⟨⟨⟨H9, hp1.1⟩, H11⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn5 : (-p) + -1 * n + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : (-p) + -1 * n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule72_fractional_real : rule72.HoldsF .real := rule72_reduction Laws.real

theorem rule72_fractional_complex : rule72.HoldsF .complex := rule72_reduction Laws.complex

theorem rule73_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule73.conditions rule73.body rule73.result rule73.integrals := by
  refine L.reduction (derivative% rule73) rfl (by decide) fun env hc x hF => ?_
  simp only [rule73, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Ho1, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p)
      * ((d + e * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * (f + g
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : c * (p + 1) ≠ 0 := by
    rw [show c * (p + 1) = c * (p + 1) by ring]
    exact mul_ne_zero (H6) (hn2)
  refine ⟨⟨⟨hp1.1, hp6.1⟩, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H8⟩, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule73_fractional_real : rule73.HoldsF .real := rule73_reduction Laws.real .real

theorem rule73_fractional_complex : rule73.HoldsF .complex := rule73_reduction Laws.complex .complex

/-- `rule74` where the denominators of the result are not zero. -/
def rule74_nondegenerate : CRule := {rule74 with
  id := rule74.id ++ "_nondegenerate"
  conditions := rule74.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul
      (.var "b") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1))
      (.var "c")) (.var "d")) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1))
      (.var "c")) (.var "e")) (.var "f"))) (.int 0)]}

theorem rule74_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule74_nondegenerate.conditions rule74_nondegenerate.body
        rule74_nondegenerate.result rule74_nondegenerate.integrals := by
  refine L.reduction (derivative% rule74_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule74_nondegenerate, rule74, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Ho1, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p)
      * ((d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : b * e * g - c * d * g - c * e * f ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : (p + 1) * (c * e * f + c * d * g + -1 * b * e * g) ≠ 0 := by
    rw [show (p + 1) * (c * e * f + c * d * g + -1 * b * e * g) = (-1) * (b * e * g - c * d
        * g - c * e * f) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  refine ⟨⟨⟨hp1.1, H10⟩, hp3.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn6 : c * e * f + c * d * g + -1 * b * e * g ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : c * e * f + c * d * g + -1 * b * e * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule74_nondegenerate_fractional_real : rule74_nondegenerate.HoldsF .real :=
    rule74_nondegenerate_reduction Laws.real .real

theorem rule74_nondegenerate_fractional_complex : rule74_nondegenerate.HoldsF .complex :=
    rule74_nondegenerate_reduction Laws.complex .complex

theorem rule75_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule75.conditions rule75.body rule75.result rule75.integrals := by
  refine L.reduction (derivative% rule75) rfl (by decide) fun env hc x hF => ?_
  simp only [rule75, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Hg1, H1, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p)
      * ((d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * (f + g
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : n + p + 1 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : c * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show c * ((-p) + -1 * n + -1 * 1) = (-1) * c * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn2)
  have hn4 : c * e * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show c * e * ((-p) + -1 * n + -1 * 1) = (-1) * c * e * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H3)) (hn2)
  refine ⟨⟨⟨H9, hp6.1⟩, H11⟩, ⟨⟨⟨⟨hp1.1, H10⟩, hp2.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : (-p) + -1 * n + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : (-p) + -1 * n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule75_fractional_real : rule75.HoldsF .real := rule75_reduction Laws.real

theorem rule75_fractional_complex : rule75.HoldsF .complex := rule75_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 1.2.1.3 #66 over `ℂ`: `p` is an integer, or `e` is real. -/
def rule66_nondegenerate : CRule := {rule66 with
  id := rule66.id ++ "_nondegenerate"
  conditions := rule66.conditions ++ [.or (.int (.var "p")) (.gt (.pow (.var "e") (.int 2))
      (.int 0))]}

theorem rule66_nondegenerate_fractional_complex : rule66_nondegenerate.HoldsF .complex := by
  refine Laws.complex.linear (by decide) fun env hc x hF => ?_
  simp [rule66_nondegenerate, rule66, Conds, CondVal, Doms, Dom, val, withHoles,
      Expr.closed] at hc hF ⊢
  obtain ⟨hq, ha, hd, hc, he⟩ := hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hm, hn⟩, hp⟩ := hF
  have real : ∀ {z : ℂ}, z.im = 0 → ∃ r : ℝ, z = r := fun {z} h => ⟨z.re, Complex.ext rfl
      (by simpa using h)⟩
  have hd0 : d ≠ 0 := fun h => by have := hd.2.2; simp [h] at this
  have hc0 : c ≠ 0 := fun h => by have := hc.2.2; simp [h] at this
  have he0 : e ≠ 0 := fun h => mul_ne_zero hc0 (pow_ne_zero 2 hd0) (by rw [h] at hq; simpa using hq)
  have e1 : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    field_simp
    linear_combination -x * hq
  rw [e1] at hp ⊢
  have key : PowerExt.complex.powDefined (d + e * x) p ∧
      PowerExt.complex.powDefined (a * d⁻¹ + c * e⁻¹ * x) p ∧
      PowerExt.complex.pow ((d + e * x) * (a * d⁻¹ + c * e⁻¹ * x)) p =
        PowerExt.complex.pow (d + e * x) p * PowerExt.complex.pow (a * d⁻¹ + c * e⁻¹ * x) p := by
    by_cases hi : ∃ k : ℤ, p = k
    · obtain ⟨k, rfl⟩ := hi
      have h0 := mul_ne_zero_iff.1 (PowerCalc.complex.ne_zero _ _ hp)
      refine ⟨PowerCalc.complex.int_defined _ k h0.1, PowerCalc.complex.int_defined _ k h0.2, ?_⟩
      simp only [PowerCalc.complex.pow_int, mul_zpow]
    · have he := he.resolve_left hi
      obtain ⟨a, rfl⟩ := real (by simpa using ha.2.1)
      obtain ⟨c, rfl⟩ := real (by simpa using hc.1)
      obtain ⟨d, rfl⟩ := real (by simpa using hd.2.1)
      have hei : e.im = 0 := by
        have h1 := he.2.1
        have h2 := he.2.2
        simp [pow_two] at h1 h2
        by_contra h
        have : e.re = 0 := by
          have : e.re * e.im = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_right h
        rw [this] at h2
        nlinarith [mul_self_pos.2 h]
      obtain ⟨e, rfl⟩ := real hei
      have ha : 0 < a := by simpa using ha.2.2
      have hc : c < 0 := by simpa using hc.2.2
      have hd : 0 < d := by simpa using hd.2.2
      obtain ⟨h1, h2, h3⟩ := split_opposite ha hc hd (by exact_mod_cast he0) x p
        (hp.resolve_right fun h => hi h.2)
      exact ⟨.inl h1, .inl h2, h3⟩
  obtain ⟨h1, h2, h3⟩ := key
  have h4 := PowerAlg.complex.add _ _ _ hm h1
  refine ⟨⟨⟨h4.1, hn⟩, ⟨hd0, he0⟩, h2⟩, ?_⟩
  rw [h4.2, h3]
  ring

end

end OSR.Rubi.S1_2_1_3
