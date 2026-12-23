module

public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_1_1.Proofs1
public import OSR.Rubi.C1.S1_2_1_1.Proofs1
public import OSR.Rubi.C1.S1_4_1.Stated
public import OSR.Rule
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MiscellaneousAlgebraic
public import OSR.Toolkit.OpenSubstitution
public import OSR.Toolkit.OppositeArguments
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_1

section
open OSR OSR.Calculus

def rule56_nondegenerate : CRule := {rule56 with
  id := rule56.id ++ "_nondegenerate", conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))] ++ [.ne (.var "d") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r141c56Nondeg_weighted (I : Interp K) :
    WeightedStep I rule56_nondegenerate.conditions rule56_nondegenerate.body (.var "u") _root_.OSR.Handoff.Lp47AlgebraProofs.Helpers.multiplier := by
  intro env gs z w source
  have im : I.toInt? (-1:K) = some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have rel := gs rule56_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  have hd := gs rule56_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rule56_nondegenerate,rule56,Cond.Holds,Defined,eval] at rel hd
  rcases hn : I.toInt? (env "n") with _|jn
  · project [weightedEnv,rule56_nondegenerate,rule56,Defined,eval,hn,im] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [weightedEnv,rule56_nondegenerate,rule56,Defined,eval,hp,hn,im] at source
  project [weightedEnv,rule56_nondegenerate,rule56,_root_.OSR.Handoff.Lp47AlgebraProofs.Helpers.multiplier,Defined,eval,hn,hp,im] at source ⊢
  have den : env "c"+env "d"*z^jn≠0 := by grind
  have ratio : env "e"*(env "a"+env "b"*z^jn)*(env "c"+env "d"*z^jn)⁻¹ =
      env "b"*env "e"*(env "d")⁻¹ := by
    exact Toolkit.affine_ratio rel hd den
  have nz : jp<0 → env "b"*env "e"*(env "d")⁻¹≠0 := by
    intro neg
    rw [← ratio]
    exact mul_ne_zero (mul_ne_zero (by grind) (by grind)) (inv_ne_zero den)
  rw [ratio]
  simp_all [mul_comm]

theorem rule56_nondegenerate_real : rule56_nondegenerate.Holds .real :=
  scaled (C:=_root_.OSR.Handoff.Lp47AlgebraProofs.Helpers.multiplier) (by decide) (r141c56Nondeg_weighted _)

theorem rule56_nondegenerate_complex : rule56_nondegenerate.Holds .complex :=
  scaled (C:=_root_.OSR.Handoff.Lp47AlgebraProofs.Helpers.multiplier) (by decide) (r141c56Nondeg_weighted _)

theorem r141c57_weighted (I : Interp K) :
    WeightedStep I rule57.conditions rule57.body rule57.integrals[0].2 (.int 1) := by
  intro env _ z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  rcases hn : I.toInt? (env "n") with _|jn
  · project [weightedEnv,rule57,Defined,eval,hn,im] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [weightedEnv,rule57,Defined,eval,hp,hn,im] at source
  project [weightedEnv,rule57,Defined,eval,hn,hp,im] at source ⊢
  have den : env "c"+env "d"*z^jn≠0 := by grind
  have expand : env "e"*(env "a"+env "b"*z^jn) =
      env "a"*env "e"+env "b"*env "e"*z^jn := by ring
  have num : jp<0 → env "a"*env "e"+env "b"*env "e"*z^jn≠0 := by
    intro neg
    rw [←expand]
    exact mul_ne_zero (by grind) (by grind)
  have dn := zpow_ne_zero jp den
  rw [expand,mul_zpow,inv_zpow]
  grind

theorem rule57_real : rule57.Holds .real := single (r141c57_weighted _)

theorem rule57_complex : rule57.Holds .complex := single (r141c57_weighted _)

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
open OSR OSR.Calculus

def rule52_nondegenerate : CRule := {rule52 with
  id := rule52.id ++ "_nondegenerate", conditions := [.int (.var "q"), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))] ++ [.ne (.var "b") (.int 0)]}

def rule53_nondegenerate : CRule := {rule53 with
  id := rule53.id ++ "_nondegenerate", conditions := [.int (.var "q"), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))] ++ [.ne (.var "b") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem r141c42_weighted (I : Interp K) :
    WeightedStep I rule42.conditions rule42.body rule42.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rule42.conditions[0] (by exact List.getElem_mem ..)
  project [rule42,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at half
  have rel := gs rule42.conditions[1] (by exact List.getElem_mem ..)
  project [rule42,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at rel
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule42,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rule42,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rule42,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [rule42,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [rule42,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hq,hn,hnon2] at source ⊢
  have factor : (env "a1"+env "b1"*z^jnon2)*(env "a2"+env "b2"*z^jnon2)=env "a1"*env "a2"+env "b1"*env "b2"*z^jn := by
    rw [de,twice]
    exact conjugates _ _ _ _ _ rel
  have power := mul_zpow (env "a1"+env "b1"*z^jnon2) (env "a2"+env "b2"*z^jnon2) jp
  rw [factor] at power
  have nonzero : jp<0 → env "a1"*env "a2"+env "b1"*env "b2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind

theorem rule42_real : rule42.Holds .real := single (r141c42_weighted _)

theorem rule42_complex : rule42.Holds .complex := single (r141c42_weighted _)

theorem r141c43_weighted (I : Interp K) :
    WeightedStep I rule43.conditions rule43.body rule43.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rule43.conditions[0] (by exact List.getElem_mem ..)
  project [rule43,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at half
  have rel := gs rule43.conditions[2] (by exact List.getElem_mem ..)
  project [rule43,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at rel
  have doubled := gs rule43.conditions[1] (by exact List.getElem_mem ..)
  project [rule43,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at doubled
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule43,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rule43,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rule43,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [rule43,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [rule43,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hq,hn,hnon2,dbln,dn2] at source ⊢
  have factor : (env "a1"+env "b1"*z^jnon2)*(env "a2"+env "b2"*z^jnon2)=env "a1"*env "a2"+env "b1"*env "b2"*z^jn := by
    rw [de,twice]
    exact conjugates _ _ _ _ _ rel
  have power := mul_zpow (env "a1"+env "b1"*z^jnon2) (env "a2"+env "b2"*z^jnon2) jp
  rw [factor] at power
  have nonzero : jp<0 → env "a1"*env "a2"+env "b1"*env "b2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind

theorem rule43_real : rule43.Holds .real := single (r141c43_weighted _)

theorem rule43_complex : rule43.Holds .complex := single (r141c43_weighted _)

theorem r141c46_weighted (I : Interp K) :
    WeightedStep I rule46.conditions rule46.body rule46.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rule46.conditions[0] (by exact List.getElem_mem ..)
  project [rule46,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at half
  have rel := gs rule46.conditions[1] (by exact List.getElem_mem ..)
  project [rule46,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at rel
  rcases hr : I.toInt? (env "r") with _|jr
  · project [rule46,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hr] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule46,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hr,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rule46,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hr,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rule46,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hr,hp,hq,hn] at source
  rcases hn2 : I.toInt? (env "n2") with _|jn2
  · project [rule46,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hr,hp,hq,hn,hn2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have vh := (I.toInt?_eq _ _).1 hn2
  have de : jn=2*jn2 := by
    exact_mod_cast (show (jn:K)=2*(jn2:K) by rw [←vn,←vh,half];ring)
  project [rule46,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hr,hp,hq,hn,hn2] at source ⊢
  have factor : (env "e1"+env "f1"*z^jn2)*(env "e2"+env "f2"*z^jn2)=env "e1"*env "e2"+env "f1"*env "f2"*z^jn := by
    rw [de,twice]
    exact conjugates _ _ _ _ _ rel
  have power := mul_zpow (env "e1"+env "f1"*z^jn2) (env "e2"+env "f2"*z^jn2) jr
  rw [factor] at power
  have nonzero : jr<0 → env "e1"*env "e2"+env "f1"*env "f2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind

theorem rule46_real : rule46.Holds .real := single (r141c46_weighted _)

theorem rule46_complex : rule46.Holds .complex := single (r141c46_weighted _)

theorem r141c52Nondeg_weighted (I : Interp K) :
    WeightedStep I rule52_nondegenerate.conditions rule52_nondegenerate.body rule52_nondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rule52_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rule52_nondegenerate,rule52,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at rel
  have guard := gs rule52_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule52_nondegenerate,rule52,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule52_nondegenerate,rule52,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rule52_nondegenerate,rule52,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rule52_nondegenerate,rule52,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hq,hn] at source
  have vq := (I.toInt?_eq _ _).1 hq
  have dblq : I.toInt? (2*env "q")=some (2*jq) := (I.toInt?_eq _ _).2 (by rw [vq];push_cast;ring)
  project [rule52_nondegenerate,rule52,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hq,hn,dblq] at source ⊢
  have dep := proportional (env "a") (env "b") (env "c") (env "d") (z^jn) guard rel
  have poweq := congrArg (fun y : K => y^jq) dep
  simp only [mul_zpow] at poweq
  have tw := twice (env "a"+env "b"*z^jn) jq
  have den : jq<0 → env "d"≠0 := by
    intro neg zero
    rw [zero,zero_mul,zero_mul] at dep
    grind
  have num : jq<0 → env "a"+env "b"*z^jn≠0 := by grind
  have shifted : 2*jq<0 → env "a"+env "b"*z^jn≠0 := fun h => num (by omega)
  have eqn : env "e"*(env "a"+env "b"*z^jn)^jq*(env "c"+env "d"*z^jn)^jq =
      env "e"*(env "d"*(env "b")⁻¹)^jq*(env "a"+env "b"*z^jn)^(2*jq) := by
    rw [tw,dep,mul_zpow]
    ring
  grind

theorem rule52_nondegenerate_real : rule52_nondegenerate.Holds .real := single (r141c52Nondeg_weighted _)

theorem rule52_nondegenerate_complex : rule52_nondegenerate.Holds .complex := single (r141c52Nondeg_weighted _)

theorem r141c53Nondeg_weighted (I : Interp K) :
    WeightedStep I rule53_nondegenerate.conditions rule53_nondegenerate.body rule53_nondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rule53_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rule53_nondegenerate,rule53,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at rel
  have guard := gs rule53_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule53_nondegenerate,rule53,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule53_nondegenerate,rule53,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rule53_nondegenerate,rule53,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rule53_nondegenerate,rule53,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hq,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  project [rule53_nondegenerate,rule53,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hq,hn,dbln] at source ⊢
  have fact := opposite (env "a") (env "b") (env "c") (env "d") (z^jn) guard rel
  rw [←twice] at fact
  have powers := mul_zpow (env "a"+env "b"*z^jn) (env "c"+env "d"*z^jn) jq
  rw [fact] at powers
  have nz : jq<0 → -(env "a")^2*env "d"*(env "b")⁻¹ + env "b"*env "d"*z^(2*jn)≠0 := by
    intro neg
    rw [←fact]
    exact mul_ne_zero (by grind) (by grind)
  have eqn : env "e"*(env "a"+env "b"*z^jn)^jq*(env "c"+env "d"*z^jn)^jq =
      env "e"*(-(env "a")^2*env "d"*(env "b")⁻¹ + env "b"*env "d"*z^(2*jn))^jq := by rw [powers];ring
  grind

theorem rule53_nondegenerate_real : rule53_nondegenerate.Holds .real := single (r141c53Nondeg_weighted _)

theorem rule53_nondegenerate_complex : rule53_nondegenerate.Holds .complex := single (r141c53Nondeg_weighted _)

theorem r141c55_weighted (I : Interp K) :
    WeightedStep I rule55.conditions rule55.body rule55.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  clear gs
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule55,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rule55,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  project [rule55,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hn,dbln] at source ⊢
  have fact := expand_scaled (env "a") (env "b") (env "c") (env "d") (env "e") (z^jn)
  rw [←twice] at fact
  rw [←fact]
  grind

theorem rule55_real : rule55.Holds .real := single (r141c55_weighted _)

theorem rule55_complex : rule55.Holds .complex := single (r141c55_weighted _)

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
open OSR OSR.Calculus

def rule34_nondegenerate : CRule := {rule34 with
  id := rule34.id ++ "_nondegenerate", conditions := [.int (.var "m")] ++ [.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem r141c34Nondeg_weighted (I : Interp K) :
    WeightedStep I rule34_nondegenerate.conditions rule34_nondegenerate.body rule34_nondegenerate.integrals[0].2 _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff1 := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have guard := gs rule34_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rule34_nondegenerate,rule34,weightedEnv,Defined,eval,im,i2,i1,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff1,Cond.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rule34_nondegenerate,rule34,weightedEnv,Defined,eval,im,i2,i1,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff1,hm] at source
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rule34_nondegenerate,rule34,weightedEnv,Defined,eval,im,i2,i1,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff1,hm,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have summn : I.toInt? ((env "m")+(env "n"))=some (jm+jn) := (I.toInt?_eq _ _).2 (by rw [vm,vn];push_cast;ring)
  project [rule34_nondegenerate,rule34,weightedEnv,Defined,eval,im,i2,i1,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff1,hm,hn,summn] at source ⊢
  have branch : env "b"≠0 ∨ jm=0 := by
    rcases guard with h|h
    · exact Or.inl h
    · right
      exact_mod_cast (show (jm:K)=0 by rw [←vm,h])
  obtain ⟨neg,nz,shift,val⟩ := transfer (env "b") (env "v") jm jn branch (by grind) (by intro h; exact mul_ne_zero (by grind) (by grind))
  grind

theorem rule34_nondegenerate_real : rule34_nondegenerate.Holds .real := scaled (C:=_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff1) (by decide) (r141c34Nondeg_weighted _)

theorem rule34_nondegenerate_complex : rule34_nondegenerate.Holds .complex := scaled (C:=_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff1) (by decide) (r141c34Nondeg_weighted _)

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_4_1.rule56 _root_.OSR.Rubi.S1_4_1.rule52 _root_.OSR.Rubi.S1_4_1.rule53
  _root_.OSR.Rubi.S1_4_1.rule2 _root_.OSR.Rubi.S1_4_1.rule16 _root_.OSR.Rubi.S1_4_1.rule34
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #34: an integer power of `v` joins a power of `b v`. -/
theorem r141c34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule34_nondegenerate.conditions rule34_nondegenerate.body
      rule34_nondegenerate.result rule34_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule34_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "m" = m, env "n" = n, env "v" = v, env "Fx" = Fx at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨-, hB⟩ := hF
  have hB0 := K.ne_zero _ _ hB
  have hb := left_ne_zero_of_mul hB0
  simp only [K.pow_int]
  refine ⟨K.defined_of_eq k hB (add_comm _ _), fun Φ h1 =>
    ⟨⟨K.int_defined b k hb, Or.inl (zpow_ne_zero k hb)⟩, ?_⟩⟩
  convert h1.const_mul (b ^ k)⁻¹ using 1
  rw [K.pow_eq k hB0 (add_comm _ _), mul_zpow]
  field_simp [zpow_ne_zero k hb]

theorem rule34_nondegenerate_fractional_real : rule34_nondegenerate.HoldsF .real :=
  r141c34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF .complex :=
  r141c34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #42: `(a1 + b1 x^(n/2))^p (a2 + b2 x^(n/2))^p = (a1 a2 + b1 b2 x^n)^p` when `a2 b1 + a1 b2 =
  0`. -/
theorem r141c42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" rule42.conditions rule42.body
      rule42.result rule42.integrals := by
  intro env hcs t hF
  simp [rule42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" = q, env "u" = u, env
    "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hh, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨⟨hH, hA⟩, -, hB⟩, hN, hC⟩ := hF
  have h2n : 2 * non2 = n := by rw [hh]; field_simp
  have hs (x : 𝕜) (hx : P.powDefined x non2) : a1 * a2 + b1 * b2 * P.pow x n =
      (a1 + b1 * P.pow x non2) * (a2 + b2 * P.pow x non2) := by
    rw [← h2n, (Toolkit.pow_two_mul_eq_sq combine hx).2]
    linear_combination -P.pow x non2 * hrel
  have hp (x : 𝕜) := product a1 a2 b1 b2 (P.pow x non2) p h1 h2 hrel
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (a1 * a2 + b1 * b2 * P.pow x n) p :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds, (hp t hA.self_of_nhds hB.self_of_nhds).2]
  ring

theorem rule42_fractional_real : rule42.HoldsF .real :=
  r141c42_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast Toolkit.real_pow_product

theorem rule42_fractional_complex : rule42.HoldsF .complex :=
  r141c42_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast Toolkit.complex_pow_product

/-- #43: #42 next to a power of a trinomial. -/
theorem r141c43_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" rule43.conditions rule43.body
      rule43.result rule43.integrals := by
  intro env hcs t hF
  simp [rule43, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env "q" = q, env
    "u" = u, env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "non2" = non2, env
    "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hh, rfl, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨⟨hH, hA⟩, -, hB⟩, ⟨hN, hN2⟩, hC⟩ := hF
  have h2n : 2 * non2 = n := by rw [hh]; field_simp
  have hs (x : 𝕜) (hx : P.powDefined x non2) : a1 * a2 + b1 * b2 * P.pow x n =
      (a1 + b1 * P.pow x non2) * (a2 + b2 * P.pow x non2) := by
    rw [← h2n, (Toolkit.pow_two_mul_eq_sq combine hx).2]
    linear_combination -P.pow x non2 * hrel
  have hp (x : 𝕜) := product a1 a2 b1 b2 (P.pow x non2) p h1 h2 hrel
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (a1 * a2 + b1 * b2 * P.pow x n) p :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds, (hp t hA.self_of_nhds hB.self_of_nhds).2]
  ring

theorem rule43_fractional_real : rule43.HoldsF .real :=
  r141c43_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast Toolkit.real_pow_product

theorem rule43_fractional_complex : rule43.HoldsF .complex :=
  r141c43_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast Toolkit.complex_pow_product

/-- #46: #42 next to two powers of binomials. -/
theorem r141c46_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body
      rule46.result rule46.integrals := by
  intro env hcs t hF
  simp [rule46, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q, env "r" = r, env "e1" = e1, env "f1" = f1, env "e2" = e2, env "f2" = f2, env "n2" = n2
    at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hh, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨⟨⟨hN, hP⟩, -, hC⟩, hH, hA⟩, -, hB⟩ := hF
  have h2n : 2 * n2 = n := by rw [hh]; field_simp
  have hs (x : 𝕜) (hx : P.powDefined x n2) : e1 * e2 + f1 * f2 * P.pow x n =
      (e1 + f1 * P.pow x n2) * (e2 + f2 * P.pow x n2) := by
    rw [← h2n, (Toolkit.pow_two_mul_eq_sq combine hx).2]
    linear_combination -P.pow x n2 * hrel
  have hp (x : 𝕜) := product e1 e2 f1 f2 (P.pow x n2) r h1 h2 hrel
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (e1 * e2 + f1 * f2 * P.pow x n) r :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds, (hp t hA.self_of_nhds hB.self_of_nhds).2]
  ring

theorem rule46_fractional_real : rule46.HoldsF .real :=
  r141c46_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast Toolkit.real_pow_product

theorem rule46_fractional_complex : rule46.HoldsF .complex :=
  r141c46_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast Toolkit.complex_pow_product

omit [CharZero 𝕜] in
/-- #52: `c + d x^n = (d / b) (a + b x^n)` when `b c = a d`, inside a power. -/
theorem r141c52Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule52_nondegenerate.conditions rule52_nondegenerate.body
      rule52_nondegenerate.result rule52_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule52_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "u" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, hrel, hb⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have e2 (x : 𝕜) : P.pow x (2 * (k : 𝕜)) = x ^ (2 * k) := by exact_mod_cast K.pow_int x (2 * k)
  simp only [K.pow_int, e2] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, hE⟩ := hF
  have hC1 (y : 𝕜) : c + d * y = d * b⁻¹ * (a + b * y) := by
    field_simp
    linear_combination hrel
  have hd := left_ne_zero_of_mul (hC1 _ ▸ K.ne_zero _ _ hC.self_of_nhds)
  have hs (y : 𝕜) : e * (d * b⁻¹) ^ k * (a + b * y) ^ (2 * k) =
      e * (a + b * y) ^ k * (c + d * y) ^ k := by
    rw [hC1, mul_zpow _ (a + b * y), two_mul, zpow_add' (by
      by_cases h : k = 0
      · simp [h]
      · exact Or.inr (by omega))]
    ring
  have hA2 := hA.mono fun x h => K.int_defined _ (2 * k) (K.ne_zero _ _ h)
  push_cast at hA2
  simp only [hs]
  exact ⟨⟨⟨⟨Or.inl hb, K.int_defined _ k hd⟩, hN, hA2⟩, hE⟩, fun Φ h1 => h1⟩

theorem rule52_nondegenerate_fractional_real : rule52_nondegenerate.HoldsF .real :=
  r141c52Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule52_nondegenerate_fractional_complex : rule52_nondegenerate.HoldsF .complex :=
  r141c52Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #53: `(a + b x^n) (c + d x^n) = -a^2 d / b + b d x^(2 n)` when `b c = -a d`, inside a power. -/
theorem r141c53Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" rule53_nondegenerate.conditions rule53_nondegenerate.body
      rule53_nondegenerate.result rule53_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule53_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "u" = u at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, hrel, hb⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_int] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, hE⟩ := hF
  have hs (x : 𝕜) (hx : P.powDefined x n) : -(a ^ 2 * d * b⁻¹) + b * d * P.pow x (2 * n) =
      (a + b * P.pow x n) * (c + d * P.pow x n) := by
    rw [(Toolkit.pow_two_mul_eq_sq combine hx).2]
    field_simp
    linear_combination (-a - b * P.pow x n) * hrel
  have hD := (hN.and (hA.and hC)).mono fun x h => (hs x h.1).symm ▸ K.int_defined _ k
    (mul_ne_zero (K.ne_zero _ _ h.2.1) (K.ne_zero _ _ h.2.2))
  have hG := (hN.and hE).mono fun x h => show P.powDefined
      (e * (-(a ^ 2 * d * b⁻¹) + b * d * P.pow x (2 * n)) ^ k) p by
    rw [hs x h.1, mul_zpow, ← mul_assoc]
    exact h.2
  refine ⟨⟨⟨⟨Or.inl hb, hN.mono fun x h => (Toolkit.pow_two_mul_eq_sq combine h).1⟩, hD⟩, hG⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [hs t hN.self_of_nhds, mul_zpow, ← mul_assoc e]

theorem rule53_nondegenerate_fractional_real : rule53_nondegenerate.HoldsF .real :=
  r141c53Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule53_nondegenerate_fractional_complex : rule53_nondegenerate.HoldsF .complex :=
  r141c53Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- #55: the product of two binomials is expanded inside a power. -/
theorem r141c55_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" rule55.conditions rule55.body
      rule55.result rule55.integrals := by
  intro env _ t hF
  simp [rule55, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "u" = u at *
  obtain ⟨hN, hE⟩ := hF
  have hs (x : 𝕜) (hx : P.powDefined x n) :
      a * c * e + (b * c + a * d) * e * P.pow x n + b * d * e * P.pow x (2 * n) =
        e * (a + b * P.pow x n) * (c + d * P.pow x n) := by
    rw [(Toolkit.pow_two_mul_eq_sq combine hx).2]
    ring
  refine ⟨⟨⟨hN, hN.mono fun x h => (Toolkit.pow_two_mul_eq_sq combine h).1⟩, (hN.and hE).mono fun x h =>
    (hs x h.1).symm ▸ h.2⟩, fun Φ h1 => ?_⟩
  rwa [hs t hN.self_of_nhds] at h1

theorem rule55_fractional_real : rule55.HoldsF .real :=
  r141c55_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule55_fractional_complex : rule55.HoldsF .complex :=
  r141c55_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- #56: `(a + b x^n) / (c + d x^n) = b / d` when `b c = a d`, inside a power. -/
theorem r141c56Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule56_nondegenerate.conditions rule56_nondegenerate.body
      rule56_nondegenerate.result rule56_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule56_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "u" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, hd⟩ := hcs
  obtain ⟨⟨-, hC⟩, hE⟩ := hF
  have hC0 := K.ne_of_closed_neg_one hC.self_of_nhds
  have hs : e * (a + b * P.pow t n) * (c + d * P.pow t n)⁻¹ = b * e * d⁻¹ := by
    have key : a + b * P.pow t n = b * d⁻¹ * (c + d * P.pow t n) := by
      field_simp
      linear_combination -hrel
    rw [key]
    field_simp
  have hE := hE.self_of_nhds
  rw [hs] at hE ⊢
  intro Φ h1
  refine ⟨⟨Or.inl hd, hE⟩, ?_⟩
  convert h1.const_mul (P.pow (b * e * d⁻¹) p) using 1
  ring

theorem rule56_nondegenerate_fractional_real : rule56_nondegenerate.HoldsF .real :=
  r141c56Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule56_nondegenerate_fractional_complex : rule56_nondegenerate.HoldsF .complex :=
  r141c56Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #57: at `b = c = d = e = n = 1`, `p = 1/2`, `a = u = 0` and `x = -2` the integrand contains
`(x / (1 + x))^(1/2)`, a power of `2`, but the integral contains `x^(1/2)`. -/
theorem rule57_fractional_counterexample_real : ¬rule57.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "p" then 1 / 2 else if s = "a" ∨ s = "u" then 0 else 1
  have hcs : ∀ c ∈ rule57.conditions, CondF Interp.real PowerExt.real env c := by
    simp [rule57, CondF, DefinedF, evalF, env, PowerExt.real, Interp.real]
  have hF : ∀ᶠ v in 𝓝 (-2 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      rule57.body := by
    have hn : ∀ᶠ x in 𝓝 (-2 : ℝ), x ≠ 0 ∧ 1 + x ≠ 0 :=
      (continuousAt_id.eventually_ne (by norm_num)).and
        ((continuousAt_const.add continuousAt_id).eventually_ne (by norm_num))
    simp only [rule57, DefinedF, evalF, env, PowerExt.real, Interp.real,
      Function.update]
    simp
    refine ⟨⟨hn.mono fun x h => Or.inr ⟨h.1, 1, by simp⟩, hn.mono fun x h =>
      Or.inr (Or.inr ⟨h.2, -1, by simp⟩)⟩, ?_⟩
    filter_upwards [Iio_mem_nhds (show (-2 : ℝ) < -1 by norm_num)] with x hx
    have hx : x < -1 := hx
    have h1 : (1 + x)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
    rw [← Real.rpow_neg_one] at h1
    exact Or.inl (mul_pos_of_neg_of_neg (by linarith) h1)
  have hI := ((h env hcs (-2) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule57, DefinedF, evalF, env, PowerExt.real, Interp.real,
    Function.update] at hI
  have hk := Toolkit.not_intCast_of_not_dvd (𝕜 := ℝ) (x := 2⁻¹) 1 2 (by norm_num) (by norm_num)
  exact hI.1.2.elim (by norm_num) hk

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rule57_fractional_counterexample_complex : ¬rule57.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else if s = "a" ∨ s = "u" then 0 else 1
  have hcs : ∀ c ∈ rule57.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule57, CondF, DefinedF, evalF, env, PowerExt.complex, Interp.complex]
  have hF : ∀ᶠ v in 𝓝 (-2 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      rule57.body := by
    have hn : ∀ᶠ x in 𝓝 (-2 : ℂ), x ≠ 0 ∧ 1 + x ≠ 0 :=
      (continuousAt_id.eventually_ne (by norm_num)).and
        ((continuousAt_const.add continuousAt_id).eventually_ne (by norm_num))
    simp only [rule57, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
      Function.update]
    simp
    refine ⟨⟨hn.mono fun x h => Or.inr ⟨h.1, 1, by simp⟩, hn.mono fun x h =>
      Or.inr (Or.inr ⟨h.2, -1, by simp⟩)⟩, ?_⟩
    have hc : ContinuousAt (fun x : ℂ => x * (1 + x)⁻¹) (-2) :=
      continuousAt_id.mul ((continuousAt_const.add continuousAt_id).inv₀ (by norm_num))
    filter_upwards [hc.eventually (Complex.isOpen_slitPlane.eventually_mem (by norm_num))] with x hx
    rw [← Complex.cpow_neg_one] at hx
    exact Or.inl hx
  have hI := ((h env hcs (-2) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule57, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
    Function.update] at hI
  have hk := Toolkit.not_intCast_of_not_dvd (𝕜 := ℂ) (x := 2⁻¹) 1 2 (by norm_num) (by norm_num)
  exact hI.1.2.elim (by simp [Complex.mem_slitPlane_iff]) hk

end

end OSR.Rubi.S1_4_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_4_1.rule34_complex : OSR.Rubi.S1_4_1.rule34.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_4_1.rule34_nondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S1_4_1.rule34, OSR.Rubi.S1_4_1.rule34_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_4_1.rule34])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule34])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule34])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_4_1.rule34_nondegenerate_complex

theorem OSR.Rubi.S1_4_1.rule34_fractional_complex : OSR.Rubi.S1_4_1.rule34.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_4_1.rule34_nondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S1_4_1.rule34, OSR.Rubi.S1_4_1.rule34_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_4_1.rule34])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule34])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule34])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_4_1.rule34_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_4_1.rule34_fractional_real : OSR.Rubi.S1_4_1.rule34.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_4_1.rule34_nondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S1_4_1.rule34, OSR.Rubi.S1_4_1.rule34_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_4_1.rule34])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule34])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule34])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_4_1.rule34_nondegenerate_fractional_real

theorem OSR.Rubi.S1_4_1.rule34_real : OSR.Rubi.S1_4_1.rule34.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_4_1.rule34_nondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S1_4_1.rule34, OSR.Rubi.S1_4_1.rule34_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S1_4_1.rule34])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule34])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule34])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_4_1.rule34_nondegenerate_real

theorem OSR.Rubi.S1_4_1.rule52_complex : OSR.Rubi.S1_4_1.rule52.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_4_1.rule52_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule52, OSR.Rubi.S1_4_1.rule52_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule52_nondegenerate_complex

theorem OSR.Rubi.S1_4_1.rule52_fractional_complex : OSR.Rubi.S1_4_1.rule52.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_4_1.rule52_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule52, OSR.Rubi.S1_4_1.rule52_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule52_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_4_1.rule52_fractional_real : OSR.Rubi.S1_4_1.rule52.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_4_1.rule52_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule52, OSR.Rubi.S1_4_1.rule52_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule52_nondegenerate_fractional_real

theorem OSR.Rubi.S1_4_1.rule52_real : OSR.Rubi.S1_4_1.rule52.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_4_1.rule52_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule52, OSR.Rubi.S1_4_1.rule52_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule52_nondegenerate_real

theorem OSR.Rubi.S1_4_1.rule53_complex : OSR.Rubi.S1_4_1.rule53.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_4_1.rule53_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule53, OSR.Rubi.S1_4_1.rule53_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule53_nondegenerate_complex

theorem OSR.Rubi.S1_4_1.rule53_fractional_complex : OSR.Rubi.S1_4_1.rule53.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_4_1.rule53_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule53, OSR.Rubi.S1_4_1.rule53_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule53_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_4_1.rule53_fractional_real : OSR.Rubi.S1_4_1.rule53.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_4_1.rule53_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule53, OSR.Rubi.S1_4_1.rule53_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule53_nondegenerate_fractional_real

theorem OSR.Rubi.S1_4_1.rule53_real : OSR.Rubi.S1_4_1.rule53.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_4_1.rule53_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule53, OSR.Rubi.S1_4_1.rule53_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule53_nondegenerate_real

theorem OSR.Rubi.S1_4_1.rule56_complex : OSR.Rubi.S1_4_1.rule56.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_4_1.rule56_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule56, OSR.Rubi.S1_4_1.rule56_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule56_nondegenerate_complex

theorem OSR.Rubi.S1_4_1.rule56_fractional_complex : OSR.Rubi.S1_4_1.rule56.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_4_1.rule56_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule56, OSR.Rubi.S1_4_1.rule56_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule56_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_4_1.rule56_fractional_real : OSR.Rubi.S1_4_1.rule56.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_4_1.rule56_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule56, OSR.Rubi.S1_4_1.rule56_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule56_nondegenerate_fractional_real

theorem OSR.Rubi.S1_4_1.rule56_real : OSR.Rubi.S1_4_1.rule56.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_4_1.rule56_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule56, OSR.Rubi.S1_4_1.rule56_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule56_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_4_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule35_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "v" = v, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨k1, hi1⟩, Hg1, ⟨k2, hi2⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = -(k1 : 𝕜) + (k2 : 𝕜) + 1 / 2 := by linear_combination hi2
  obtain ⟨H6, H7⟩ := hF
  have hr1 := L.root_of_half _ _ (-k1 + k2 + 1) H6 (by push_cast; ring)
  have hz1 : a ^ (-k1 + k2) = a ^ k2
      * (a ^ k1)⁻¹ := zpow_shift₂ (m := k2) (n := k1) H2 1 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : v ^ (-k1 + k2) = v ^ k2
      * (v ^ k1)⁻¹ := zpow_shift₂ (m := k2) (n := k1) H3 1 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (a * v) ^ (-k1 + k2) = a ^ k2 * (a ^ k1)⁻¹ * (v ^ k2 * (v ^ k1)⁻¹) := by
    rw [show a * v = a * v by ring, mul_zpow, hz1, hz2]
  have hp1 := L.half_pow (v := a * v) (e := -(k1 : 𝕜) + (k2 : 𝕜) + 1 / 2) (r := I.root (a * v) 2
      * (a ^ k2 * (a ^ k1)⁻¹ * (v ^ k2 * (v ^ k1)⁻¹))) (-k1 + k2) H6
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k1 H7 (by ring)
  have hz3 : b ^ (k1 - 1) = b ^ k1
      * b⁻¹ := zpow_shift (n := k1) H4 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz4 : v ^ (k1 - 1) = v ^ k1
      * v⁻¹ := zpow_shift (n := k1) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (b * v) ^ (k1 - 1) = b ^ k1 * b⁻¹ * (v ^ k1 * v⁻¹) := by
    rw [show b * v = b * v by ring, mul_zpow, hz3, hz4]
  have hp2 := L.half_pow (v := b * v) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (b * v) 2 * (b ^ k1
      * b⁻¹ * (v ^ k1 * v⁻¹))) (k1 - 1) H7
      (by push_cast; ring) (by rw [hb2])
  have hz5 : a ^ (-k1 + k2 + 1) = a ^ k2 * (a ^ k1)⁻¹
      * a := zpow_shift₂ (m := k2) (n := k1) H2 1 (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := a) (e := -(k1 : 𝕜) + (k2 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := a ^ k2
      * (a ^ k1)⁻¹ * a) (-k1 + k2 + 1) (H2)
      (by push_cast; ring) (hz5)
  have hp4 := L.int_pow (v := b) (e := (k1 : 𝕜) - 1 / 2 + -1 * 1 * 2⁻¹) (r := b ^ k1
      * b⁻¹) (k1 - 1) (H4)
      (by push_cast; ring) (hz3)
  have hp5 := L.int_pow (v := v) (e := -(k1 : 𝕜) + (k2 : 𝕜) + 1 / 2 + ((k1 : 𝕜) - 1 / 2)) (r := v ^ k2) k2 (H3)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨hp5.1, ⟨⟨⟨hp3.1, hp4.1⟩, hr2⟩, hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H6))⟩, ?_⟩
  have hx1 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : v ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx3 : I.root (a * v) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H6))
  have hs1 := L.root_sq _ hr1
  generalize I.root (a * v) 2 = X1 at *
  generalize a ^ k2 = X2 at *
  generalize a ^ k1 = X3 at *
  generalize v ^ k2 = X4 at *
  generalize v ^ k1 = X5 at *
  generalize I.root (b * v) 2 = X6 at *
  generalize b ^ k1 = X7 at *
  have hd_hs1 : v ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : a = X1 ^ 2 / v := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  field_simp

theorem rule35_fractional_real : rule35.HoldsF .real := rule35_linear Laws.real

theorem rule35_fractional_complex : rule35.HoldsF .complex := rule35_linear Laws.complex

theorem rule37_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "v" = v, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨k1, hi1⟩, -, ⟨k2, hi2⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : m = -(k1 : 𝕜) + (k2 : 𝕜) - 1 / 2 := by linear_combination hi2
  obtain ⟨H6, H7⟩ := hF
  have hr1 := L.root_of_half _ _ (-k1 + k2) H6 (by push_cast; ring)
  have hz1 : a ^ (-k1 + k2 - 1) = a ^ k2 * (a ^ k1)⁻¹
      * a⁻¹ := zpow_shift₂ (m := k2) (n := k1) H2 1 (-1) (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz2 : v ^ (-k1 + k2 - 1) = v ^ k2 * (v ^ k1)⁻¹
      * v⁻¹ := zpow_shift₂ (m := k2) (n := k1) H3 1 (-1) (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (a * v) ^ (-k1 + k2 - 1) = a ^ k2 * (a ^ k1)⁻¹ * a⁻¹ * (v ^ k2 * (v ^ k1)⁻¹
      * v⁻¹) := by
    rw [show a * v = a * v by ring, mul_zpow, hz1, hz2]
  have hp1 := L.half_pow (v := a * v) (e := -(k1 : 𝕜) + (k2 : 𝕜) - 1 / 2) (r := I.root (a * v) 2
      * (a ^ k2 * (a ^ k1)⁻¹ * a⁻¹ * (v ^ k2 * (v ^ k1)⁻¹ * v⁻¹))) (-k1 + k2 - 1) H6
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ (k1 + 1) H7 (by push_cast; ring)
  have hb2 : (b * v) ^ k1 = b ^ k1 * v ^ k1 := by
    rw [show b * v = b * v by ring, mul_zpow]
  have hp2 := L.half_pow (v := b * v) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (b * v) 2 * (b ^ k1
      * v ^ k1)) k1 H7
      (by ring) (by rw [hb2])
  have hp3 := L.int_pow (v := a) (e := -(k1 : 𝕜) + (k2 : 𝕜) - 1 / 2 + -1 * 1 * 2⁻¹) (r := a ^ k2
      * (a ^ k1)⁻¹ * a⁻¹) (-k1 + k2 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz3 : b ^ (k1 + 1) = b ^ k1
      * b := zpow_shift (n := k1) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := b) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := b ^ k1 * b) (k1 + 1) (H4)
      (by push_cast; ring) (hz3)
  have hp5 := L.int_pow (v := v) (e := -(k1 : 𝕜) + (k2 : 𝕜) - 1 / 2 + ((k1 : 𝕜) + 1 / 2)) (r := v ^ k2) k2 (H3)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨hp5.1, ⟨⟨⟨hp3.1, hp4.1⟩, hr1⟩, hr2, (L.root_ne hr2 (L.pow.ne_zero _ _ H7))⟩, ?_⟩
  have hx1 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : v ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx3 : I.root (b * v) 2 ≠ 0 := (L.root_ne hr2 (L.pow.ne_zero _ _ H7))
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ hr2
  generalize I.root (a * v) 2 = X1 at *
  generalize a ^ k2 = X2 at *
  generalize a ^ k1 = X3 at *
  generalize v ^ k2 = X4 at *
  generalize v ^ k1 = X5 at *
  generalize I.root (b * v) 2 = X6 at *
  generalize b ^ k1 = X7 at *
  have hd_hs1 : v ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : a = X1 ^ 2 / v := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  have hd_hs2 : v ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : b = X6 ^ 2 / v := (eq_div_iff hd_hs2).2 (by linear_combination -hs2)
  field_simp

theorem rule37_fractional_real : rule37.HoldsF .real := rule37_linear Laws.real

theorem rule37_fractional_complex : rule37.HoldsF .complex := rule37_linear Laws.complex

theorem rule39_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule39, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "v" = v, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨-, -, ⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.int_pow (v := a) (e := -n + (k1 : 𝕜) + n) (r := a ^ k1) k1 (H2)
      (by ring) (rfl)
  have hb1 : (a * v) ^ k1 = a ^ k1 * v ^ k1 := by
    rw [show a * v = a * v by ring, mul_zpow]
  have hp2 := L.shift (v := a * v) (e := n) (r := (P.pow (a * v) (-n + (k1 : 𝕜)))⁻¹ * (a ^ k1
      * v ^ k1)) (-1) k1 H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := v) (e := -n + (k1 : 𝕜) + n) (r := v ^ k1) k1 (H3)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨hp3.1, ⟨⟨hp1.1, H6⟩, hp2.1,
      mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) (mul_ne_zero ((zpow_ne_zero k1 H2)) ((zpow_ne_zero k1 H3)))⟩, ?_⟩
  have hx1 : P.pow (a * v) (-n + (k1 : 𝕜)) ≠ 0 := (L.pow_ne H5)
  have hx2 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx3 : v ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  generalize P.pow (b * v) n = X1 at *
  generalize P.pow (a * v) (-n + (k1 : 𝕜)) = X2 at *
  generalize a ^ k1 = X3 at *
  generalize v ^ k1 = X4 at *
  field_simp

theorem rule39_fractional_real : rule39.HoldsF .real := rule39_linear Laws.real

theorem rule39_fractional_complex : rule39.HoldsF .complex := rule39_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 1.4.1 #57 where `c + d x ^ n` is positive. -/
def rule57_nondegenerate : CRule := {rule57 with
  id := rule57.id ++ "_nondegenerate"
  conditions := rule57.conditions ++ [.or (.int (.var "p")) (.gt (.var "d") (.int 0)),
    .or (.int (.var "p")) (.ge (.var "c") (.int 0)),
    .or (.int (.var "p")) (.or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int
        (-1))))))]}

/-- 1.4.1 #57 over `ℂ` where `c + d x ^ n` is not on the branch cut of the power. -/
def rule57_off_cut : CRule := {rule57 with
  id := rule57.id ++ "_off_cut"
  conditions := rule57.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "n") (.int 0),
    .or (.int (.var "p")) (.or (.gt (.pow (.var "d") (.int 2)) (.int 0))
      (.gt (.int 0) (.pow (.var "d") (.int 2))))]
  offCutComplex := [.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))]}

theorem rule57_off_cut_v2fractional_complex :
    CRule.HoldsFX [] rule57_off_cut .complex := by
  refine holdsFX_offCut_result_rec (by decide) (by simp [Supported])
    (fun _ _ => cutThin_of_moves (by decide)) fun E _ env hcs t hF hD => ?_
  have L := Laws.offLog E
  have c0 := (L.cond env _).1 (hcs _ (List.mem_of_getElem? (i := 0) rfl))
  have c1 := (L.cond env _).1 (hcs _ (List.mem_of_getElem? (i := 1) rfl))
  have c2 := (L.cond env _).1 (hcs _ (List.mem_of_getElem? (i := 2) rfl))
  have c4 := (L.cond env _).1 (hcs _ (List.mem_of_getElem? (i := 4) rfl))
  clear hcs
  simp only [rule57_off_cut, rule57, List.mem_singleton, forall_eq, L.read] at hF hD ⊢
  simp [Dom, val, CondVal, Expr.closed] at c0 c1 c2 c4 hF hD ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p, env "u" = u at *
  obtain ⟨⟨hn, -⟩, hp⟩ := hF
  have cut : (¬ ∃ k : ℤ, p = k) → ∀ {z : ℂ}, c + d * z ∈ Complex.slitPlane →
      e * (a + b * z) * (c + d * z)⁻¹ ∈ Complex.slitPlane → e * (a + b * z) ∈ Complex.slitPlane ∧
        (e * (a + b * z) * (c + d * z)⁻¹) ^ p =
          (e * (a + b * z)) ^ p * ((c + d * z) ^ p)⁻¹ := by
    intro hi z hz h
    have real : ∀ {z : ℂ}, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun h =>
      Complex.ext rfl (by simpa using h)
    have hq := real (z := b * d * e) (by simpa using c0.2.1)
    have hr := real (z := c + -(a * d * b⁻¹)) (by simpa using c1.2.2.1)
    have hr0 : 0 < (c + -(a * d * b⁻¹)).re := by simpa using c1.2.2.2
    have hq0 : 0 < (b * d * e).re := by simpa using c0.2.2
    have hd := real (z := d ^ 2) ((c4.resolve_left hi).elim (fun h => h.2.1) fun h => h.1)
    generalize (c + -(a * d * b⁻¹)).re = r at *
    generalize (b * d * e).re = q at *
    generalize (d ^ 2).re = m at *
    have hm : (m : ℂ) ≠ 0 := hd ▸ pow_ne_zero 2 c2
    have e1 : e * (a + b * z) = ((q / m : ℝ) : ℂ) * (c + d * z - r) := by
      rw [Complex.ofReal_div, ← hq, ← hd, ← hr]
      have := c1.1
      field_simp
      ring
    rw [e1] at h ⊢
    exact quotient_cpow (div_ne_zero hq0.ne' (by exact_mod_cast hm)) hr0 p hz h
  have key : ∀ z : ℂ, c + d * z ∈ Complex.slitPlane →
      (offLogPower E).powDefined (e * (a + b * z) * (c + d * z)⁻¹) p →
      (offLogPower E).powDefined (a * e + b * e * z) p ∧
        (offLogPower E).powDefined (c + d * z) p ∧ (offLogPower E).pow (c + d * z) p ≠ 0 ∧
        (offLogPower E).pow (e * (a + b * z) * (c + d * z)⁻¹) p =
          (offLogPower E).pow (a * e + b * e * z) p * ((offLogPower E).pow (c + d * z) p)⁻¹ := by
    intro z hz h
    have eN : a * e + b * e * z = e * (a + b * z) := by ring
    have k₁ : (offLogPower E).powDefined (c + d * z) p := .inl hz
    refine ⟨?_, k₁, L.alg.ne_zero _ _ k₁, ?_⟩ <;> rw [eN]
    · by_cases hi : ∃ k : ℤ, p = k
      · exact .inr ⟨left_ne_zero_of_mul (L.pow.ne_zero _ _ h), hi⟩
      · exact .inl (cut hi hz (h.resolve_right fun h' => hi h'.2)).1
    · by_cases hi : ∃ k : ℤ, p = k
      · obtain ⟨k, rfl⟩ := hi
        simp only [L.pow.pow_int, mul_zpow, inv_zpow]
      · exact (cut hi hz (h.resolve_right fun h' => hi h'.2)).2
  refine ⟨⟨⟨hn, ?_⟩, ⟨hn, ?_⟩, ?_⟩, fun Φ hΦ => ?_⟩
  · filter_upwards [hp, hD] with v h1 h2 using (key _ h2 h1).1
  · filter_upwards [hp, hD] with v h1 h2 using (key _ h2 h1).2.1
  · filter_upwards [hp, hD] with v h1 h2 using (key _ h2 h1).2.2.1
  · rw [(key _ hD.self_of_nhds hp.self_of_nhds).2.2.2, ← mul_assoc]
    simpa [recEnv] using hΦ

theorem rule57_nondegenerate_fractional_real : rule57_nondegenerate.HoldsF .real := by
  refine Laws.real.linear (by decide) fun env hc x hF => ?_
  simp [rule57_nondegenerate, rule57, Conds, CondVal, Doms, Dom, val, withHoles,
      Expr.closed] at hc hF ⊢
  obtain ⟨-, -, h1, h2, h3⟩ := hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p, env "u" = u at *
  obtain ⟨⟨hn, hD⟩, hp⟩ := hF
  have eN : a * e + b * e * PowerExt.real.pow x n = e * (a + b * PowerExt.real.pow x n) := by ring
  rw [eN]
  by_cases hi : ∃ k : ℤ, p = k
  · have h0 := left_ne_zero_of_mul (PowerCalc.real.ne_zero _ _ hp)
    obtain ⟨k, rfl⟩ := hi
    refine ⟨⟨⟨hn, PowerCalc.real.int_defined _ k h0⟩, ⟨hn, PowerCalc.real.int_defined _ k hD⟩, ?_⟩,
        ?_⟩
    · rw [PowerCalc.real.pow_int]
      exact zpow_ne_zero k hD
    · simp only [PowerCalc.real.pow_int, mul_zpow, inv_zpow]
      ring
  · have h1 : 0 < d := h1.resolve_left hi
    have h2 : 0 ≤ c := (h2.resolve_left hi).elim (fun h => le_of_lt h) fun h => h.ge
    have h3 := h3.resolve_left hi
    have hx : 0 < PowerExt.real.pow x n := by
      rcases hn with hx | ⟨hx, j, rfl⟩
      · exact Real.rpow_pos_of_pos hx n
      · obtain ⟨k, hk⟩ := h3.resolve_left fun h => h j rfl
        have : j = k + k := by
          have : (j : ℝ) = k + k := by linarith
          exact_mod_cast this
        rw [PowerCalc.real.pow_int]
        exact Even.zpow_pos ⟨k, this⟩ hx
    generalize PowerExt.real.pow x n = z at *
    have hD' : 0 < c + d * z := by positivity
    have hq := hp.resolve_right fun h => hi h.2
    have hN : 0 < e * (a + b * z) := (pos_iff_pos_of_mul_pos hq).2 (inv_pos.2 hD')
    refine ⟨⟨⟨hn, .inl hN⟩, ⟨hn, .inl hD'⟩, (Real.rpow_pos_of_pos hD' p).ne'⟩, ?_⟩
    simp only [RealRule.pow_eq]
    rw [Real.mul_rpow hN.le (inv_pos.2 hD').le, Real.inv_rpow hD'.le]
    ring

end

end OSR.Rubi.S1_4_1
