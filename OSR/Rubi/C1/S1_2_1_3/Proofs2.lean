module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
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
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSR.Toolkit.WeakerConditions
public import OSR.Toolkit.IntegerPowerProducts
public import OSR.Toolkit.ExcludedPoints

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_3

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "simplifyOnly" simpArgs : tactic
macro_rules
  | `(tactic| simplifyOnly [$xs,*]) => `(tactic| simp only [$xs,*])
set_option maxHeartbeats 1000000
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def rule28_nondegenerate : CRule := {rule28 with
  id := rule28.id++"_nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (2)))) (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int (1))))) (.int (0)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))) (.int (0))]++[.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int 0)]}

omit [CharZero K] in
theorem r1213c28_proof (I : Interp K) : AntiderivHoldsUnder I "x" rule28_nondegenerate.conditions rule28_nondegenerate.body rule28_nondegenerate.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [rule28,rule28_nondegenerate,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [rule28,rule28_nondegenerate,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (env "c"*env "e"*(env "m"+(2*env "p")+3))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int 0)) (by simp [rule28_nondegenerate])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "b"*env "e"*env "g"*(env "m"+env "p"+2))+(2*env "c"*((env "d"*env "g"*(env "p"+1))+((-1)*env "e"*env "f"*(env "m"+(2*env "p")+3)))))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (2)))) (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))))) (.int (0))) (by simp [rule28,rule28_nondegenerate])).2.2
    simpa [eval] using H
  have eq1 : ((env "e"*((env "c"*(env "f"^2))+((-1)*env "b"*env "f"*env "g")+(env "a"*(env "g"^2)))*(env "m"+1))+(((2*env "c"*env "f")+((-1)*env "b"*env "g"))*((env "e"*env "f")+((-1)*env "d"*env "g"))*(env "p"+1)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int (1))))) (.int (0))) (by simp [rule28,rule28_nondegenerate])).2.2
    simpa [eval,cast2] using H
  let u0 (z:K) := (env "d"+(env "e"*z))
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) rule28.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [rule28,rule28_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Lp41ShiftedPower.next (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "e") t := by
    convert (((hasDerivAt_const t (env "d":K))).add ((((hasDerivAt_const t (env "e":K))).mul ((hasDerivAt_id' t))))) using 1
    all_goals ring
  have der0 := Lp41ShiftedPower.next_deriv du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "b"*z)+(env "c"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) rule28.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [rule28,rule28_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Lp41ShiftedPower.next (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((env "b"+(2*env "c"*t))) t := by
    convert (((((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "b":K))).mul ((hasDerivAt_id' t)))))).add ((((hasDerivAt_const t (env "c":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Lp41ShiftedPower.next_deriv du1 jp (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [rule28,rule28_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := ((((hasDerivAt_const t (env "g":K))).pow 2).mul (der0)).mul (der1)
    simplifyExpr [rule28,rule28_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (1)*((env "d"+(env "e"*t))^jm)*((env "a"+(env "b"*t)+(env "c"*(t^2)))^jp)*eq1 + ((env "f"+(env "g"*t)))*((env "d"+(env "e"*t))^jm)*((env "a"+(env "b"*t)+(env "c"*(t^2)))^jp)*eq0

theorem rule28_nondegenerate_real : rule28_nondegenerate.Holds .real := r1213c28_proof Interp.real

theorem rule28_nondegenerate_complex : rule28_nondegenerate.Holds .complex := r1213c28_proof Interp.complex

end

section
open OSR OSR.Calculus

def rule35_nondegenerate : CRule := {rule35 with
  id := rule35.id ++ "_nondegenerate", conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .gt (.var "p") (.int (0))] ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1213c35Nondeg_weighted :
    WeightedStep Interp.real rule35_nondegenerate.conditions rule35_nondegenerate.body rule35_nondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs rule35_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule35_nondegenerate,rule35,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at rel
  have ud := gs rule35_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule35_nondegenerate,rule35,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ud
  have ue := gs rule35_nondegenerate.conditions[3] (by exact List.getElem_mem ..)
  project [rule35_nondegenerate,rule35,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ue
  have pos := gs rule35_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rule35_nondegenerate,rule35,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at pos
  rcases hp : intValue? (env "p") with _|jp
  · project [rule35_nondegenerate,rule35,weightedEnv,Defined,eval,im,i2,Interp.real,hp] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [rule35_nondegenerate,rule35,weightedEnv,Defined,eval,im,i2,Interp.real,hp,hn] at source
  have hprev : intValue? (env "p" + -1)=some (jp-1) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hp];push_cast;ring)
  have jpPos : 0<jp := by exact_mod_cast (show (0:ℝ)<(jp:ℝ) by rwa [←(intValue?_eq _ _).1 hp])
  project [rule35_nondegenerate,rule35,weightedEnv,Defined,eval,im,i2,Interp.real,hp,hn,hprev] at source ⊢
  have fac : ((env "a")+(env "b")*z+(env "c")*z^2)=((env "d")+(env "e")*z)*((env "a")*(env "d")⁻¹+(env "c")*(env "e")⁻¹*z) := by
    simpa only [zero_mul,add_zero] using split_quadratic (env "a") (env "b") (env "c") (env "d") (env "e") z ud ue (by linear_combination rel)
  have val := S1_1_2_8.remove ((env "f"+env "g"*z)^jn) _ _ _ jp jpPos (by grind) fac
  have align : (env "c")*z*(env "e")⁻¹=(env "c")*(env "e")⁻¹*z := by ring
  rw [align]
  grind

theorem rule35_nondegenerate_real : rule35_nondegenerate.Holds .real := single r1213c35Nondeg_weighted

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
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1213c36_real_active : Toolkit.lp52AlgebraBounds_Active Interp.real rule36 := by
  let sample : String → ℝ := fun s => if s="m" then -1 else if s="b" then 2 else 1
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [rule36,Defined,eval,Interp.real,Cond.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [rule36,Defined,eval,Interp.real,Cond.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]; constructor <;> positivity
  · projectNum [rule36,Defined,eval,Interp.real,Cond.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]

theorem r1213c36_no_guard_repair (extra : List Cond) (env : String → ℝ) (t : ℝ)
    (gs : ∀ c ∈ rule36.conditions ++ extra,c.Holds Interp.real env)
    (src : ∀ᶠ z in 𝓝 t, Defined Interp.real (Function.update env "x" z) rule36.body) :
    ¬ ({rule36 with conditions := rule36.conditions ++ extra} : CRule).Holds .real := by
  apply not_antiderivRecHolds_integrand env t gs src
  refine ⟨rule36.integrals[0], List.getElem_mem .., ?_⟩
  have gm := gs rule36.conditions[1] (List.mem_append_left _ (List.getElem_mem ..))
  projectNum [rule36,Defined,eval,Interp.real,Cond.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none] at gm
  obtain ⟨k,hk⟩ := gm
  have half : intValue? (env "m"+1/2)=none := by rw [(intValue?_eq _ _).1 hk,Toolkit.splitInt]
  projectNum [rule36,Defined,eval,Interp.real,Cond.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,half]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule36_counterexample_real : ¬ rule36.Holds .real := by
  obtain ⟨env,gs,src,_⟩ := r1213c36_real_active
  exact r1213c36_no_guard_repair [] env 1 (by simpa using gs) src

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

def rule42_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_3_r6_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "g")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 3450
  description := "RUBI 1.2.1.3 #6"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:6" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#6"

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
theorem rule42_nondegenerate_real : rule42_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule42_nondegenerate.conditions rule42_nondegenerate.body
    rule42_nondegenerate.result rule42_nondegenerate.integrals
  intro env hc t hF
  have hr0 : ((2 * env "c") * env "f") + (((-1) * env "b") * env "g") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rule42_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule42_nondegenerate])
  have hn3_1 : env "c" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule42_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule42_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have hb1 : k < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rule42_nondegenerate])
    have h' : ((k : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkk]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hb2 : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule42_nondegenerate])
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule42_nondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule42_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule42_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, emmm1, emk1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule42_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, emk1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn3_1 hn3_2 ⊢
    tauto
  · simp only [rule42_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m - 1) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, emmm1, emk1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule42_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule42_nondegenerate.result) =
            fun w => (((env "g" * ((env "d" + (env "e" * w))) ^ (m)) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            (((2 * env "c") * (env "p" + 1)))⁻¹) +
            (((((-1) * env "e") * env "g") * env "m") * (((2 * env "c") * (env "p" + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule42_nondegenerate, eval, recEnv, Interp.real, hkm, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule42_nondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rule42_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two]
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
    refine (((((hasDerivAt_const t (env "g")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((2 * env "c") * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3_2c : ((k : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb2 (by omega)
      · subst hm0
        exact absurd hb2 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb1 (by omega)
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
        simp only [e0m]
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
        field_simp
        linear_combination (-env "a"*env "d"*Pk*Pm*((k : ℤ) : ℝ) - env "a"*env "d"*Pk*Pm -
            env "a"*env "e"*Pk*Pm*t*((k : ℤ) : ℝ) - env "a"*env "e"*Pk*Pm*t -
            env "b"*env "d"*Pk*Pm*t*((k : ℤ) : ℝ) - env "b"*env "d"*Pk*Pm*t -
            env "b"*env "e"*Pk*Pm*t^2*((k : ℤ) : ℝ) - env "b"*env "e"*Pk*Pm*t^2 -
            env "c"*env "d"*Pk*Pm*t^2*((k : ℤ) : ℝ) - env "c"*env "d"*Pk*Pm*t^2 -
            env "c"*env "e"*Pk*Pm*t^3*((k : ℤ) : ℝ) - env "c"*env "e"*Pk*Pm*t^3) * hr0

set_option maxHeartbeats 1000000 in
theorem rule42_nondegenerate_complex : rule42_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule42_nondegenerate.conditions rule42_nondegenerate.body
    rule42_nondegenerate.result rule42_nondegenerate.integrals
  intro env hc t hF
  have hr0 : ((2 * env "c") * env "f") + (((-1) * env "b") * env "g") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rule42_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule42_nondegenerate])
  have hn3_1 : env "c" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule42_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule42_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have hb1 : k < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rule42_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkk, Complex.ext_iff] at h
    have h' : ((k : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hb2 : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule42_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule42_nondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule42_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule42_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, emmm1, emk1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule42_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm, emk1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn3_1 hn3_2 ⊢
    tauto
  · simp only [rule42_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m - 1) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, emmm1, emk1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule42_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule42_nondegenerate.result) =
            fun w => (((env "g" * ((env "d" + (env "e" * w))) ^ (m)) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            (((2 * env "c") * (env "p" + 1)))⁻¹) +
            (((((-1) * env "e") * env "g") * env "m") * (((2 * env "c") * (env "p" + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule42_nondegenerate, eval, recEnv, Interp.complex, hkm, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule42_nondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rule42_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two]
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
    refine (((((hasDerivAt_const t (env "g")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((2 * env "c") * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3_2c : ((k : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb2 (by omega)
      · subst hm0
        exact absurd hb2 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb1 (by omega)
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
        simp only [e0m]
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
        field_simp
        linear_combination (-env "a"*env "d"*Pk*Pm*((k : ℤ) : ℂ) - env "a"*env "d"*Pk*Pm -
            env "a"*env "e"*Pk*Pm*t*((k : ℤ) : ℂ) - env "a"*env "e"*Pk*Pm*t -
            env "b"*env "d"*Pk*Pm*t*((k : ℤ) : ℂ) - env "b"*env "d"*Pk*Pm*t -
            env "b"*env "e"*Pk*Pm*t^2*((k : ℤ) : ℂ) - env "b"*env "e"*Pk*Pm*t^2 -
            env "c"*env "d"*Pk*Pm*t^2*((k : ℤ) : ℂ) - env "c"*env "d"*Pk*Pm*t^2 -
            env "c"*env "e"*Pk*Pm*t^3*((k : ℤ) : ℂ) - env "c"*env "e"*Pk*Pm*t^3) * hr0

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem r1213c35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule35_nondegenerate.conditions rule35_nondegenerate.body
      rule35_nondegenerate.result rule35_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule35_nondegenerate, rule35, CondF, DefinedF, evalF, recEnv, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
  obtain ⟨hrel, -, hd, he⟩ := hcs
  obtain ⟨⟨hM, hQ⟩, hL⟩ := hF
  refine ⟨⟨⟨⟨Or.inl hd, Or.inl he⟩, hM⟩, hQ.mono fun _ h => K.defined_add_neg_one h⟩,
    fun Φ h1 => ?_⟩
  have hL0 := K.ne_of_closed_neg_one hL.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have factor : (d + e * t) * (a / d + c * t / e) = a + b * t + c * t ^ 2 := by
    field_simp
    linear_combination t * hrel
  rw [K.pow_neg_one, K.pow_neg_one, K.pow_add_neg_one p hQ0] at h1
  convert h1 using 1
  rw [K.pow_neg_one]
  have hdiv : (a * d⁻¹ + c * t * e⁻¹) / (a + b * t + c * t ^ 2) = (d + e * t)⁻¹ := by
    apply (div_eq_iff hQ0).2
    rw [← factor, inv_mul_cancel_left₀ hL0, div_eq_mul_inv, div_eq_mul_inv]
  rw [show (a * d⁻¹ + c * t * e⁻¹) * P.pow (f + g * t) n *
      (P.pow (a + b * t + c * t ^ 2) p / (a + b * t + c * t ^ 2)) =
      P.pow (f + g * t) n * P.pow (a + b * t + c * t ^ 2) p *
        ((a * d⁻¹ + c * t * e⁻¹) / (a + b * t + c * t ^ 2)) by ring, hdiv]

theorem rule35_nondegenerate_fractional_real : rule35_nondegenerate.HoldsF .real :=
  r1213c35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule35_nondegenerate_fractional_complex : rule35_nondegenerate.HoldsF .complex :=
  r1213c35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
theorem r1213c28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule28_nondegenerate.conditions rule28_nondegenerate.body
      rule28_nondegenerate.result := by
  intro env hcs t hF
  simp [rule28_nondegenerate, rule28, CondF, DefinedF, evalF, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨eq0, eq1, hnz⟩ := hcs
  obtain ⟨hs, ⟨hc, he⟩, -⟩ := hnz
  obtain ⟨hL, hQ⟩ := hF
  let D := c * e * (m + 2 * p + 3)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hc he) hs
  refine ⟨⟨⟨hL.mono fun _ h => K.defined_add_one h, hQ.mono fun _ h => K.defined_add_one h⟩,
    Or.inl ⟨⟨hc, he⟩, hs⟩⟩, ?_⟩
  have h1 := K.hasDerivAt_comp (f := fun v => d + e * v) (K.defined_add_one hL.self_of_nhds)
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have h2 := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2) (K.defined_add_one hQ.self_of_nhds) (Toolkit.hasDerivAt_quadratic_of a b c t)
  rw [K.pow_neg_one]
  convert ((h1.const_mul (g ^ 2)).mul h2).mul_const D⁻¹ using 1
  simp only [add_sub_cancel_right, K.pow_add_one _ (K.ne_zero _ _ hL.self_of_nhds),
    K.pow_add_one _ (K.ne_zero _ _ hQ.self_of_nhds)]
  apply Eq.symm; apply (mul_inv_eq_iff_eq_mul₀ hD).2
  generalize P.pow (d + e * t) m = X, P.pow (a + b * t + c * t ^ 2) p = Y
  dsimp [D]
  linear_combination X * Y * eq1 + X * Y * (f + g * t) * eq0

theorem rule28_nondegenerate_fractional_real : rule28_nondegenerate.HoldsF .real :=
  r1213c28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule28_nondegenerate_fractional_complex : rule28_nondegenerate.HoldsF .complex :=
  r1213c28Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

theorem rubi1213r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule42_nondegenerate.conditions rule42_nondegenerate.body
      rule42_nondegenerate.result rule42_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule42_nondegenerate, CondF, DefinedF, evalF, recEnv, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨hrel, -, -, hc, hp⟩ := hcs
  have hn := mul_ne_zero (mul_ne_zero two_ne_zero hc) hp
  obtain ⟨hL, hQ⟩ := hF
  refine ⟨⟨hL.mono fun _ h => K.defined_add_neg_one h, hQ.mono fun _ h => K.defined_add_one h⟩,
    fun Φ h1 => ⟨⟨⟨hL, hQ.mono fun _ h => K.defined_add_one h⟩, Or.inl ⟨hc, hp⟩⟩, ?_⟩⟩
  have h2 := K.hasDerivAt_comp (f := fun v => d + e * v) hL.self_of_nhds (((hasDerivAt_id' t).const_mul e).const_add d)
  have h3 := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2) (K.defined_add_one hQ.self_of_nhds) (Toolkit.hasDerivAt_quadratic_of a b c t)
  let D := P.pow (2 * c * (p + 1)) (-1)
  change HasDerivAt (fun v => g * P.pow (d + e * v) m * P.pow (a + b * v + c * v ^ 2) (p + 1) * D
    + -(e * g * m * D * Φ "I1" v)) _ t
  have hderiv := (((h2.const_mul g).mul h3).mul_const D).add (h1.const_mul (-(e * g * m * D)))
  have hD : 2 * c * (p + 1) * D = 1 := K.mul_pow_neg_one hn
  convert hderiv using 1
  · funext v
    simp only [Pi.mul_apply, Pi.add_apply]

    ring
  simp only [sub_eq_add_neg, add_neg_cancel_right, mul_one]
  generalize P.pow (d + e * t) m = X, P.pow (d + e * t) (m + -1) = X',
    P.pow (a + b * t + c * t ^ 2) p = Y, P.pow (a + b * t + c * t ^ 2) (p + 1) = Y'
  linear_combination -(f + g * t) * X * Y * hD + (p + 1) * D * X * Y * hrel

theorem rule42_nondegenerate_fractional_real : rule42_nondegenerate.HoldsF .real :=
  rubi1213r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule42_nondegenerate_fractional_complex : rule42_nondegenerate.HoldsF .complex :=
  rubi1213r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR.Lp47AlgebraWeighted (WeightedStep weightedEnv single scaled)
open OSR.Lp49AlgebraKernels (split_quadratic sumlaw)
open OSR.Lp48AlgebraKernels (proportional)

omit [CharZero 𝕜] in
theorem rubi1213r102_step (I : Interp 𝕜) :
    WeightedStep I rule26.conditions rule26.body rule26.integrals[0].2 (.int 1) := by
  intro env _ z w source
  rcases hm : I.toInt? (env "m") with _ | jm
  · simp [rule26, weightedEnv, Defined, eval, hm] at source
  rcases hn : I.toInt? (env "n") with _ | jn
  · simp [rule26, weightedEnv, Defined, eval, hm, hn] at source
  rcases hp : I.toInt? (env "p") with _ | jp
  · simp [rule26, weightedEnv, Defined, eval, hm, hn, hp] at source
  simp [rule26, weightedEnv, Defined, eval, hm, hn, hp] at source ⊢
  have fac : env "b" * z + env "c" * z ^ 2 = z * (env "b" + env "c" * z) := by ring
  rw [fac] at source ⊢
  rw [mul_zpow]
  refine ⟨⟨⟨⟨?_, source.1.1⟩, source.1.2⟩, ?_⟩, by ring⟩
  · exact fun h => left_ne_zero_of_mul (source.2 h)
  · exact fun h => right_ne_zero_of_mul (source.2 h)

theorem rule26_real : rule26.Holds .real := single (rubi1213r102_step Interp.real)

theorem rule26_complex : rule26.Holds .complex := single (rubi1213r102_step Interp.complex)

theorem r1213c35Nondeg_complex_step :
    WeightedStep Interp.complex rule35_nondegenerate.conditions rule35_nondegenerate.body rule35_nondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℂ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℂ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs rule35_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  simp [rule35_nondegenerate, rule35, Defined, eval, i2, Interp.complex, Cond.Holds] at rel
  have ud := gs rule35_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  simp [rule35_nondegenerate, rule35, Defined, eval, Interp.complex, Cond.Holds] at ud
  have ue := gs rule35_nondegenerate.conditions[3] (by exact List.getElem_mem ..)
  simp [rule35_nondegenerate, rule35, Defined, eval, Interp.complex, Cond.Holds] at ue
  have pos := gs rule35_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  simp [rule35_nondegenerate, rule35, Defined, eval, Interp.complex, Cond.Holds] at pos
  rcases hp : intValue? (env "p") with _|jp
  · simp [rule35_nondegenerate,rule35,weightedEnv,Defined,eval,im,i2,Interp.complex,hp] at source
  rcases hn : intValue? (env "n") with _|jn
  · simp [rule35_nondegenerate,rule35,weightedEnv,Defined,eval,im,i2,Interp.complex,hp,hn] at source
  have hprev : intValue? (env "p" + -1)=some (jp-1) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hp];push_cast;ring)
  have jpPos : 0<jp := by
    rw [(intValue?_eq _ _).1 hp] at pos
    exact_mod_cast pos.2
  simp [rule35_nondegenerate,rule35,weightedEnv,Defined,eval,im,i2,Interp.complex,hp,hn,hprev] at source ⊢
  have fac : ((env "a")+(env "b")*z+(env "c")*z^2)=((env "d")+(env "e")*z)*((env "a")*(env "d")⁻¹+(env "c")*(env "e")⁻¹*z) := by
    simpa only [zero_mul,add_zero] using split_quadratic (env "a") (env "b") (env "c") (env "d") (env "e") z ud ue (by linear_combination rel)
  have val := Toolkit.cancel_positive_zpow ((env "f"+env "g"*z)^jn) _ _ _ jp jpPos (by grind) fac
  have align : (env "c")*z*(env "e")⁻¹=(env "c")*(env "e")⁻¹*z := by ring
  rw [align]
  grind

theorem rule35_nondegenerate_complex : rule35_nondegenerate.Holds .complex :=
  single r1213c35Nondeg_complex_step

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #102: the quadratic factors as `x (b + c x)`. -/
theorem rubi1213r102_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule26.conditions
      rule26.body rule26.result
      rule26.integrals := by
  intro env hcs t hF
  simp [rule26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hp, -, -, -⟩ := hcs
  obtain ⟨hDF, hQ⟩ := hF
  obtain ⟨n', rfl⟩ := eq_intCast hp
  have hfac : ∀ x : 𝕜, b * x + c * x ^ 2 = x * (b + c * x) := fun x => by ring
  have hx : ∀ᶠ x in 𝓝 t, P.powDefined x n' := hQ.mono fun x hx =>
    K.int_defined _ n' (left_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (b + c * x) n' := hQ.mono fun x hx =>
    K.int_defined _ n' (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_int, K.pow_int, K.pow_int, hfac t, mul_zpow]
  ring

theorem rule26_fractional_real : rule26.HoldsF .real :=
  rubi1213r102_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule26_fractional_complex : rule26.HoldsF .complex :=
  rubi1213r102_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule32` where the denominators of the result are not zero. -/
def rule32_nondegenerate : CRule := {rule32 with
  id := rule32.id ++ "_nondegenerate"
  conditions := rule32.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)]}

theorem rule32_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions rule32_nondegenerate.body
        rule32_nondegenerate.result rule32_nondegenerate.integrals := by
  refine L.reduction (derivative% rule32_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule32_nondegenerate, rule32, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "n" = n, env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  replace H8 := H8.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp3 := L.half_pow (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := 3
      * 2⁻¹) (r := I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2)) 1 H8
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H5 (by linear_combination h)
  have hn3 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hz1 : (-1 : 𝕜) ^ (k1 - 2) = (-1 : 𝕜) ^ k1
      * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_shift (n := k1) (by norm_num) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : (b * e - 2 * c * d) ^ (k1 - 2) = (b * e - 2 * c * d) ^ k1 * ((b * e - 2 * c
      * d) ^ 2)⁻¹ := zpow_shift (n := k1) hn2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp4 := L.int_pow (v := 2 * c * d + -1 * b * e) (e := (k1 : 𝕜) + -1
      * 2) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ * ((b * e - 2 * c * d) ^ k1 * ((b * e - 2 * c
      * d) ^ 2)⁻¹)) (k1 - 2) (hn3)
      (by push_cast; ring) (by
      rw [show 2 * c * d + -1 * b * e = (-1 : 𝕜) * (b * e - 2 * c * d) by ring, mul_zpow, hz1, hz2])
  have hn4 : b * e - c * d ≠ 0 := fun h => H2 (by
    rw [show d * (b * e - c * d) / e ^ 2 = (b * e - c * d) * (d / e ^ 2) by (field_simp), h,
        zero_mul])
  have hn5 : c * d + -1 * b * e ≠ 0 := fun h => hn4 (by linear_combination -h)
  have hp5 := L.int_pow (v := c * d + -1 * b * e) (e := (k2 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * (b
      * e - c * d) ^ k2) k2 (hn5)
      (by ring) (by
      rw [show c * d + -1 * b * e = (-1 : 𝕜) * (b * e - c * d) by ring, mul_zpow])
  have hz3 : c ^ (k1 + k2 - 1) = c ^ k1 * c ^ k2
      * c⁻¹ := zpow_shift₂ (m := k1) (n := k2) H4 1 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := c) (e := (k1 : 𝕜) + (k2 : 𝕜) + -1 * 1) (r := c ^ k1 * c ^ k2
      * c⁻¹) (k1 + k2 - 1) (H4)
      (by push_cast; ring) (hz3)
  have hz4 : e ^ (k2 - 1) = e ^ k2
      * e⁻¹ := zpow_shift (n := k2) H1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp7 := L.int_pow (v := e) (e := (k2 : 𝕜) + -1 * 1) (r := e ^ k2 * e⁻¹) (k2 - 1) (H1)
      (by push_cast; ring) (hz4)
  have hz5 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) + -1 * 1) (r := (d + e * x) ^ k1 * (d + e
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz5)
  have hz6 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ := zpow_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz7 : (b * e - 2 * c * d) ^ (k1 - 1) = (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c
      * d)⁻¹ := zpow_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp9 := L.int_pow (v := 2 * c * d + -1 * b * e) (e := (k1 : 𝕜) + -1
      * 1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * ((b * e - 2 * c * d) ^ k1 * (b * e - 2 * c
      * d)⁻¹)) (k1 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show 2 * c * d + -1 * b * e = (-1 : 𝕜) * (b * e - 2 * c * d) by ring, mul_zpow, hz6, hz7])
  have hz8 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_shift (n := k2) H1 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.int_pow (v := e) (e := -1 * (k2 : 𝕜)) (r := (e ^ k2)⁻¹) (-k2) (H1)
      (by push_cast; ring) (hz8)
  have hz9 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H6) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp11 := L.int_pow (v := x) (e := -1
      * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz9)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2] at H9 ⊢
  have hn6 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hn7 : c * d + -1 * b * e + -1 * c * e * x ≠ 0 := fun h => hn6 (by linear_combination -h)
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H6))
  have hn8 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (x ^ k2)⁻¹ ≠ 0 := by
    rw [show I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (x ^ k2)⁻¹ = (I.root (d
        * (b * e - c * d) / e ^ 2 + b * x + c
        * x ^ 2) 2) / ((x ^ k2))
            by (generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *; generalize x ^ k2 = X1 at *; field_simp)]
    exact div_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H8))) ((zpow_ne_zero k2
        (L.pow.ne_zero _ _ H6)))
  have hn9 : c ^ k1 * c ^ k2 * c⁻¹ * (e ^ k2 * e⁻¹) * I.root (d * (b * e - c * d) / e ^ 2 + b
      * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show c ^ k1 * c ^ k2 * c⁻¹ * (e ^ k2 * e⁻¹) * I.root (d * (b * e - c * d) / e ^ 2 + b
        * x + c * x ^ 2) 2 = (c ^ k1 * c ^ k2 * e ^ k2 * I.root (d * (b * e - c * d) / e ^ 2 + b
        * x + c * x ^ 2) 2) / (c
        * e) by (generalize e ^ k2 = X10 at *; generalize c ^ k2 = X9 at *; generalize c ^ k1 = X8 at *; generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H4))
        ((zpow_ne_zero k2 H4))) ((zpow_ne_zero k2 H1))) ((L.root_ne hr1 (L.pow.ne_zero _ _ H8))))
        (mul_ne_zero (H4) (H1))
  refine ⟨⟨⟨⟨⟨hp6.1, hp8.1⟩, ⟨⟨hp5.1, hp9.1⟩, hp10.1⟩, hp11.1⟩, hn7⟩, ⟨hr1, hp1.1,
      (zpow_ne_zero k2 (L.pow.ne_zero _ _ H6))⟩, hn8⟩, ⟨⟨⟨⟨hp4.1, hp5.1⟩, ⟨⟨hp6.1, hp7.1⟩, hr1⟩,
      hn9⟩, hp6.1, mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H4)) ((zpow_ne_zero k2 H4)))
          (inv_ne_zero (H4))⟩, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hx2 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx3 : c ^ k2 ≠ 0 := (zpow_ne_zero k2 H4)
  have hx4 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx5 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H8))
  have hn10 : b * e - 2 * c * d ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx6 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx7 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize x ^ k2 = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *
  generalize (-1 : 𝕜) ^ k1 = X4 at *
  generalize (b * e - 2 * c * d) ^ k1 = X5 at *
  generalize (-1 : 𝕜) ^ k2 = X6 at *
  generalize (b * e - c * d) ^ k2 = X7 at *
  generalize c ^ k1 = X8 at *
  generalize c ^ k2 = X9 at *
  generalize e ^ k2 = X10 at *
  generalize eD1 : b * e - 2 * c * d = D1 at *
  generalize eD2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : c * d + -1 * b * e + -1 * c * e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real :=
    rule32_nondegenerate_reduction Laws.real

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF .complex :=
    rule32_nondegenerate_reduction Laws.complex

/-- `rule34` where the denominators of the result are not zero. -/
def rule34_nondegenerate : CRule := {rule34 with
  id := rule34.id ++ "_nondegenerate"
  conditions := rule34.conditions ++ [.ne (.var "d") (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2))
          (.var "c")) (.var "d"))) (.int 0)]}

theorem rule34_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule34_nondegenerate.conditions rule34_nondegenerate.body
        rule34_nondegenerate.result rule34_nondegenerate.integrals := by
  refine L.reduction (derivative% rule34_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule34_nondegenerate, rule34, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "n" = n, env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, hq2, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k1 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k1 - 1) H9 (by push_cast; ring)
  have hz1 : (d + e * x) ^ (-k1 - 2) = ((d + e * x) ^ k1)⁻¹ * ((d + e
      * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz2 : (b * e - c * d + c * e * x) ^ (-k1 - 2) = ((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b
      * e - c * d + c * e * x) ^ 2)⁻¹ := zpow_shift (n := k1) hn2 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : e ^ (2 * k1 + 4) = (e ^ k1) ^ 2
      * e ^ 4 := zpow_shift (n := k1) H1 2 4 (by ring) (by simp only [zpow_ofNat])
  have hb1 : (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ^ (-k1 - 2) = ((d + e * x) ^ k1)⁻¹
      * ((d + e * x) ^ 2)⁻¹ * (((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b * e - c * d + c * e
      * x) ^ 2)⁻¹) * ((e ^ k1) ^ 2 * e ^ 4) := by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c
        * e * x) * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, ← zpow_mul e,
        show (-2 : ℤ) * (-k1 - 2) = 2 * k1 + 4 by ring, hz1, hz2, hz3]
  have hp3 := L.half_pow (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := ((-1) * 2
      * (k1 : 𝕜) - 3) / 2) (r := I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2
      * (((d + e * x) ^ k1)⁻¹ * ((d + e * x) ^ 2)⁻¹ * (((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b
      * e - c * d + c * e * x) ^ 2)⁻¹) * ((e ^ k1) ^ 2 * e ^ 4))) (-k1 - 2) H9
      (by push_cast; ring) (by rw [hb1])
  have hp4 := L.int_pow (v := -1 * d) (e := (k2 : 𝕜)) (r := (-1 : 𝕜) ^ k2
      * d ^ k2) k2 (mul_ne_zero (by norm_num) (H5))
      (by ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow])
  have hz4 : e ^ (2 * k1 - k2 + 3) = (e ^ k2)⁻¹ * (e ^ k1) ^ 2
      * e ^ 3 := zpow_shift₂ (m := k2) (n := k1) H1 (-1) 2 3 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜) + -1 * (k2 : 𝕜) + 3) (r := (e ^ k2)⁻¹
      * (e ^ k1) ^ 2 * e ^ 3) (2 * k1 - k2 + 3) (H1)
      (by push_cast; ring) (hz4)
  have hn3 : b * e - 2 * c * d ≠ 0 := fun h => H6 (by linear_combination h)
  have hn4 : -2 * c * d + b * e ≠ 0 := fun h => hn3 (by linear_combination h)
  have hz5 : (b * e - 2 * c * d) ^ (k1 + 2) = (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c
      * d) ^ 2 := zpow_shift (n := k1) hn3 1 2 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := -2 * c * d + b * e) (e := (k1 : 𝕜) + 2) (r := (b * e - 2 * c
      * d) ^ k1 * (b * e - 2 * c * d) ^ 2) (k1 + 2) (hn4)
      (by push_cast; ring) (by
      rw [show -2 * c * d + b * e = (b * e - 2 * c * d) by ring, hz5])
  have hz6 : e ^ (2 * k1 + 2) = (e ^ k1) ^ 2
      * e ^ 2 := zpow_shift (n := k1) H1 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp7 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜) + 2) (r := (e ^ k1) ^ 2 * e ^ 2) (2
      * k1 + 2) (H1)
      (by push_cast; ring) (hz6)
  have hz7 : (b * e - 2 * c * d) ^ (-k1 - 1) = ((b * e - 2 * c * d) ^ k1)⁻¹ * (b * e - 2 * c
      * d)⁻¹ := zpow_shift (n := k1) hn3 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp8 := L.int_pow (v := -2 * c * d + b * e) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((b * e - 2
      * c * d) ^ k1)⁻¹ * (b * e - 2 * c * d)⁻¹) (-k1 - 1) (hn4)
      (by push_cast; ring) (by
      rw [show -2 * c * d + b * e = (b * e - 2 * c * d) by ring, hz7])
  have hz8 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_shift (n := k2) H1 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.int_pow (v := e) (e := -1 * (k2 : 𝕜)) (r := (e ^ k2)⁻¹) (-k2) (H1)
      (by push_cast; ring) (hz8)
  have hz9 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H7) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.int_pow (v := x) (e := -1
      * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz9)
  have hn5 : -1 * c * d + b * e + c * e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz10 : (b * e - c * d + c * e * x) ^ (-k1 - 1) = ((b * e - c * d + c * e * x) ^ k1)⁻¹ * (b
      * e - c * d + c * e * x)⁻¹ := zpow_shift (n := k1) hn2 (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.int_pow (v := -1 * c * d + b * e + c * e * x) (e := -1 * (k1 : 𝕜) + -1
      * 1) (r := ((b * e - c * d + c * e * x) ^ k1)⁻¹ * (b * e - c * d + c * e
      * x)⁻¹) (-k1 - 1) (hn5)
      (by push_cast; ring) (by
      rw [show -1 * c * d + b * e + c * e * x = (b * e - c * d + c * e * x) by ring, hz10])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2]
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H7))
  have hn6 : (x ^ k2)⁻¹ * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show (x ^ k2)⁻¹ * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = (I.root (d
        * (b * e - c * d) / e ^ 2 + b * x + c
        * x ^ 2) 2) / ((x ^ k2))
            by (generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *; generalize x ^ k2 = X1 at *; field_simp)]
    exact div_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H9))) ((zpow_ne_zero k2
        (L.pow.ne_zero _ _ H7)))
  have hn7 : (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 * (d + e * x) ≠ 0 := by
    rw [show (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 * (d + e * x) = (b * e - 2 * c
        * d) ^ 2 * (b * e - 2 * c * d) ^ k1 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn3) ((zpow_ne_zero k1 hn3)))
        ((L.pow.ne_zero _ _ H8))
  refine ⟨⟨⟨⟨⟨⟨⟨hp4.1, hp8.1⟩, hp9.1⟩, hp10.1⟩, hp11.1⟩, (L.pow.ne_zero _ _ H8)⟩, ⟨hp10.1, hr1⟩,
      hn6⟩, ⟨⟨⟨⟨⟨hp4.1, hp5.1⟩, hr1⟩, hp6.1, hn7⟩, hp7.1⟩, fun _ => (L.pow.ne_zero _ _ H9)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_relation (((e ^ k1) ^ 2 * e ^ 4 * ((-1 : 𝕜) ^ k2 * (b * e - c * d + c * e
      * x) ^ k1 * d ^ k2 * b * e - (-1 : 𝕜) ^ k2 * (b * e - c * d + c * e * x) ^ k1 * d ^ k2 * c
      * d + (-1 : 𝕜) ^ k2 * (b * e - c * d + c * e * x) ^ k1 * d ^ k2 * c * e * x - (b * e - 2
      * c * d) ^ k1 * e ^ k2 * x ^ k2 * b * e + 2 * (b * e - 2 * c * d) ^ k1 * e ^ k2 * x ^ k2
      * c * d)) / ((b * e - 2 * c * d) ^ k1 * (b * e - c * d + c * e * x) ^ k1 * e ^ k2
      * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (d + e * x) ^ 2 * (b * e - 2
      * c * d) * (b * e - c * d + c * e * x) ^ 2)) hs1 ?_
  have hx2 : (b * e - 2 * c * d) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn3)
  have hx3 : (b * e - c * d + c * e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx4 : (d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx5 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx6 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H9))
  have hx7 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn8 : b * e - 2 * c * d ≠ 0 := fun h => hn3 (by linear_combination h)
  have hx8 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn9 : b * e - c * d + c * e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *
  generalize (b * e - c * d + c * e * x) ^ k1 = X4 at *
  generalize e ^ k1 = X5 at *
  generalize (-1 : 𝕜) ^ k2 = X6 at *
  generalize d ^ k2 = X7 at *
  generalize e ^ k2 = X8 at *
  generalize (b * e - 2 * c * d) ^ k1 = X9 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : b * e - 2 * c * d = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : b * e - c * d + c * e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule34_nondegenerate_fractional_real : rule34_nondegenerate.HoldsF .real :=
    rule34_nondegenerate_reduction Laws.real

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF .complex :=
    rule34_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule31` where the denominators of the result are not zero. -/
def rule31_nondegenerate : CRule := {rule31 with
  id := rule31.id ++ "_nondegenerate"
  conditions := rule31.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0), .ne (.app2 .add
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .mul
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "g"))) (.app2 .mul
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "f"))) (.int 0)]}

theorem rule31_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule31_nondegenerate.conditions rule31_nondegenerate.body
        rule31_nondegenerate.result rule31_nondegenerate.integrals := by
  refine L.reduction (derivative% rule31_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule31_nondegenerate, rule31, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H9 := H9.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := f + g * x) (e := (k2 : 𝕜)) (r := (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp3 := L.half_pow (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := 3
      * 2⁻¹) (r := I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2)) 1 H9
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H5 (by linear_combination h)
  have hn3 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hz1 : (-1 : 𝕜) ^ (k1 - 2) = (-1 : 𝕜) ^ k1
      * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_shift (n := k1) (by norm_num) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : (b * e - 2 * c * d) ^ (k1 - 2) = (b * e - 2 * c * d) ^ k1 * ((b * e - 2 * c
      * d) ^ 2)⁻¹ := zpow_shift (n := k1) hn2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp4 := L.int_pow (v := 2 * c * d + -1 * b * e) (e := (k1 : 𝕜) + -1
      * 2) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ * ((b * e - 2 * c * d) ^ k1 * ((b * e - 2 * c
      * d) ^ 2)⁻¹)) (k1 - 2) (hn3)
      (by push_cast; ring) (by
      rw [show 2 * c * d + -1 * b * e = (-1 : 𝕜) * (b * e - 2 * c * d) by ring, mul_zpow, hz1, hz2])
  have hn4 : b * e * g - c * d * g - c * e * f ≠ 0 := fun h => H6 (by linear_combination h)
  have hn5 : c * (e * f + d * g) + -1 * b * e * g ≠ 0 := fun h => hn4 (by linear_combination -h)
  have hp5 := L.int_pow (v := c * (e * f + d * g) + -1 * b * e
      * g) (e := (k2 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * (b * e * g - c * d * g - c * e * f) ^ k2) k2 (hn5)
      (by ring) (by
      rw [show c * (e * f + d * g) + -1 * b * e * g = (-1 : 𝕜) * (b * e * g - c * d * g - c * e
          * f) by ring, mul_zpow])
  have hz3 : c ^ (k1 + k2 - 1) = c ^ k1 * c ^ k2
      * c⁻¹ := zpow_shift₂ (m := k1) (n := k2) H4 1 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := c) (e := (k1 : 𝕜) + (k2 : 𝕜) + -1 * 1) (r := c ^ k1 * c ^ k2
      * c⁻¹) (k1 + k2 - 1) (H4)
      (by push_cast; ring) (hz3)
  have hz4 : e ^ (k2 - 1) = e ^ k2
      * e⁻¹ := zpow_shift (n := k2) H1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp7 := L.int_pow (v := e) (e := (k2 : 𝕜) + -1 * 1) (r := e ^ k2 * e⁻¹) (k2 - 1) (H1)
      (by push_cast; ring) (hz4)
  have hz5 : e ^ (k2 - 2) = e ^ k2
      * (e ^ 2)⁻¹ := zpow_shift (n := k2) H1 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp8 := L.int_pow (v := e) (e := (k2 : 𝕜) + -1 * 2) (r := e ^ k2 * (e ^ 2)⁻¹) (k2 - 2) (H1)
      (by push_cast; ring) (hz5)
  have hz6 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ := zpow_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz7 : (b * e - 2 * c * d) ^ (k1 - 1) = (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c
      * d)⁻¹ := zpow_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp9 := L.int_pow (v := 2 * c * d + -1 * b * e) (e := (k1 : 𝕜) + -1
      * 1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * ((b * e - 2 * c * d) ^ k1 * (b * e - 2 * c
      * d)⁻¹)) (k1 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show 2 * c * d + -1 * b * e = (-1 : 𝕜) * (b * e - 2 * c * d) by ring, mul_zpow, hz6, hz7])
  have hp10 := L.int_pow (v := e) (e := (k2 : 𝕜)) (r := e ^ k2) k2 (H1)
      (by ring) (rfl)
  have hz8 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) + -1 * 1) (r := (d + e * x) ^ k1
      * (d + e * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz8)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2] at H10 ⊢
  have hn6 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hn7 : c * d + -1 * b * e + -1 * c * e * x ≠ 0 := fun h => hn6 (by linear_combination -h)
  have hn9 : c ^ k1 * c ^ k2 * c⁻¹ * (e ^ k2 * e⁻¹) * I.root (d * (b * e - c * d) / e ^ 2 + b
      * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show c ^ k1 * c ^ k2 * c⁻¹ * (e ^ k2 * e⁻¹) * I.root (d * (b * e - c * d) / e ^ 2 + b
        * x + c * x ^ 2) 2 = (c ^ k1 * c ^ k2 * e ^ k2 * I.root (d * (b * e - c * d) / e ^ 2 + b
        * x + c * x ^ 2) 2) / (c
        * e) by (generalize e ^ k2 = X10 at *; generalize c ^ k2 = X9 at *; generalize c ^ k1 = X8 at *; generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H4))
        ((zpow_ne_zero k2 H4))) ((zpow_ne_zero k2 H1))) ((L.root_ne hr1 (L.pow.ne_zero _ _ H9))))
        (mul_ne_zero (H4) (H1))
  have hn10 : c ^ k1 * c ^ k2 * c⁻¹ * (e ^ k2 * (e ^ 2)⁻¹) ≠ 0 := by
    rw [show c ^ k1 * c ^ k2 * c⁻¹ * (e ^ k2 * (e ^ 2)⁻¹) = (c ^ k1 * c ^ k2 * e ^ k2) / (c
        * e ^ 2) by (generalize e ^ k2 = X10 at *; generalize c ^ k2 = X9 at *; generalize c ^ k1 = X8 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H4)) ((zpow_ne_zero k2 H4)))
        ((zpow_ne_zero k2 H1))) (mul_ne_zero (H4) (pow_ne_zero _ H1))
  refine ⟨⟨⟨⟨⟨hp9.1, hp5.1⟩, ⟨⟨hp6.1, hp10.1⟩, hp11.1⟩, hp2.1⟩, hn7⟩, hr1,
      (L.root_ne hr1 (L.pow.ne_zero _ _ H9))⟩, ⟨⟨⟨⟨hp4.1, hp5.1⟩, ⟨⟨hp6.1, hp7.1⟩, hr1⟩, hn9⟩,
      ⟨hp6.1, hp8.1⟩, hn10⟩, fun _ => (L.pow.ne_zero _ _ H9)⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : c ^ k2 ≠ 0 := (zpow_ne_zero k2 H4)
  have hx3 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx4 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H9))
  have hn11 : b * e - 2 * c * d ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx5 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx6 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize (d + e * x) ^ k1 = X1 at *
  generalize (f + g * x) ^ k2 = X2 at *
  generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *
  generalize (-1 : 𝕜) ^ k1 = X4 at *
  generalize (b * e - 2 * c * d) ^ k1 = X5 at *
  generalize (-1 : 𝕜) ^ k2 = X6 at *
  generalize (b * e * g - c * d * g - c * e * f) ^ k2 = X7 at *
  generalize c ^ k1 = X8 at *
  generalize c ^ k2 = X9 at *
  generalize e ^ k2 = X10 at *
  generalize eD1 : b * e - 2 * c * d = D1 at *
  generalize eD2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : c * d + -1 * b * e + -1 * c * e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule31_nondegenerate_fractional_real : rule31_nondegenerate.HoldsF .real :=
    rule31_nondegenerate_reduction Laws.real

theorem rule31_nondegenerate_fractional_complex : rule31_nondegenerate.HoldsF .complex :=
    rule31_nondegenerate_reduction Laws.complex

/-- `rule33` where the denominators of the result are not zero. -/
def rule33_nondegenerate : CRule := {rule33 with
  id := rule33.id ++ "_nondegenerate"
  conditions := rule33.conditions ++ [.ne (.var "d") (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2))
          (.var "c")) (.var "d"))) (.int 0)]}

theorem rule33_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule33_nondegenerate.conditions rule33_nondegenerate.body
        rule33_nondegenerate.result rule33_nondegenerate.integrals := by
  refine L.reduction (derivative% rule33_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule33_nondegenerate, rule33, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "n" = n, env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Hg1, hq2, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k1 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k1 - 1) H9 (by push_cast; ring)
  have hz1 : (d + e * x) ^ (-k1 - 2) = ((d + e * x) ^ k1)⁻¹ * ((d + e
      * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz2 : (b * e - c * d + c * e * x) ^ (-k1 - 2) = ((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b
      * e - c * d + c * e * x) ^ 2)⁻¹ := zpow_shift (n := k1) hn2 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : e ^ (2 * k1 + 4) = (e ^ k1) ^ 2
      * e ^ 4 := zpow_shift (n := k1) H1 2 4 (by ring) (by simp only [zpow_ofNat])
  have hb1 : (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ^ (-k1 - 2) = ((d + e * x) ^ k1)⁻¹
      * ((d + e * x) ^ 2)⁻¹ * (((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b * e - c * d + c * e
      * x) ^ 2)⁻¹) * ((e ^ k1) ^ 2 * e ^ 4) := by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c
        * e * x) * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, ← zpow_mul e,
        show (-2 : ℤ) * (-k1 - 2) = 2 * k1 + 4 by ring, hz1, hz2, hz3]
  have hp3 := L.half_pow (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := ((-1) * 2
      * (k1 : 𝕜) - 3) / 2) (r := I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2
      * (((d + e * x) ^ k1)⁻¹ * ((d + e * x) ^ 2)⁻¹ * (((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b
      * e - c * d + c * e * x) ^ 2)⁻¹) * ((e ^ k1) ^ 2 * e ^ 4))) (-k1 - 2) H9
      (by push_cast; ring) (by rw [hb1])
  have hp4 := L.int_pow (v := -1 * d) (e := (k2 : 𝕜)) (r := (-1 : 𝕜) ^ k2
      * d ^ k2) k2 (mul_ne_zero (by norm_num) (H5))
      (by ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow])
  have hz4 : e ^ (2 * k1 - k2 + 3) = (e ^ k2)⁻¹ * (e ^ k1) ^ 2
      * e ^ 3 := zpow_shift₂ (m := k2) (n := k1) H1 (-1) 2 3 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜) + -1 * (k2 : 𝕜) + 3) (r := (e ^ k2)⁻¹
      * (e ^ k1) ^ 2 * e ^ 3) (2 * k1 - k2 + 3) (H1)
      (by push_cast; ring) (hz4)
  have hn3 : b * e - 2 * c * d ≠ 0 := fun h => H6 (by linear_combination h)
  have hn4 : -2 * c * d + b * e ≠ 0 := fun h => hn3 (by linear_combination h)
  have hz5 : (b * e - 2 * c * d) ^ (k1 + 2) = (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c
      * d) ^ 2 := zpow_shift (n := k1) hn3 1 2 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := -2 * c * d + b * e) (e := (k1 : 𝕜) + 2) (r := (b * e - 2 * c
      * d) ^ k1 * (b * e - 2 * c * d) ^ 2) (k1 + 2) (hn4)
      (by push_cast; ring) (by
      rw [show -2 * c * d + b * e = (b * e - 2 * c * d) by ring, hz5])
  have hz6 : e ^ (2 * k1 - k2 + 2) = (e ^ k2)⁻¹ * (e ^ k1) ^ 2
      * e ^ 2 := zpow_shift₂ (m := k2) (n := k1) H1 (-1) 2 2 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜) + -1 * (k2 : 𝕜) + 2) (r := (e ^ k2)⁻¹
      * (e ^ k1) ^ 2 * e ^ 2) (2 * k1 - k2 + 2) (H1)
      (by push_cast; ring) (hz6)
  have hz7 : (b * e - 2 * c * d) ^ (-k1 - 1) = ((b * e - 2 * c * d) ^ k1)⁻¹ * (b * e - 2 * c
      * d)⁻¹ := zpow_shift (n := k1) hn3 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp8 := L.int_pow (v := -2 * c * d + b * e) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((b * e - 2
      * c * d) ^ k1)⁻¹ * (b * e - 2 * c * d)⁻¹) (-k1 - 1) (hn4)
      (by push_cast; ring) (by
      rw [show -2 * c * d + b * e = (b * e - 2 * c * d) by ring, hz7])
  have hp9 := L.int_pow (v := e) (e := (k2 : 𝕜)) (r := e ^ k2) k2 (H1)
      (by ring) (rfl)
  have hn5 : -1 * c * d + b * e + c * e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz8 : (b * e - c * d + c * e * x) ^ (-k1 - 1) = ((b * e - c * d + c * e * x) ^ k1)⁻¹ * (b
      * e - c * d + c * e * x)⁻¹ := zpow_shift (n := k1) hn2 (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.int_pow (v := -1 * c * d + b * e + c * e * x) (e := -1 * (k1 : 𝕜) + -1
      * 1) (r := ((b * e - c * d + c * e * x) ^ k1)⁻¹ * (b * e - c * d + c * e
      * x)⁻¹) (-k1 - 1) (hn5)
      (by push_cast; ring) (by
      rw [show -1 * c * d + b * e + c * e * x = (b * e - c * d + c * e * x) by ring, hz8])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn7 : (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 * (d + e * x) ≠ 0 := by
    rw [show (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 * (d + e * x) = (b * e - 2 * c
        * d) ^ 2 * (b * e - 2 * c * d) ^ k1 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn3) ((zpow_ne_zero k1 hn3)))
        ((L.pow.ne_zero _ _ H8))
  refine ⟨⟨⟨⟨⟨hp4.1, hp8.1⟩, ⟨hp9.1, hp1.1⟩, hp10.1⟩, (L.pow.ne_zero _ _ H8)⟩, hr1,
      (L.root_ne hr1 (L.pow.ne_zero _ _ H9))⟩, ⟨⟨⟨⟨⟨hp4.1, hp5.1⟩, hr1⟩, hp6.1, hn7⟩, hp7.1⟩,
      fun _ => (L.pow.ne_zero _ _ H9)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_relation (((e ^ k1) ^ 2 * e ^ 4 * ((-1 : 𝕜) ^ k2 * (b * e - c * d + c * e
      * x) ^ k1 * d ^ k2 * b * e - (-1 : 𝕜) ^ k2 * (b * e - c * d + c * e * x) ^ k1 * d ^ k2 * c
      * d + (-1 : 𝕜) ^ k2 * (b * e - c * d + c * e * x) ^ k1 * d ^ k2 * c * e * x - (b * e - 2
      * c * d) ^ k1 * e ^ k2 * x ^ k2 * b * e + 2 * (b * e - 2 * c * d) ^ k1 * e ^ k2 * x ^ k2
      * c * d)) / ((b * e - 2 * c * d) ^ k1 * (b * e - c * d + c * e * x) ^ k1 * e ^ k2
      * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (d + e * x) ^ 2 * (b * e - 2
      * c * d) * (b * e - c * d + c * e * x) ^ 2)) hs1 ?_
  have hx1 : (b * e - 2 * c * d) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn3)
  have hx2 : (b * e - c * d + c * e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx3 : (d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx4 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx5 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H9))
  have hx6 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn8 : b * e - 2 * c * d ≠ 0 := fun h => hn3 (by linear_combination h)
  have hx7 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn9 : b * e - c * d + c * e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *
  generalize (b * e - c * d + c * e * x) ^ k1 = X4 at *
  generalize e ^ k1 = X5 at *
  generalize (-1 : 𝕜) ^ k2 = X6 at *
  generalize d ^ k2 = X7 at *
  generalize e ^ k2 = X8 at *
  generalize (b * e - 2 * c * d) ^ k1 = X9 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : b * e - 2 * c * d = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : b * e - c * d + c * e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule33_nondegenerate_fractional_real : rule33_nondegenerate.HoldsF .real :=
    rule33_nondegenerate_reduction Laws.real

theorem rule33_nondegenerate_fractional_complex : rule33_nondegenerate.HoldsF .complex :=
    rule33_nondegenerate_reduction Laws.complex

/-- `rule38` where the denominators of the result are not zero. -/
def rule38_nondegenerate : CRule := {rule38 with
  id := rule38.id ++ "_nondegenerate"
  conditions := rule38.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)]}

theorem rule38_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule38_nondegenerate.conditions rule38_nondegenerate.body
        rule38_nondegenerate.result rule38_nondegenerate.integrals := by
  refine L.reduction (derivative% rule38_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule38_nondegenerate, rule38, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, Ho1, Hg1, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H5 (by linear_combination h)
  have hn3 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : c * (p + 1) * (2 * c * d + -1 * b * e) ≠ 0 := by
    rw [show c * (p + 1) * (2 * c * d + -1 * b * e) = (-1) * (b * e - 2 * c * d) * c
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H4)) (hn3)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H6, hp1.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn6 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : 2 * c * d + -1 * b * e = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule38_nondegenerate_fractional_real : rule38_nondegenerate.HoldsF .real :=
    rule38_nondegenerate_reduction Laws.real .real

theorem rule38_nondegenerate_fractional_complex : rule38_nondegenerate.HoldsF .complex :=
    rule38_nondegenerate_reduction Laws.complex .complex

/-- `rule39` where the denominators of the result are not zero. -/
def rule39_nondegenerate : CRule := {rule39 with
  id := rule39.id ++ "_nondegenerate"
  conditions := rule39.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)]}

theorem rule39_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule39_nondegenerate.conditions rule39_nondegenerate.body
        rule39_nondegenerate.result rule39_nondegenerate.integrals := by
  refine L.reduction (derivative% rule39_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule39_nondegenerate, rule39, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn4 : c * (p + 1) * (2 * c * d + -1 * b * e) ≠ 0 := by
    rw [show c * (p + 1) * (2 * c * d + -1 * b * e) = (-1) * (b * e - 2 * c * d) * c
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H6)) (hn3)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H9, hp1.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn6 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : 2 * c * d + -1 * b * e = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule39_nondegenerate_fractional_real : rule39_nondegenerate.HoldsF .real :=
    rule39_nondegenerate_reduction Laws.real

theorem rule39_nondegenerate_fractional_complex : rule39_nondegenerate.HoldsF .complex :=
    rule39_nondegenerate_reduction Laws.complex

/-- `rule40` where the denominators of the result are not zero. -/
def rule40_nondegenerate : CRule := {rule40 with
  id := rule40.id ++ "_nondegenerate"
  conditions := rule40.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)]}

theorem rule40_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule40_nondegenerate.conditions rule40_nondegenerate.body
        rule40_nondegenerate.result rule40_nondegenerate.integrals := by
  refine L.reduction (derivative% rule40_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule40_nondegenerate, rule40, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, -, -, -, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : (2 * c * d + -1 * b * e) * (m + p + 1) ≠ 0 := by
    rw [show (2 * c * d + -1 * b * e) * (m + p + 1) = (-1) * (b * e - 2 * c * d)
        * (m + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H1)
  have hn4 : e * (2 * c * d + -1 * b * e) * (m + p + 1) ≠ 0 := by
    rw [show e * (2 * c * d + -1 * b * e) * (m + p + 1) = (-1) * (b * e - 2 * c * d) * e
        * (m + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H2)) (H1)
  refine ⟨⟨hp4.1, H10⟩, ⟨⟨⟨H9, hp1.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : 2 * c * d + -1 * b * e = D2 at *
  generalize eD3 : m + p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule40_nondegenerate_fractional_real : rule40_nondegenerate.HoldsF .real :=
    rule40_nondegenerate_reduction Laws.real

theorem rule40_nondegenerate_fractional_complex : rule40_nondegenerate.HoldsF .complex :=
    rule40_nondegenerate_reduction Laws.complex

theorem rule41_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body rule41.result rule41.integrals := by
  refine L.reduction (derivative% rule41) rfl (by decide) fun env hc x hF => ?_
  simp only [rule41, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨H8, H9⟩, ⟨⟨⟨H8, hp1.1⟩, mul_ne_zero (H6) (H1)⟩,
      mul_ne_zero (mul_ne_zero (H6) (H2)) (H1)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule41_fractional_real : rule41.HoldsF .real := rule41_reduction Laws.real

theorem rule41_fractional_complex : rule41.HoldsF .complex := rule41_reduction Laws.complex

/-- `rule44` where the denominators of the result are not zero. -/
def rule44_nondegenerate : CRule := {rule44 with
  id := rule44.id ++ "_nondegenerate"
  conditions := rule44.conditions ++ [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "a"))
      (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]}

theorem rule44_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule44_nondegenerate.conditions rule44_nondegenerate.body
        rule44_nondegenerate.result rule44_nondegenerate.integrals := by
  refine L.reduction (derivative% rule44_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule44_nondegenerate, rule44, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨Ho1, H1, H2, H3, H4, H5⟩ := hc
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H5 (by linear_combination h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : c * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show c * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * c
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (hn2)
  refine ⟨hp1.1, ⟨⟨hp1.1, hn3⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule44_nondegenerate_fractional_real : rule44_nondegenerate.HoldsF .real :=
    rule44_nondegenerate_reduction Laws.real .real

theorem rule44_nondegenerate_fractional_complex : rule44_nondegenerate.HoldsF .complex :=
    rule44_nondegenerate_reduction Laws.complex .complex

/-- `rule47` where the denominators of the result are not zero. -/
def rule47_nondegenerate : CRule := {rule47 with
  id := rule47.id ++ "_nondegenerate"
  conditions := rule47.conditions ++ [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "a"))
      (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]}

theorem rule47_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule47_nondegenerate.conditions rule47_nondegenerate.body
        rule47_nondegenerate.result rule47_nondegenerate.integrals := by
  refine L.reduction (derivative% rule47_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule47_nondegenerate, rule47, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + -1) (r := P.pow (d + e
      * x) ((-1) * 2 * p - 3) * (d + e * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + -1 * 1) (r := P.pow (d + e
      * x) ((-1) * 2 * p - 3) * (d + e * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H6 (by linear_combination h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H7, hp1.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule47_nondegenerate_fractional_real : rule47_nondegenerate.HoldsF .real :=
    rule47_nondegenerate_reduction Laws.real .real

theorem rule47_nondegenerate_fractional_complex : rule47_nondegenerate.HoldsF .complex :=
    rule47_nondegenerate_reduction Laws.complex .complex

/-- `rule48` where the denominators of the result are not zero. -/
def rule48_nondegenerate : CRule := {rule48 with
  id := rule48.id ++ "_nondegenerate"
  conditions := rule48.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "e")
      (.int 2)) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))
      (.var "e"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0), .ne (.app2 .add
      (.var "p") (.int 1)) (.int 0)]}

theorem rule48_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule48_nondegenerate.conditions rule48_nondegenerate.body
        rule48_nondegenerate.result rule48_nondegenerate.integrals := by
  refine L.reduction (derivative% rule48_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule48_nondegenerate, rule48, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1) (r := P.pow (d + e
      * x) ((-1) * 2 * p - 3) * (d + e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1 + -1) (r := P.pow (d + e
      * x) ((-1) * 2 * p - 3)) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H7 (by linear_combination h)
  have hn2 : 2 * (p + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show 2 * (p + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = 2 * (a * e ^ 2 - b * d
        * e + c * d ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H8)
  have hn3 : 2 * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show 2 * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = 2 * (a * e ^ 2 - b * d * e + c
        * d ^ 2) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  refine ⟨⟨hp1.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule48_nondegenerate_fractional_real : rule48_nondegenerate.HoldsF .real :=
    rule48_nondegenerate_reduction Laws.real

theorem rule48_nondegenerate_fractional_complex : rule48_nondegenerate.HoldsF .complex :=
    rule48_nondegenerate_reduction Laws.complex

/-- `rule49` where the denominators of the result are not zero. -/
def rule49_nondegenerate : CRule := {rule49 with
  id := rule49.id ++ "_nondegenerate"
  conditions := rule49.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "e")
      (.int 2)) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))
      (.var "e"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

theorem rule49_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule49_nondegenerate.conditions rule49_nondegenerate.body
        rule49_nondegenerate.result rule49_nondegenerate.integrals := by
  refine L.reduction (derivative% rule49_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule49_nondegenerate, rule49, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨Hg1, Ho1, Ho2, -, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e
      * x) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : m + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H5 (by linear_combination h)
  have hn4 : e ^ 2 * (m + 1) * (m + 2) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) * (m + 2) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (m + 1)
        * (m + 2) * e ^ 2 * (a * e ^ 2 - b * d * e + c * d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn2)) (pow_ne_zero _ H1)) (hn3)
  refine ⟨⟨hp4.1, hp5.1⟩, ⟨⟨⟨hp1.1, H7⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : m + 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn7 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : m + 2 = D3 at *
  generalize eD4 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule49_nondegenerate_fractional_real : rule49_nondegenerate.HoldsF .real :=
    rule49_nondegenerate_reduction Laws.real .real

theorem rule49_nondegenerate_fractional_complex : rule49_nondegenerate.HoldsF .complex :=
    rule49_nondegenerate_reduction Laws.complex .complex

end

end OSR.Rubi.S1_2_1_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_1_3.rule28_complex : OSR.Rubi.S1_2_1_3.rule28.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_3.rule28_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_3.rule28, OSR.Rubi.S1_2_1_3.rule28_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_3.rule28_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_3.rule28_fractional_complex : OSR.Rubi.S1_2_1_3.rule28.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_3.rule28_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_3.rule28, OSR.Rubi.S1_2_1_3.rule28_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_3.rule28_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_3.rule28_fractional_real : OSR.Rubi.S1_2_1_3.rule28.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_3.rule28_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_3.rule28, OSR.Rubi.S1_2_1_3.rule28_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_3.rule28_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_3.rule28_real : OSR.Rubi.S1_2_1_3.rule28.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_3.rule28_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_3.rule28, OSR.Rubi.S1_2_1_3.rule28_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule28])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_3.rule28_nondegenerate_real

theorem OSR.Rubi.S1_2_1_3.rule35_complex : OSR.Rubi.S1_2_1_3.rule35.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_3.rule35_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_3.rule35, OSR.Rubi.S1_2_1_3.rule35_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_3.rule35_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_3.rule35_fractional_complex : OSR.Rubi.S1_2_1_3.rule35.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_3.rule35_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_3.rule35, OSR.Rubi.S1_2_1_3.rule35_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_3.rule35_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_3.rule35_fractional_real : OSR.Rubi.S1_2_1_3.rule35.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_3.rule35_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_3.rule35, OSR.Rubi.S1_2_1_3.rule35_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_3.rule35_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_3.rule35_real : OSR.Rubi.S1_2_1_3.rule35.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_3.rule35_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_3.rule35, OSR.Rubi.S1_2_1_3.rule35_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_3.rule35_nondegenerate_real

theorem OSR.Rubi.S1_2_1_3.rule42_listRule6_complex : OSR.Rubi.S1_2_1_3.rule42_listRule6.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_3.rule42_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6, OSR.Rubi.S1_2_1_3.rule42_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_3.rule42_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_3.rule42_listRule6_fractional_complex : OSR.Rubi.S1_2_1_3.rule42_listRule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_3.rule42_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6, OSR.Rubi.S1_2_1_3.rule42_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_3.rule42_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_3.rule42_listRule6_fractional_real : OSR.Rubi.S1_2_1_3.rule42_listRule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_3.rule42_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6, OSR.Rubi.S1_2_1_3.rule42_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_3.rule42_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_3.rule42_listRule6_real : OSR.Rubi.S1_2_1_3.rule42_listRule6.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_3.rule42_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6, OSR.Rubi.S1_2_1_3.rule42_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_3.rule42_listRule6])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_3.rule42_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule29_old_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule29_old.conditions rule29_old.body rule29_old.result rule29_old.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule29_old, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, rfl, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h1
  have h5 := L.pow.ne_zero _ _ h3
  have e1 : a * d + c * e * x ^ 3 = (d + e * x) * (a + b * x + c * x ^ 2) := by
    linear_combination -x * hq1 - x ^ 2 * hq2
  rw [e1]
  have p1 := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero h4 h5) rfl rfl
  rw [p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h2, p3.1⟩, by ring⟩

theorem rule29_old_fractional_real : rule29_old.HoldsF .real := rule29_old_linear NearLaws.real

theorem rule29_old_fractional_complex : rule29_old.HoldsF .complex := rule29_old_linear NearLaws.complex

end

end OSR.Rubi.S1_2_1_3

namespace OSR.Rubi.S1_2_1_3
section
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule36_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result
      rule36.integrals := by
  refine L.reduction_near (derivative% rule36) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule36,
    Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  obtain ⟨hq, ⟨k, rfl⟩, -, -, hd, he, -, -, -, hc0⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hv := L.pow.ne_zero _ _ H1
  have hf : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * x * e⁻¹) := by
    field_simp
    linear_combination (-x) * hq
  have hl : a * d⁻¹ + c * x * e⁻¹ ≠ 0 := by
    intro h
    by_cases hD : b ^ 2 - 4 * a * c = 0
    · have h1 : (c * d ^ 2 - a * e ^ 2) ^ 2 = 0 := by
        linear_combination d ^ 2 * e ^ 2 * hD + (c * d ^ 2 + a * e ^ 2 + b * d * e) * hq
      have h2 : c * d ^ 2 - a * e ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h1
      have h3 : a * e + c * x * d = 0 := by
        field_simp at h
        linear_combination h
      exact mul_ne_zero (mul_ne_zero hc0 hd) hv (by linear_combination h2 + e * h3)
    · exact E.quadratic a b c x (hN.mono fun v hv => hv.2) hD (by rw [hf, h, mul_zero])
  have hQ : a + b * x + c * x ^ 2 ≠ 0 := hf ▸ mul_ne_zero hv hl
  have hp1 := L.int_pow (v := d + e * x) (e := (k : 𝕜)) (r := (d + e * x) ^ k) k hv
    (by push_cast; ring) rfl
  have hp2 := L.int_pow (v := a * d⁻¹ + c * x * e⁻¹) (e := -1 * (k : 𝕜))
    (r := (a * d⁻¹ + c * x * e⁻¹) ^ (-k)) (-k) hl (by push_cast; ring) rfl
  have hp3 := L.half_pow (v := a + b * x + c * x ^ 2) (e := (k : 𝕜) + 1 * 2⁻¹)
    (r := I.root (a + b * x + c * x ^ 2) 2 *
      ((d + e * x) ^ k * (a * d⁻¹ + c * x * e⁻¹) ^ k)) k (L.root_pow _ _ H3 hQ)
    (by push_cast; ring) (by rw [← mul_zpow, ← hf])
  have hz : (a * d⁻¹ + c * x * e⁻¹) ^ (-k) * (a * d⁻¹ + c * x * e⁻¹) ^ k = 1 := by
    rw [← zpow_add₀ hl, neg_add_cancel, zpow_zero]
  refine ⟨by tauto, ?_⟩
  rw [hp1.2, hp2.2, hp3.2]
  linear_combination ((d + e * x) ^ k * P.pow (f + g * x) n * I.root (a + b * x + c * x ^ 2) 2) * hz

theorem rule36_fractional_real : rule36.HoldsF .real :=
  rule36_reduction Laws.real .real

theorem rule36_fractional_complex : rule36.HoldsF .complex :=
  rule36_reduction Laws.complex .complex

end

end
end OSR.Rubi.S1_2_1_3
