module

public import OSR.Toolkit.WeakerConditions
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
public import OSR.Rubi.C1.S1_1_2_8.Proofs3
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_3.Lemmas
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts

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
