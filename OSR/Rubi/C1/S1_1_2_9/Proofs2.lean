module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_2.Lemmas
public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Rubi.C1.S1_1_2_8.Proofs3
public import OSR.Rubi.C1.S1_1_2_9.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_9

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

def rule26_nondegenerate : CRule := {rule26 with
  id := rule26.id++"_nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int (1))))) (.int (0)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))) (.int (0))]++[.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int 0)]}

omit [CharZero K] in
theorem r1129c26_proof (I : Interp K) : AntiderivHoldsUnder I "x" rule26_nondegenerate.conditions rule26_nondegenerate.body rule26_nondegenerate.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [rule26,rule26_nondegenerate,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [rule26,rule26_nondegenerate,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (env "c"*env "e"*(env "m"+(2*env "p")+3))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3)))) (.int 0)) (by simp [rule26_nondegenerate])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "d"*env "g"*(env "p"+1))+((-1)*env "e"*env "f"*(env "m"+(2*env "p")+3)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))) (.int (0))) (by simp [rule26,rule26_nondegenerate])).2.2
    simpa [eval] using H
  have eq1 : ((env "e"*((env "c"*(env "f"^2))+(env "a"*(env "g"^2)))*(env "m"+1))+(2*env "c"*env "f"*((env "e"*env "f")+((-1)*env "d"*env "g"))*(env "p"+1)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "g") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int (1))))) (.int (0))) (by simp [rule26,rule26_nondegenerate])).2.2
    simpa [eval,cast2] using H
  let u0 (z:K) := (env "d"+(env "e"*z))
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) rule26.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [rule26,rule26_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Lp41ShiftedPower.next (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "e") t := by
    convert (((hasDerivAt_const t (env "d":K))).add ((((hasDerivAt_const t (env "e":K))).mul ((hasDerivAt_id' t))))) using 1
    all_goals ring
  have der0 := Lp41ShiftedPower.next_deriv du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "c"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) rule26.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [rule26,rule26_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Lp41ShiftedPower.next (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((2*env "c"*t)) t := by
    convert (((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "c":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Lp41ShiftedPower.next_deriv du1 jp (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [rule26,rule26_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := ((((hasDerivAt_const t (env "g":K))).pow 2).mul (der0)).mul (der1)
    simplifyExpr [rule26,rule26_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (((2*env "c"*env "f")+(2*env "c"*env "g"*t)))*((env "d"+(env "e"*t))^jm)*((env "a"+(env "c"*(t^2)))^jp)*eq0 + (1)*((env "d"+(env "e"*t))^jm)*((env "a"+(env "c"*(t^2)))^jp)*eq1

theorem rule26_nondegenerate_real : rule26_nondegenerate.Holds .real := r1129c26_proof Interp.real

theorem rule26_nondegenerate_complex : rule26_nondegenerate.Holds .complex := r1129c26_proof Interp.complex

end

section
open OSR OSR.Calculus

def rule29_nondegenerate : CRule := {rule29 with
  id := rule29.id ++ "_nondegenerate", conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .gt (.var "p") (.int (0))] ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1129c29Nondeg_weighted :
    WeightedStep Interp.real rule29_nondegenerate.conditions rule29_nondegenerate.body rule29_nondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs rule29_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule29_nondegenerate,rule29,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at rel
  have ud := gs rule29_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule29_nondegenerate,rule29,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ud
  have ue := gs rule29_nondegenerate.conditions[3] (by exact List.getElem_mem ..)
  project [rule29_nondegenerate,rule29,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ue
  have pos := gs rule29_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rule29_nondegenerate,rule29,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at pos
  rcases hp : intValue? (env "p") with _|jp
  · project [rule29_nondegenerate,rule29,weightedEnv,Defined,eval,im,i2,Interp.real,hp] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [rule29_nondegenerate,rule29,weightedEnv,Defined,eval,im,i2,Interp.real,hp,hn] at source
  have hprev : intValue? (env "p" + -1)=some (jp-1) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hp];push_cast;ring)
  have jpPos : 0<jp := by exact_mod_cast (show (0:ℝ)<(jp:ℝ) by rwa [←(intValue?_eq _ _).1 hp])
  project [rule29_nondegenerate,rule29,weightedEnv,Defined,eval,im,i2,Interp.real,hp,hn,hprev] at source ⊢
  have fac : ((env "a")+(env "c")*z^2)=((env "d")+(env "e")*z)*((env "a")*(env "d")⁻¹+(env "c")*(env "e")⁻¹*z) := by
    simpa only [zero_mul,add_zero] using split_quadratic (env "a") 0 (env "c") (env "d") (env "e") z ud ue (by linear_combination rel)
  have val := S1_1_2_8.remove ((env "f"+env "g"*z)^jn) _ _ _ jp jpPos (by grind) fac
  have align : (env "c")*z*(env "e")⁻¹=(env "c")*(env "e")⁻¹*z := by ring
  rw [align]
  grind

theorem rule29_nondegenerate_real : rule29_nondegenerate.Holds .real := single r1129c29Nondeg_weighted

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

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

/-- RUBI 1.2.1.3 #14 when 2 c (p + 1) (2 p + 3) ≠ 0 -/
def rule36_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_3_r14_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 1))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int (-1))))
  independent := ["a", "c", "d", "e", "f", "g", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 0)]
  priority := 7210
  description := "RUBI 1.2.1.3 #14 when 2 c (p + 1) (2 p + 3) ≠ 0"
  provenance := S1.Helpers.integrationRec43_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:14" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#14"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #14** with `2 c (p + 1) (2 p + 3) ≠ 0`. -/
theorem rubi1213r14Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule36_nondegenerate.conditions rule36_nondegenerate.body rule36_nondegenerate.result := by
  intro env hc t hF
  have hW : (2 * env "c" * (env "p" + 1) * (2 * env "p" + 3)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 0)) (by simp [rule36_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "a" * env "e" * env "g" + -1 * env "c" * env "d" * env "f" * (2 * env "p" + 3) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 0)) (by simp [rule36_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule36_nondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule36_nondegenerate.body ↔
      (q < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w
    simp [rule36_nondegenerate, Defined, eval, hkp, Toolkit.toInt_two]
  have hDG : ∀ w, (q < 0 → env "a" + env "c" * w ^ 2 ≠ 0) →
      Defined I (Function.update env "x" w) rule36_nondegenerate.result := by
    intro w h
    have hW' := hW
    simp only [mul_ne_zero_iff] at hW'
    simp [rule36_nondegenerate, Defined, eval, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨fun h' => h (by omega), hW'.1, hW'.2⟩
  have ht := (hD t).1 hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w ((hD w).1 hw)
  · have hE : ∀ w, eval I (Function.update env "x" w) rule36_nondegenerate.result =
        ((env "e" * env "f" + env "d" * env "g") * (2 * env "p" + 3) + 2 * env "e" * env "g" * (env "p" + 1) * w) * (env "a" + env "c" * w ^ 2) ^ (q + 1) * (2 * env "c" * (env "p" + 1) * (2 * env "p" + 3))⁻¹ := by
      intro w
      simp [rule36_nondegenerate, eval, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rule36_nondegenerate.body =
        (env "d" + env "e" * t) * (env "f" + env "g" * t) * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [rule36_nondegenerate, eval, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rule36_nondegenerate.result) =
        fun w => ((env "e" * env "f" + env "d" * env "g") * (2 * env "p" + 3) + 2 * env "e" * env "g" * (env "p" + 1) * w) * (env "a" + env "c" * w ^ 2) ^ (q + 1) * (2 * env "c" * (env "p" + 1) * (2 * env "p" + 3))⁻¹ from funext hE]
    have hu : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hu0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hQ : HasDerivAt (fun w => env "a" + env "c" * w ^ 2) (env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).pow 2).const_mul (env "c")).const_add (env "a")
    refine (((((hasDerivAt_id' t).const_mul (2 * env "e" * env "g" * (env "p" + 1))).const_add
      ((env "e" * env "f" + env "d" * env "g") * (2 * env "p" + 3))).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hu) hQ)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "a" + env "c" * t ^ 2) ^ q = Y
    simp only [hp] at h1 hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    linear_combination (Y * ((q : 𝕜) + 1) * 2) * h1

theorem rule36_nondegenerate_real : rule36_nondegenerate.Holds .real :=
  rubi1213r14Nondeg_holds Interp.real

theorem rule36_nondegenerate_complex : rule36_nondegenerate.Holds .complex :=
  rubi1213r14Nondeg_holds Interp.complex

end

section
open Calculus

/-- RUBI 1.1.2.9, Toolkit.Statements.Helpers.integrationRecovered_source rule 36 (OSR legacy ID). -/
def rule36_source : CRule := { rule36 with
  id := "integration.source_1_1_2_9_r36"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:36"
  priority := 100641
  description := "RUBI 1.1.2.9, source rule 36 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:36"
    "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m#36" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := OSR.Rubi.S1_1_2_9.rule36.conditions ++
    [.ne (.var "e") (.int 0), .ne (.var "g") (.int 0), .ne (.var "a") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.2.9 #118 fails over `ℝ` at `f = 0`, `m = -1`, `p = -1`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule42_fractional_counterexample_real : ¬rule42.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule42 h (by simp [rule42, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" ∨ s = "p" then -1 else 1)
    (by real_defined [rule42])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule42, h0, h0.ne', pow_pos h0 2])
  real_defined [rule42] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #122: rewriting as another integral. -/
theorem rubi1129r122_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule46.conditions
      rule46.body rule46.result
      rule46.integrals := by
  intro env hcs t hF
  simp [rule46, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1, -, -, -, -, -, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb h1
  generalize P.pow (a + c * t ^ 2) p = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  field_simp

theorem rule46_fractional_real : rule46.HoldsF .real :=
  rubi1129r122_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule46_fractional_complex : rule46.HoldsF .complex :=
  rubi1129r122_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1129r116` with the conditions `c ≠ 0` and `2 p + 3 ≠ 0`. -/
def rule39_nondegenerate : CRule :=
  { rule39 with
    id := rule39.id ++ "_nondegenerate"
    conditions := [.gt (.var "p") (.int (-1))] ++ [.ne (.var "c") (.int 0), .ne
      (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.9 #116: rewriting as another integral. -/
theorem rubi1129r116Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule39_nondegenerate.conditions
      rule39_nondegenerate.body
        rule39_nondegenerate.result
      rule39_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule39_nondegenerate, rule39, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    ((((hasDerivAt_id' t).const_mul _).fun_mul (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const
    _)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 2) p = W2 at *
  generalize hz1 : a + c * t ^ 2 = z1 at *
  generalize hw1 : 2 * p + 3 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule39_nondegenerate_fractional_real : rule39_nondegenerate.HoldsF
  .real :=
  rubi1129r116Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule39_nondegenerate_fractional_complex : rule39_nondegenerate.HoldsF
  .complex :=
  rubi1129r116Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1129r117` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rule41_nondegenerate : CRule :=
  { rule41 with
    id := rule41.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.9 #117: lowering `m` by 1 and raising `p` by 1. -/
theorem rubi1129r117Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule41_nondegenerate.conditions
      rule41_nondegenerate.body
        rule41_nondegenerate.result
      rule41_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule41_nondegenerate, rule41, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule41_nondegenerate_fractional_real : rule41_nondegenerate.HoldsF
  .real :=
  rubi1129r117Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule41_nondegenerate_fractional_complex : rule41_nondegenerate.HoldsF
  .complex :=
  rubi1129r117Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1129r119` with the conditions `e ≠ 0` and `c d^2 + a e^2 ≠ 0`. -/
def rule43_nondegenerate : CRule :=
  { rule43 with
    id := rule43.id ++ "_nondegenerate"
    conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-2)) (.var "m"),
    .gt (.int 0) (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))),
    .or (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0))] ++ [.ne (.var "e") (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow
      (.var "e") (.int 2)))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.9 #119: raising `m` by 2 and lowering `p` by 1. -/
theorem rubi1129r119Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" rule43_nondegenerate.conditions
      rule43_nondegenerate.body
        rule43_nondegenerate.result
      rule43_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule43_nondegenerate, rule43, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hl1, ho2, -, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hl1 := ord2.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬m + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + (-1)) = P.pow (a + c * t ^ 2) p / (a + c * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + c * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (d + e * t) (m + 2) = W3 at *
  generalize P.pow (a + c * t ^ 2) p = W4 at *
  generalize P.pow (d + e * t) m = W5 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  generalize hw3 : m + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rule43_nondegenerate_fractional_real : rule43_nondegenerate.HoldsF
  .real :=
  rubi1129r119Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_two_lt_or_lt_neg_two

theorem rule43_nondegenerate_fractional_complex : rule43_nondegenerate.HoldsF
  .complex :=
  rubi1129r119Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_two_lt_or_lt_neg_two

end

section
open OSR OSR.Calculus

/-- `rubi1213r31` with the conditions `c ≠ 0` and `d ≠ 0`. -/
def rule34_nondegenerate : CRule :=
  { rule34 with
    id := rule34.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.or (.gt (.int (-1)) (.var "m")) (.gt (.int 0) (.var "m"))) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)),
    .or (.or (.gt (.int (-1)) (.var "m")) (.gt (.int (-1)) (.var "p"))) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)),
    .or (.or (.or (.nint (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)))) (.gt (.int 0) (.var "m"))) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)),
    .or (.or (.or (.nint (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)))) (.gt (.int (-1)) (.var "p"))) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] ++ [.ne (.var "c") (.int 0), .ne
      (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.3 #31: raising `m` by 1. -/
theorem rubi1213r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule34_nondegenerate.conditions
      rule34_nondegenerate.body
        rule34_nondegenerate.result
      rule34_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule34_nondegenerate, rule34, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, -, -, -, -, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : m + p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule34_nondegenerate_fractional_real : rule34_nondegenerate.HoldsF .real
  :=
  rubi1213r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF
  .complex :=
  rubi1213r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1129r40` with the conditions `p + 1 ≠ 0` and `c d^2 + a e^2 ≠ 0`. -/
def rule40_nondegenerate : CRule :=
  { rule40 with
    id := rule40.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g"))) (.int 0)] ++ [.ne (.app2 .add (.var "p") (.int
      1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul
      (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.9 #40: closed form. -/
theorem rubi1129r40Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule40_nondegenerate.conditions
      rule40_nondegenerate.body
        rule40_nondegenerate.result := by
  intro env hcs t hF
  simp [rule40_nondegenerate, rule40, CondF,
    DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, he2, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : c * d ^ 2 + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule40_nondegenerate_fractional_real : rule40_nondegenerate.HoldsF .real
  :=
  rubi1129r40Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule40_nondegenerate_fractional_complex : rule40_nondegenerate.HoldsF
  .complex :=
  rubi1129r40Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1129r118` with the conditions `p + 1 ≠ 0` and `c d^2 + a e^2 ≠ 0`. -/
def rule42_nondegenerate : CRule :=
  { rule42 with
    id := rule42.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)] ++ [.ne (.app2 .add (.var "p") (.int
      1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul
      (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.9 #118: raising `m` by 1. -/
theorem rubi1129r118Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule42_nondegenerate.conditions
      rule42_nondegenerate.body
        rule42_nondegenerate.result
      rule42_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule42_nondegenerate, rule42, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : c * d ^ 2 + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule42_nondegenerate_fractional_real : rule42_nondegenerate.HoldsF
  .real :=
  rubi1129r118Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule42_nondegenerate_fractional_complex : rule42_nondegenerate.HoldsF
  .complex :=
  rubi1129r118Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1129r126` with the condition `c ≠ 0`. -/
def rule50_nondegenerate : CRule :=
  { rule50 with
    id := rule50.id ++ "_nondegenerate"
    conditions := [.gt (.var "m") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p"))),
    .or (.or (.nint (.var "m")) (.ge (.int 0) (.var "m"))) (.ne (.var "f") (.int 0))] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #126: lowering `m` by 1. -/
theorem rubi1129r126Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule50_nondegenerate.conditions
      rule50_nondegenerate.body
        rule50_nondegenerate.result
      rule50_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule50_nondegenerate, rule50, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hn1, -, -, -, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : m + 2 * p + 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule50_nondegenerate_fractional_real : rule50_nondegenerate.HoldsF
  .real :=
  rubi1129r126Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule50_nondegenerate_fractional_complex : rule50_nondegenerate.HoldsF
  .complex :=
  rubi1129r126Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1129r123` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rule47_nondegenerate : CRule :=
  { rule47 with
    id := rule47.id ++ "_nondegenerate"
    conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 1),
    .or (.or (.or (.eq (.var "d") (.int 0)) (.eq (.var "m") (.int 2))) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
    .or (.or (.or (.eq (.var "d") (.int 0)) (.eq (.var "p") (.int (-3)))) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
    .or (.or (.or (.eq (.var "d") (.int 0)) (.rat (.var "a"))) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
    .or (.or (.or (.eq (.var "d") (.int 0)) (.rat (.var "c"))) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
    .or (.or (.or (.eq (.var "d") (.int 0)) (.rat (.var "d"))) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
    .or (.or (.or (.eq (.var "d") (.int 0)) (.rat (.var "e"))) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
    .or (.or (.or (.eq (.var "d") (.int 0)) (.rat (.var "f"))) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
    .or (.or (.or (.eq (.var "d") (.int 0)) (.rat (.var "g"))) (.nint (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.ge (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0))] ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.9 #123: lowering `m` by 2 and raising `p` by 1. -/
theorem rubi1129r123Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule47_nondegenerate.conditions
      rule47_nondegenerate.body
        rule47_nondegenerate.result
      rule47_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule47_nondegenerate, rule47, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hl2, -, -, -, -, -, -, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W2 at *
  generalize P.pow (d + e * t) (m + (-2)) = W3 at *
  generalize P.pow (a + c * t ^ 2) p = W4 at *
  generalize P.pow (d + e * t) m = W5 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule47_nondegenerate_fractional_real : rule47_nondegenerate.HoldsF
  .real :=
  rubi1129r123Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule47_nondegenerate_fractional_complex : rule47_nondegenerate.HoldsF
  .complex :=
  rubi1129r123Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_2_7.rule10 _root_.OSR.Rubi.S1_1_2_9.rule6 _root_.OSR.Rubi.S1_1_2_9.rule26
  _root_.OSR.Rubi.S1_1_2_9.rule29
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #26: the integral of a trinomial product that has one term. -/
theorem r1129c26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule26_nondegenerate.conditions
      rule26_nondegenerate.body
      rule26_nondegenerate.result := by
  intro env hcs t hF
  simp [rule26_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, -, ⟨hc, he⟩, hm⟩ := hcs
  obtain ⟨hL, hA⟩ := hF
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hLi := hL.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hLi, hAi⟩, Or.inl ⟨⟨hc, he⟩, hm⟩⟩, ?_⟩
  refine ((((K.hasDerivAt_affine hLi.self_of_nhds).const_mul (g ^ 2)).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one m hL0, K.pow_add_one p hA0]
  have key : g ^ 2 * ((m + 1) * e * (a + c * t ^ 2) + (p + 1) * (c * (2 * t)) * (d + e * t)) =
      c * e * (m + 2 * p + 3) * (f + g * t) ^ 2 := by
    linear_combination h2 + (2 * c * f + 2 * c * g * t) * h1
  generalize P.pow (d + e * t) m = X
  generalize P.pow (a + c * t ^ 2) p = U
  trans X * U * (g ^ 2 * ((m + 1) * e * (a + c * t ^ 2) +
      (p + 1) * (c * (2 * t)) * (d + e * t))) / (c * e * (m + 2 * p + 3))
  · generalize a + c * t ^ 2 = z at hA0 ⊢
    generalize d + e * t = w at hL0 ⊢
    generalize m + 2 * p + 3 = s at hm ⊢
    field_simp
  · rw [key]
    generalize m + 2 * p + 3 = s at hm ⊢
    field_simp

theorem rule26_nondegenerate_fractional_real : rule26_nondegenerate.HoldsF .real :=
  r1129c26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule26_nondegenerate_fractional_complex : rule26_nondegenerate.HoldsF .complex :=
  r1129c26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #29: `(a + c x^2) / (d + e x) = a / d + c x / e` when `c d^2 + a e^2 = 0`. -/
theorem r1129c29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule29_nondegenerate.conditions rule29_nondegenerate.body
      rule29_nondegenerate.result rule29_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule29_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, -, hd, he⟩ := hcs
  obtain ⟨⟨hM, hA⟩, hL⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hL0 := K.ne_of_closed_neg_one hL.self_of_nhds
  refine ⟨⟨⟨⟨Or.inl hd, Or.inl he⟩, hM⟩, hA.mono fun x h => K.defined_add_neg_one h⟩,
    fun Φ h1 => ?_⟩
  convert h1 using 1
  have key : (a * d⁻¹ + c * t * e⁻¹) * (d + e * t) = a + c * t ^ 2 := by
    field_simp
    linear_combination t * hrel
  rw [K.pow_add_neg_one p hA0]
  generalize P.pow (a + c * t ^ 2) p = U
  rw [← key] at hA0 ⊢
  have hw := left_ne_zero_of_mul hA0
  generalize a * d⁻¹ + c * t * e⁻¹ = w at *
  field_simp

theorem rule29_nondegenerate_fractional_real : rule29_nondegenerate.HoldsF .real :=
  r1129c29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule29_nondegenerate_fractional_complex : rule29_nondegenerate.HoldsF .complex :=
  r1129c29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #14: two linear factors times a power of a binomial quadratic, closed form. -/
theorem rubi1213r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule36_nondegenerate.conditions
      rule36_nondegenerate.body rule36_nondegenerate.result := by
  intro env hcs t hF
  simp [rule36_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, ⟨hc, hp⟩, hp3⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := ((hasDerivAt_next K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_binomial a c t)).mul (hasDerivAt_line ((e * f + d * g) * (2 * p + 3))
      (2 * e * g * (p + 1)) t)).const_mul (2 * c * (p + 1) * (2 * p + 3))⁻¹
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c * (p + 1) * (2 * p + 3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp) hp3)
  generalize (2 * c * (p + 1) * (2 * p + 3))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0 - 2 * k0 * (p + 1) * W * h0

theorem rule36_nondegenerate_fractional_real : rule36_nondegenerate.HoldsF .real :=
  rubi1213r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule36_nondegenerate_fractional_complex : rule36_nondegenerate.HoldsF .complex :=
  rubi1213r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule27` where the denominators of the result are not zero. -/
def rule27_nondegenerate : CRule := {rule27 with
  id := rule27.id ++ "_nondegenerate"
  conditions := rule27.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "d") (.var "g"))
      (.app2 .mul (.var "e") (.var "f"))) (.int 0)]}

theorem rule27_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27_nondegenerate.conditions rule27_nondegenerate.body
        rule27_nondegenerate.result rule27_nondegenerate.integrals := by
  refine L.reduction (derivative% rule27_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule27_nondegenerate, rule27, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  replace H8 := H8.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := f + g * x) (e := (k2 : 𝕜)) (r := (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp3 := L.half_pow (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) 2 * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 H8
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (2 : 𝕜) ^ (k1 - 1) = (2 : 𝕜) ^ k1
      * (2 : 𝕜)⁻¹ := zpow_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := 2) (e := (k1 : 𝕜) + -1 * 1) (r := (2 : 𝕜) ^ k1
      * (2 : 𝕜)⁻¹) (k1 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz1])
  have hn2 : d ≠ 0 := fun h => H3 (by
    rw [show -(c * d ^ 2) / e ^ 2 = d * (-(c * d) / e ^ 2) by (field_simp), h, zero_mul])
  have hz2 : d ^ (k1 - 2) = d ^ k1
      * (d ^ 2)⁻¹ := zpow_shift (n := k1) hn2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.int_pow (v := d) (e := (k1 : 𝕜) + -1 * 2) (r := d ^ k1 * (d ^ 2)⁻¹) (k1 - 2) (hn2)
      (by push_cast; ring) (hz2)
  have hn4 : e * f + d * g ≠ 0 := fun h => H5 (by linear_combination h)
  have hp6 := L.int_pow (v := e * f + d * g) (e := (k2 : 𝕜)) (r := (d * g + e * f) ^ k2) k2 (hn4)
      (by ring) (by
      rw [show e * f + d * g = (d * g + e * f) by ring, ])
  have hz3 : e ^ (k2 - 1) = e ^ k2
      * e⁻¹ := zpow_shift (n := k2) H1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp7 := L.int_pow (v := e) (e := (k2 : 𝕜) + -1 * 1) (r := e ^ k2 * e⁻¹) (k2 - 1) (H1)
      (by push_cast; ring) (hz3)
  have hz4 : e ^ (k2 - 2) = e ^ k2
      * (e ^ 2)⁻¹ := zpow_shift (n := k2) H1 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp8 := L.int_pow (v := e) (e := (k2 : 𝕜) + -1 * 2) (r := e ^ k2 * (e ^ 2)⁻¹) (k2 - 2) (H1)
      (by push_cast; ring) (hz4)
  have hz5 : d ^ (k1 - 1) = d ^ k1
      * d⁻¹ := zpow_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp9 := L.int_pow (v := d) (e := (k1 : 𝕜) + -1 * 1) (r := d ^ k1 * d⁻¹) (k1 - 1) (hn2)
      (by push_cast; ring) (hz5)
  have hp10 := L.int_pow (v := e) (e := (k2 : 𝕜)) (r := e ^ k2) k2 (H1)
      (by ring) (rfl)
  have hz6 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) + -1 * 1) (r := (d + e * x) ^ k1
      * (d + e * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz6)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2] at H9 ⊢
  have hn6 : -d + e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-d + e * x) * (c * (d + e
        * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hn7 : d + -1 * e * x ≠ 0 := fun h => hn6 (by linear_combination -h)
  have hn9 : c * (e ^ k2 * e⁻¹) * I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 ≠ 0 := by
    rw [show c * (e ^ k2 * e⁻¹) * I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 = (e ^ k2 * c
        * I.root (-(c * d ^ 2) / e ^ 2 + c
        * x ^ 2) 2) / (e) by (generalize e ^ k2 = X7 at *; generalize I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k2 H1)) (H4)) ((L.root_ne hr1
        (L.pow.ne_zero _ _ H8)))) (H1)
  have hn10 : c * (e ^ k2 * (e ^ 2)⁻¹) ≠ 0 := by
    rw [show c * (e ^ k2 * (e ^ 2)⁻¹) = (e ^ k2
        * c) / (e ^ 2) by (generalize e ^ k2 = X7 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero ((zpow_ne_zero k2 H1)) (H4)) (pow_ne_zero _ H1)
  refine ⟨⟨⟨⟨⟨⟨hp4.1, hp9.1⟩, hp6.1⟩, ⟨hp10.1, hp11.1⟩, hp2.1⟩, hn7⟩, hr1,
      (L.root_ne hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨⟨⟨⟨hp4.1, hp5.1⟩, hp6.1⟩, ⟨hp7.1, hr1⟩, hn9⟩,
      hp8.1, hn10⟩, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hx1 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx2 : I.root (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H8))
  have hx3 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize (d + e * x) ^ k1 = X1 at *
  generalize (f + g * x) ^ k2 = X2 at *
  generalize I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 = X3 at *
  generalize (2 : 𝕜) ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize (d * g + e * f) ^ k2 = X6 at *
  generalize e ^ k2 = X7 at *
  generalize eD1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : d + -1 * e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule27_nondegenerate_fractional_real : rule27_nondegenerate.HoldsF .real :=
    rule27_nondegenerate_reduction Laws.real

theorem rule27_nondegenerate_fractional_complex : rule27_nondegenerate.HoldsF .complex :=
    rule27_nondegenerate_reduction Laws.complex

theorem rule28_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.reduction (derivative% rule28) rfl (by decide) fun env hc x hF => ?_
  simp only [rule28, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "n" = n, env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  replace H6 := H6.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp3 := L.half_pow (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) 2 * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 H6
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (2 : 𝕜) ^ (k1 - 1) = (2 : 𝕜) ^ k1
      * (2 : 𝕜)⁻¹ := zpow_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := 2) (e := (k1 : 𝕜) + -1 * 1) (r := (2 : 𝕜) ^ k1
      * (2 : 𝕜)⁻¹) (k1 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz1])
  have hn2 : d ≠ 0 := fun h => H2 (by
    rw [show -(c * d ^ 2) / e ^ 2 = d * (-(c * d) / e ^ 2) by (field_simp), h, zero_mul])
  have hz2 : d ^ (k1 + k2 - 2) = d ^ k1 * d ^ k2
      * (d ^ 2)⁻¹ := zpow_shift₂ (m := k1) (n := k2) hn2 1 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := d) (e := (k1 : 𝕜) + (k2 : 𝕜) + -1 * 2) (r := d ^ k1 * d ^ k2
      * (d ^ 2)⁻¹) (k1 + k2 - 2) (hn2)
      (by push_cast; ring) (hz2)
  have hz3 : e ^ (k2 - 1) = e ^ k2
      * e⁻¹ := zpow_shift (n := k2) H1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.int_pow (v := e) (e := (k2 : 𝕜) + -1 * 1) (r := e ^ k2 * e⁻¹) (k2 - 1) (H1)
      (by push_cast; ring) (hz3)
  have hz4 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) + -1 * 1) (r := (d + e * x) ^ k1 * (d + e
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz4)
  have hz5 : d ^ (k1 + k2 - 1) = d ^ k1 * d ^ k2
      * d⁻¹ := zpow_shift₂ (m := k1) (n := k2) hn2 1 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := d) (e := (k1 : 𝕜) + (k2 : 𝕜) + -1 * 1) (r := d ^ k1 * d ^ k2
      * d⁻¹) (k1 + k2 - 1) (hn2)
      (by push_cast; ring) (hz5)
  have hz6 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_shift (n := k2) H1 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.int_pow (v := e) (e := -1 * (k2 : 𝕜)) (r := (e ^ k2)⁻¹) (-k2) (H1)
      (by push_cast; ring) (hz6)
  have hz7 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.int_pow (v := x) (e := -1
      * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz7)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H7 ⊢
  have hn5 : -d + e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-d + e * x) * (c * (d + e
        * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hn6 : d + -1 * e * x ≠ 0 := fun h => hn5 (by linear_combination -h)
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hn7 : (x ^ k2)⁻¹ * I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 ≠ 0 := by
    rw [show (x ^ k2)⁻¹ * I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 = (I.root (-(c
        * d ^ 2) / e ^ 2 + c * x ^ 2) 2) / ((x ^ k2))
            by (generalize I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 = X3 at *; generalize x ^ k2 = X1 at *; field_simp)]
    exact div_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H6))) ((zpow_ne_zero k2
        (L.pow.ne_zero _ _ H4)))
  have hn8 : c * (e ^ k2 * e⁻¹) * I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 ≠ 0 := by
    rw [show c * (e ^ k2 * e⁻¹) * I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 = (e ^ k2 * c
        * I.root (-(c * d ^ 2) / e ^ 2 + c
        * x ^ 2) 2) / (e) by (generalize e ^ k2 = X7 at *; generalize I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k2 H1)) (H3)) ((L.root_ne hr1
        (L.pow.ne_zero _ _ H6)))) (H1)
  refine ⟨⟨⟨⟨hp7.1, ⟨⟨hp4.1, hp8.1⟩, hp9.1⟩, hp10.1⟩, hn6⟩, ⟨hp10.1, hr1⟩, hn7⟩, ⟨⟨⟨⟨hp4.1, hp5.1⟩,
      ⟨hp6.1, hr1⟩, hn8⟩, H2⟩, fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  have hx2 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx3 : I.root (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H6))
  have hx4 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx5 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize x ^ k2 = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 = X3 at *
  generalize (2 : 𝕜) ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize d ^ k2 = X6 at *
  generalize e ^ k2 = X7 at *
  generalize eD1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : d + -1 * e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule28_fractional_real : rule28.HoldsF .real := rule28_reduction Laws.real

theorem rule28_fractional_complex : rule28.HoldsF .complex := rule28_reduction Laws.complex

theorem rule32_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.reduction (derivative% rule32) rfl (by decide) fun env hc x hF => ?_
  simp only [rule32, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "c" = c, env "p" = p at *
  obtain ⟨hq1, Ho1, Hg1, H1, H2, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : d ≠ 0 := fun h => H3 (by
    rw [show -(c * d ^ 2) / e ^ 2 = d * (-(c * d) / e ^ 2) by (field_simp), h, zero_mul])
  have hn3 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : 2 * c * d * (p + 1) ≠ 0 := by
    rw [show 2 * c * d * (p + 1) = 2 * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn2)) (hn3)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H5, hp1.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule32_fractional_real : rule32.HoldsF .real := rule32_reduction Laws.real .real

theorem rule32_fractional_complex : rule32.HoldsF .complex := rule32_reduction Laws.complex .complex

theorem rule33_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.reduction (derivative% rule33) rfl (by decide) fun env hc x hF => ?_
  simp only [rule33, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn3 : 2 * c * d * (p + 1) ≠ 0 := by
    rw [show 2 * c * d * (p + 1) = 2 * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H2)) (hn2)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H9, hp1.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule33_fractional_real : rule33.HoldsF .real := rule33_reduction Laws.real

theorem rule33_fractional_complex : rule33.HoldsF .complex := rule33_reduction Laws.complex

theorem rule35_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.reduction (derivative% rule35) rfl (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨H9, H10⟩, ⟨⟨⟨H9, hp1.1⟩, mul_ne_zero (H7) (H1)⟩, mul_ne_zero (H3) (H1)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule35_fractional_real : rule35.HoldsF .real := rule35_reduction Laws.real

theorem rule35_fractional_complex : rule35.HoldsF .complex := rule35_reduction Laws.complex

theorem rule37_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.reduction (derivative% rule37) rfl (by decide) fun env hc x hF => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨Ho1, H1, H2, H3, H4⟩ := hc
  have hp1 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * c * (p + 1) ≠ 0 := by
    rw [show 2 * c * (p + 1) = 2 * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨hp1.1, ⟨⟨hp1.1, hn2⟩, hn2⟩, ?_⟩
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule37_fractional_real : rule37.HoldsF .real := rule37_reduction Laws.real .real

theorem rule37_fractional_complex : rule37.HoldsF .complex := rule37_reduction Laws.complex .complex

theorem rule38_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.reduction (derivative% rule38) rfl (by decide) fun env hc x hF => ?_
  simp only [rule38, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "c" = c,
      env "p" = p at *
  obtain ⟨Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  have hp1 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * c * (p + 1) ≠ 0 := by
    rw [show 2 * a * c * (p + 1) = 2 * a * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)) (hn1)
  refine ⟨hp1.1, ⟨⟨⟨hp1.1, hn2⟩, hp1.1, hn2⟩, hn2⟩, ?_⟩
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule38_fractional_real : rule38.HoldsF .real := rule38_reduction Laws.real .real

theorem rule38_fractional_complex : rule38.HoldsF .complex := rule38_reduction Laws.complex .complex

theorem rule48_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.reduction (derivative% rule48) rfl (by decide) fun env hc x hF => ?_
  simp only [rule48, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "c" = c, env "p" = p at *
  obtain ⟨Ho1, Hg1, -, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * c * (p + 1) ≠ 0 := by
    rw [show 2 * a * c * (p + 1) = 2 * a * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (hn1)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H5, hp1.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule48_fractional_real : rule48.HoldsF .real := rule48_reduction Laws.real .real

theorem rule48_fractional_complex : rule48.HoldsF .complex := rule48_reduction Laws.complex .complex

/-- `rule49` where the denominators of the result are not zero. -/
def rule49_nondegenerate : CRule := {rule49 with
  id := rule49.id ++ "_nondegenerate"
  conditions := rule49.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2))
      (.var "a")) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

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
      env "c" = c, env "p" = p at *
  obtain ⟨Ho1, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H6 (by linear_combination h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show 2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2) = 2 * (a * e ^ 2 + c * d ^ 2) * a * c
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (H5)) (hn2)
  refine ⟨⟨H7, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule49_nondegenerate_fractional_real : rule49_nondegenerate.HoldsF .real :=
    rule49_nondegenerate_reduction Laws.real .real

theorem rule49_nondegenerate_fractional_complex : rule49_nondegenerate.HoldsF .complex :=
    rule49_nondegenerate_reduction Laws.complex .complex

/-- `rule51` where the denominators of the result are not zero. -/
def rule51_nondegenerate : CRule := {rule51 with
  id := rule51.id ++ "_nondegenerate"
  conditions := rule51.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2))
      (.var "a")) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

theorem rule51_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule51_nondegenerate.conditions rule51_nondegenerate.body
        rule51_nondegenerate.result rule51_nondegenerate.integrals := by
  refine L.reduction (derivative% rule51_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule51_nondegenerate, rule51, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "c" = c, env "p" = p at *
  obtain ⟨Ho1, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H6 (by linear_combination h)
  have hn3 : (m + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + a * e ^ 2) = (m + 1) * (a * e ^ 2 + c * d ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule51_nondegenerate_fractional_real : rule51_nondegenerate.HoldsF .real :=
    rule51_nondegenerate_reduction Laws.real .real

theorem rule51_nondegenerate_fractional_complex : rule51_nondegenerate.HoldsF .complex :=
    rule51_nondegenerate_reduction Laws.complex .complex

end

end OSR.Rubi.S1_1_2_9

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_9.rule26_complex : OSR.Rubi.S1_1_2_9.rule26.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_2_9.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_9.rule26, OSR.Rubi.S1_1_2_9.rule26_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_2_9.rule26_nondegenerate_complex

theorem OSR.Rubi.S1_1_2_9.rule26_fractional_complex : OSR.Rubi.S1_1_2_9.rule26.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_9.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_9.rule26, OSR.Rubi.S1_1_2_9.rule26_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_2_9.rule26_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_9.rule26_fractional_real : OSR.Rubi.S1_1_2_9.rule26.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_9.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_9.rule26, OSR.Rubi.S1_1_2_9.rule26_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_2_9.rule26_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_9.rule26_real : OSR.Rubi.S1_1_2_9.rule26.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_2_9.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_9.rule26, OSR.Rubi.S1_1_2_9.rule26_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule26])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_2_9.rule26_nondegenerate_real

theorem OSR.Rubi.S1_1_2_9.rule29_fractional_complex : OSR.Rubi.S1_1_2_9.rule29.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_9.rule29_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule29, OSR.Rubi.S1_1_2_9.rule29_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule29_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_9.rule29_fractional_real : OSR.Rubi.S1_1_2_9.rule29.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_9.rule29_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule29, OSR.Rubi.S1_1_2_9.rule29_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule29_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_9.rule29_real : OSR.Rubi.S1_1_2_9.rule29.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_2_9.rule29_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule29, OSR.Rubi.S1_1_2_9.rule29_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule29_nondegenerate_real

theorem OSR.Rubi.S1_1_2_9.rule39_fractional_complex : OSR.Rubi.S1_1_2_9.rule39.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_9.rule39_nondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_9.rule39, OSR.Rubi.S1_1_2_9.rule39_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_2_9.rule39])
      have h1 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule39])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_2_9.rule39_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_9.rule39_fractional_real : OSR.Rubi.S1_1_2_9.rule39.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_9.rule39_nondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_9.rule39, OSR.Rubi.S1_1_2_9.rule39_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_2_9.rule39])
      have h1 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule39])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_2_9.rule39_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_9.rule41_fractional_complex : OSR.Rubi.S1_1_2_9.rule41.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_9.rule41_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule41, OSR.Rubi.S1_1_2_9.rule41_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule41_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_9.rule41_fractional_real : OSR.Rubi.S1_1_2_9.rule41.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_9.rule41_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule41, OSR.Rubi.S1_1_2_9.rule41_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule41_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_9.rule47_fractional_complex : OSR.Rubi.S1_1_2_9.rule47.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_9.rule47_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule47, OSR.Rubi.S1_1_2_9.rule47_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule47_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_9.rule47_fractional_real : OSR.Rubi.S1_1_2_9.rule47.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_9.rule47_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule47, OSR.Rubi.S1_1_2_9.rule47_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule47_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_9.rule50_fractional_complex : OSR.Rubi.S1_1_2_9.rule50.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_9.rule50_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule50, OSR.Rubi.S1_1_2_9.rule50_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule50_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_9.rule50_fractional_real : OSR.Rubi.S1_1_2_9.rule50.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_9.rule50_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule50, OSR.Rubi.S1_1_2_9.rule50_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule50_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_9.rule34_fractional_complex : OSR.Rubi.S1_1_2_9.rule34.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_9.rule34_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule34, OSR.Rubi.S1_1_2_9.rule34_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule34_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_9.rule34_fractional_real : OSR.Rubi.S1_1_2_9.rule34.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_9.rule34_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule34, OSR.Rubi.S1_1_2_9.rule34_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule34_nondegenerate_fractional_real
