module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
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
public import OSR.Rubi.C1.S1_1_2_2.Stated
public import OSR.Rubi.C1.S1_1_2_5.Stated
public import OSR.Rubi.C1.S1_1_2_6.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_5

section
open OSR OSR.Calculus

def rule31_nondegenerate : CRule := {rule31 with
  id := rule31.id ++ "_nondegenerate", conditions := [.int (.var "p"), .gt (.int (0)) (.var "p"), .gt (.var "q") (.int (0))] ++ [.ne (.var "b") (.int 0)]}

def rule32_nondegenerate : CRule := {rule32 with
  id := rule32.id ++ "_nondegenerate", conditions := [.int (.var "p"), .gt (.int (0)) (.var "p"), .ge (.int (-1)) (.var "q")] ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem r1125c31Nondeg_proof  : AntiderivRecHolds Interp.real "x" rule31_nondegenerate.conditions rule31_nondegenerate.body rule31_nondegenerate.result rule31_nondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have nz : env "b" ≠ 0 := by
    have tmp := guards (rule31_nondegenerate.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [rule31_nondegenerate,rule31,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have pos : 0<env "q" := by
    have tmp := guards (rule31_nondegenerate.conditions[2]) (by exact List.getElem_mem ..)
    projectGuard [rule31_nondegenerate,rule31,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rule31_nondegenerate,rule31,Defined,eval,im,i2,i3,i4,Interp.real,hp] at hs
  have vp := (intValue?_eq _ _).1 hp
  rcases hq : intValue? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [rule31_nondegenerate,rule31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq] at hs
  have vq := (intValue?_eq _ _).1 hq
  rcases hr : intValue? (env "r") with _|jr
  · have hs := source.self_of_nhds
    esimp [rule31_nondegenerate,rule31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr] at hs
  have vr := (intValue?_eq _ _).1 hr
  have sp : intValue? (env "p"+(1:ℝ))=some (jp+(1:ℤ)) := (intValue?_eq _ _).2 (by rw [vp];push_cast;ring)
  have sq : intValue? (env "q"+(-1:ℝ))=some (jq+(-1:ℤ)) := (intValue?_eq _ _).2 (by rw [vq];push_cast;ring)
  have ppos : 0<jq := by exact_mod_cast (show (0:ℝ)<jq by rwa [←vq])
  constructor
  · intro j mem
    esimp [rule31_nondegenerate,rule31,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rule31_nondegenerate,rule31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rule31_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule31_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule31_nondegenerate,rule31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule31_nondegenerate,rule31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq,recEnv,nz]
    · have h := (h1.const_mul (((env "d")*((env "b")⁻¹)))).add (h2.const_mul (((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))*((env "b")⁻¹))))
      have hs := source.self_of_nhds
      esimp [rule31_nondegenerate,rule31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq] at hs
      convert h using 1
      · funext z
        esimp [rule31_nondegenerate,rule31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq,recEnv]
      · esimp [rule31_nondegenerate,rule31,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq]
        rw [Lp41ShiftedPower.next (env "a"+env "b"*t^2) jp (by grind)]
        rw [Toolkit.zpow_eq_zpow_add_neg_one_mul (env "c"+env "d"*t^2) jq ppos]
        generalize (env "a"+env "b"*t^2)^jp = Wp
        generalize (env "c"+env "d"*t^2)^(jq+ -1) = Wq
        generalize (env "e"+env "f"*t^2)^jr = Wr
        field_simp [nz]
        ring

theorem rule31_nondegenerate_real : rule31_nondegenerate.Holds .real := r1125c31Nondeg_proof

/-- The third weight may vary with x; neither its derivative nor constancy is required.
The two leading weights may vary as well. Wherever they denote the p and q powers,
multiplying each by its own base implements the source's exponent shifts. -/
theorem r1125c32_weighted {F : Type*} [Field F] (a b c d : F) (P Q W : F → F)
    (det : b*c-a*d ≠ 0) (x : F) :
    P x * Q x * W x =
      b / (b*c-a*d) * (P x * ((c+d*x^2)*Q x) * W x) -
      d / (b*c-a*d) * (((a+b*x^2)*P x) * Q x * W x) := by
  field_simp [det]
  ring

theorem r1125c32Nondeg_proof  : AntiderivRecHolds Interp.real "x" rule32_nondegenerate.conditions rule32_nondegenerate.body rule32_nondegenerate.result rule32_nondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have det : env "b"*env "c" + -(env "a"*env "d")≠0 := by
    have tmp := guards (rule32_nondegenerate.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [rule32_nondegenerate,rule32,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rule32_nondegenerate,rule32,Defined,eval,im,i2,i3,i4,Interp.real,hp] at hs
  have vp := (intValue?_eq _ _).1 hp
  rcases hq : intValue? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [rule32_nondegenerate,rule32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq] at hs
  have vq := (intValue?_eq _ _).1 hq
  rcases hr : intValue? (env "r") with _|jr
  · have hs := source.self_of_nhds
    esimp [rule32_nondegenerate,rule32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr] at hs
  have vr := (intValue?_eq _ _).1 hr
  have sp : intValue? (env "p"+(1:ℝ))=some (jp+(1:ℤ)) := (intValue?_eq _ _).2 (by rw [vp];push_cast;ring)
  have sq : intValue? (env "q"+(1:ℝ))=some (jq+(1:ℤ)) := (intValue?_eq _ _).2 (by rw [vq];push_cast;ring)
  constructor
  · intro j mem
    esimp [rule32_nondegenerate,rule32,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rule32_nondegenerate,rule32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rule32_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule32_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule32_nondegenerate,rule32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule32_nondegenerate,rule32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq,recEnv,det]
    · have h := (h1.const_mul (((env "b")*((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((-1):ℝ)*((env "d")*((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      esimp [rule32_nondegenerate,rule32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq] at hs
      convert h using 1
      · funext z
        esimp [rule32_nondegenerate,rule32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq,recEnv]
      · esimp [rule32_nondegenerate,rule32,Defined,eval,im,i2,i3,i4,Interp.real,hp,hq,hr,sp,sq]
        rw [Lp41ShiftedPower.next (env "a"+env "b"*t^2) jp (by grind)]
        rw [Lp41ShiftedPower.next (env "c"+env "d"*t^2) jq (by grind)]
        generalize (env "a"+env "b"*t^2)^jp = Wp
        generalize (env "c"+env "d"*t^2)^jq = Wq
        generalize (env "e"+env "f"*t^2)^jr = Wr
        generalize eqD : env "b"*env "c" + -(env "a"*env "d")=Dval at det ⊢
        field_simp [det]
        subst Dval
        ring

theorem rule32_nondegenerate_real : rule32_nondegenerate.Holds .real := r1125c32Nondeg_proof

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1125c32_failure  : ¬ AntiderivRecHolds Interp.real "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  let sample := fun s:String => if s="p" ∨ s="q" then -1 else (1:ℝ)
  let slope := fun hole:String=>eval Interp.real (Function.update sample "x" (1:ℝ)) (if hole="I1" then rule32.integrals[0].2 else rule32.integrals[1].2)
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [rule32,Defined,eval,Cond.Holds,sample,Interp.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [rule32,Defined,eval,Cond.Holds,sample,Interp.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · intro j mem
    simp [rule32] at mem
    rcases mem with rfl|rfl <;> simpa [slope,rule32] using (hasDerivAt_id (1:ℝ)).const_mul _
  · projectNum [rule32,Defined,eval,Cond.Holds,sample,Interp.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero',recEnv]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule32_counterexample_real : ¬rule32.Holds .real := r1125c32_failure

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

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_5_r29 with non-degeneracy conditions (numerically checked) -/
def rule30_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_5_r29_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "x")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int 0)]
  priority := 9505
  description := "RUBI 1.1.3.5 #29"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:29" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#29"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.TrinomialProofs Filter Topology

set_option maxHeartbeats 1500000 in
theorem rule30_nondegenerate_real : rule30_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule30_nondegenerate.conditions rule30_nondegenerate.body rule30_nondegenerate.result rule30_nondegenerate.integrals
  refine antiderivRec_open2 Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "x")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))) ((rule30_nondegenerate.integrals[0]!).2) ((rule30_nondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := readNegOne
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := readTwo
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := readNegTwo
  have h1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have h3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hpred : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by norm_num [h1]
  have hipred : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by norm_num [hm2]
  have rt (x : ℝ) : Interp.real.root x 2 = Real.sqrt x := rfl
  have rd (x : ℝ) : Interp.real.rootDefined x 2 ↔ 0 ≤ x := by
    change intValue? (2:ℝ) = some 2 ∧ 0 ≤ x ↔ _
    have h := intValue?_intCast (α := ℝ) 2
    norm_num at h
    simp [h]
  have hc := hcs (rule30_nondegenerate.conditions[0]!) (by simp [rule30_nondegenerate])
  norm_num [rule30_nondegenerate, Cond.Holds, Defined, eval, hm1, h2] at hc
  have h0 := hF.self_of_nhds
  norm_num [rule30_nondegenerate, Defined, eval, h2, hm1, rt, rd] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule30_nondegenerate, Defined, Ok, Calc.real, d, eval, Expr.varList, h2, hm1, h1, h3, hm2, hpred, hipred, rt, rd]
  all_goals try solve | grind -ring (splits := 4)
  have hC := Real.sq_sqrt (show 0 ≤ env "c" + env "d"*t^2 by assumption)
  have hE := Real.sq_sqrt (show 0 ≤ env "e" + env "f"*t^2 by assumption)
  generalize Real.sqrt (env "c"+env "d"*t^2) = u at *
  generalize Real.sqrt (env "e"+env "f"*t^2) = v at *
  field_simp [*]
  rw [show env "c" = u^2 - env "d"*t^2 by linarith only [hC],
      show env "e" = v^2 - env "f"*t^2 by linarith only [hE]]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_5_r27 with non-degeneracy conditions (numerically checked) -/
def rule28_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_5_r27_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "r", "q"]
  conditions := [.ge (.int (-1)) (.var "q"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 18011
  description := "RUBI 1.1.3.5 #27"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:27" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#27"

/-- rubi_1_1_3_5_r26 with NeQ[Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], 0] (numerically checked) -/
def rule27_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_5_r26_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 2))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "r", "q"]
  conditions := [.gt (.int (-1)) (.var "q"),
    .ne (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int 0)]
  priority := 9092
  description := "rubi_1_1_3_5_r26 with NeQ[Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:26" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#26"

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
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule28_nondegenerate_real : rule28_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule28_nondegenerate.conditions rule28_nondegenerate.body
    rule28_nondegenerate.result rule28_nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule28_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    intro h'; apply h; linear_combination h'
  rcases hkq : intValue? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkq, hkr] at h
  have hqle : env "q" ≤ -1 := by
    have h := hc (.ge (.int (-1)) (.var "q")) (by simp [rule28_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real] at h
    rcases h with h | h
    · exact h.le
    · rw [h]
  have hq : q ≤ -1 := by
    rw [(intValue?_eq _ _).1 hkq] at hqle
    exact_mod_cast hqle
  have hq0 : q < 0 := by omega
  have eq1 : intValue? (env "q" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule28_nondegenerate.body →
      env "c" + env "d" * w ^ 2 ≠ 0 ∧ (r < 0 → env "e" + env "f" * w ^ 2 ≠ 0) ∧ env "a" + env "b" *
          w ^ 2 ≠ 0 := by
    intro w h
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkq, hkr, hq0, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hkq, hkr, eq1, hq0] at h ⊢
      try tauto
  · filter_upwards with w
    simp [rule28_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hkq, hkr, eq1,
        hq0] at *
    try tauto
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule28_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule28_nondegenerate.result) = fun w => -(env "d") *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w + env "b" *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule28_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have h0 := hD t hF.self_of_nhds
    simp [rule28_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hkq, hkr, eq1, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] at h0 ⊢
    obtain ⟨hX0, -, hA0⟩ := h0
    rw [zpow_add_one₀ hX0]
    have hW' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
      intro h; apply hW; linear_combination h
    generalize (env "c" + env "d" * t ^ 2) ^ q = Q
    generalize (env "e" + env "f" * t ^ 2) ^ r = Q'
    have hW'' : -(env "d" * env "a") + env "b" * env "c" ≠ 0 := by
      intro h; apply hW; linear_combination h
    field_simp
    rw [div_eq_iff (by intro h; apply hW; linear_combination h)]
    ring

theorem rule28_nondegenerate_complex : rule28_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule28_nondegenerate.conditions rule28_nondegenerate.body
    rule28_nondegenerate.result rule28_nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule28_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    intro h'; apply h; linear_combination h'
  rcases hkq : intValue? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.complex, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.complex, hkq, hkr] at h
  have hqle : (env "q").re ≤ -1 := by
    have h := hc (.ge (.int (-1)) (.var "q")) (by simp [rule28_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    rcases h with h | h
    · exact h.2.le
    · rw [← h]; simp
  have hq : q ≤ -1 := by
    rw [(intValue?_eq _ _).1 hkq] at hqle
    have : (q : ℝ) ≤ -1 := by simpa using hqle
    exact_mod_cast this
  have hq0 : q < 0 := by omega
  have eq1 : intValue? (env "q" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule28_nondegenerate.body →
      env "c" + env "d" * w ^ 2 ≠ 0 ∧ (r < 0 → env "e" + env "f" * w ^ 2 ≠ 0) ∧ env "a" + env "b" *
          w ^ 2 ≠ 0 := by
    intro w h
    simp [rule28_nondegenerate, Defined, eval, Interp.complex, hkq, hkr, hq0, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hkq, hkr, eq1, hq0] at h ⊢
      try tauto
  · filter_upwards with w
    simp [rule28_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hkq, hkr, eq1,
        hq0] at *
    try tauto
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval Interp.complex (recEnv env (rule28_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule28_nondegenerate.result) = fun w => -(env "d") *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w + env "b" *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule28_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have h0 := hD t hF.self_of_nhds
    simp [rule28_nondegenerate, eval, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hkq, hkr, eq1,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at h0 ⊢
    obtain ⟨hX0, -, hA0⟩ := h0
    rw [zpow_add_one₀ hX0]
    have hW' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
      intro h; apply hW; linear_combination h
    generalize (env "c" + env "d" * t ^ 2) ^ q = Q
    generalize (env "e" + env "f" * t ^ 2) ^ r = Q'
    have hW'' : -(env "d" * env "a") + env "b" * env "c" ≠ 0 := by
      intro h; apply hW; linear_combination h
    field_simp
    rw [div_eq_iff (by intro h; apply hW; linear_combination h)]
    ring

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
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.5 #26** with `(b c - a d)² ≠ 0` and `q < -1`: `b² (c + d x²)² - d (a + b x²) (2 b c - a d + b d x²) = (b c - a d)²`. -/
theorem rubi1135r26Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule27_nondegenerate.conditions rule27_nondegenerate.body rule27_nondegenerate.result rule27_nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "c" + -1 * env "a" * env "d") ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int 0)) (by simp [rule27_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg_q := hc (.gt (.int (-1)) (.var "q")) (by simp [rule27_nondegenerate])
  rcases hk_q : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule27_nondegenerate, Defined, eval, hk_q] at h
  have h_q : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  rcases hk_r : I.toInt? (env "r") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule27_nondegenerate, Defined, eval, hk_q, hk_r] at h
  have h_r : env "r" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_r
  have hk1 : k < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg_q
    rw [h_q] at hg_q
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_q
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "q" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule27_nondegenerate.body →
      (k < 0 → (env "c" + env "d" * w ^ 2) ≠ 0) ∧ (l < 0 → (env "e" + env "f" * w ^ 2) ≠ 0) ∧ (env "a" + env "b" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rule27_nondegenerate, Defined, eval, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_q, hk_r, e1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hw'.2.2]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | exact absurd h (by omega) | exact hw'.1 (by omega) | exact hw'.2.1 (by omega)
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_q, hk_r, e1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hw'.2.2]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | exact absurd h (by omega) | exact hw'.1 (by omega) | exact hw'.2.1 (by omega)
  · exact Eventually.of_forall fun w => by
      simp [rule27_nondegenerate, Defined, eval, recEnv, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | exact hb0 | (intro h; apply hW; linear_combination (env "b" * env "c" + -1 * env "a" * env "d") * h)
  · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t ^ 2) ^ (k + 2) * (env "e" + env "f" * t ^ 2) ^ l * (env "a" + env "b" * t ^ 2)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, hk_q, hk_r, e1, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hΦ2' : HasDerivAt (Φ "I2") ((env "c" + env "d" * t ^ 2) ^ k * (env "e" + env "f" * t ^ 2) ^ l * (2 * env "b" * env "c" + -1 * env "a" * env "d" + env "b" * env "d" * t ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, hk_q, hk_r, e1, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hEF : eval I (Function.update env "x" t) rule27_nondegenerate.body = (env "c" + env "d" * t ^ 2) ^ k * (env "e" + env "f" * t ^ 2) ^ l * (env "a" + env "b" * t ^ 2)⁻¹ := by
      simp [rule27_nondegenerate, eval, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (recEnv env (rule27_nondegenerate.integrals.map (·.1)) Φ "x" w) rule27_nondegenerate.result) =
        fun w => env "b" ^ 2 * ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ * Φ "I1" w + -1 * env "d" * ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rule27_nondegenerate, eval, recEnv, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hC0 : (env "c" + env "d" * t ^ 2) ≠ 0 := ht.1 (by omega)
    have hZ : (env "c" + env "d" * t ^ 2) ^ (k + 2) = (env "c" + env "d" * t ^ 2) ^ k * (env "c" + env "d" * t ^ 2) ^ 2 := by
      rw [zpow_add₀ hC0]; norm_cast
    rw [hZ]
    have hA : (env "a" + env "b" * t ^ 2) * (env "a" + env "b" * t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht.2.2
    have hu : (env "b" * env "c" + -1 * env "a" * env "d") ^ 2 * ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hW
    generalize (env "c" + env "d" * t ^ 2) ^ k = Z
    generalize (env "e" + env "f" * t ^ 2) ^ l = Y
    generalize (env "a" + env "b" * t ^ 2)⁻¹ = Ai at hA ⊢
    generalize ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ = u at hu ⊢
    linear_combination (Z * Y) * (Ai * hu + (env "d" * u * (2 * env "b" * env "c" + -1 * env "a" * env "d" + env "b" * env "d" * t ^ 2)) * hA)

theorem rule27_nondegenerate_real : rule27_nondegenerate.Holds .real :=
  rubi1135r26Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule27_nondegenerate_complex : rule27_nondegenerate.Holds .complex :=
  rubi1135r26Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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
/-- 1.1.2.5 #39: rewriting as the same integral. -/
theorem rubi1125r39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule40.conditions
      rule40.body rule40.result
      rule40.integrals := by
  intro env _ t hF
  simp [rule40, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two] at *
  tauto

theorem rule40_fractional_real : rule40.HoldsF .real :=
  rubi1125r39_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule40_fractional_complex : rule40.HoldsF .complex :=
  rubi1125r39_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.raiseRule _root_.OSR.Rubi.S1_1_2_2.rule2 _root_.OSR.Rubi.S1_1_2_2.rule3
  _root_.OSR.Toolkit.lp55QuadraticRules_affine _root_.OSR.Rubi.S1_1_2_5.rule10 _root_.OSR.Rubi.S1_1_2_5.rule31 _root_.OSR.Rubi.S1_1_2_5.rule32
  _root_.OSR.Rubi.S1_1_2_6.rule7 _root_.OSR.Rubi.S1_1_2_6.rule13 _root_.OSR.Rubi.S1_1_2_6.rule14
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.5 #31: raising the exponent of `a + b x^2` and lowering that of `c + d x^2`. -/
theorem r1125c31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule31_nondegenerate.conditions rule31_nondegenerate.body
      rule31_nondegenerate.result rule31_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule31_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hb⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨⟨hAi, hCi⟩, hE⟩, ⟨hA, hCi⟩, hE⟩, fun Φ h1 h2 => ⟨Or.inl hb, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one p hA0, K.pow_add_neg_one q hC0]
  field_simp
  ring

theorem rule31_nondegenerate_fractional_real : rule31_nondegenerate.HoldsF .real :=
  r1125c31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule31_nondegenerate_fractional_complex : rule31_nondegenerate.HoldsF .complex :=
  r1125c31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.5 #32: raising one of the first two exponents. -/
theorem r1125c32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions rule32_nondegenerate.body
      rule32_nondegenerate.result rule32_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule32_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hb⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hA, hCi⟩, hE⟩, ⟨hAi, hC⟩, hE⟩, fun Φ h1 h2 => ⟨Or.inl hb, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize hs : b * c + -(a * d) = s at *
  field_simp
  rw [← hs]
  ring

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real :=
  r1125c32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF .complex :=
  r1125c32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.ratio _root_.OSR.Toolkit.Statements.offset _root_.OSR.Toolkit.Statements.combine
  _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.monomial _root_.OSR.Toolkit.Statements.factor _root_.OSR.Toolkit.Statements.triple
  _root_.OSR.Toolkit.Statements.binomialSplit_rest _root_.OSR.Toolkit.Statements.binomialTransfer_pair _root_.OSR.Toolkit.Statements.body _root_.OSR.Toolkit.Statements.parts
  _root_.OSR.Toolkit.Statements.multiplier _root_.OSR.Toolkit.Statements.merged _root_.OSR.Toolkit.Statements.remaining _root_.OSR.Toolkit.Statements.binomialMerge_scalar
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem real_root (u : ℝ) (hu : Interp.real.rootDefined u 2)
    (h0 : Interp.real.root u 2 ≠ 0) : Interp.real.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => Interp.real.root w 2) (1 / (2 * Interp.real.root u 2)) u := by
  simp only [Interp.real] at hu h0 ⊢
  exact ⟨Real.sq_sqrt hu.2, Real.hasDerivAt_sqrt fun h => h0 (by simp [h])⟩

theorem complex_root (u : ℂ) (hu : Interp.complex.rootDefined u 2)
    (h0 : Interp.complex.root u 2 ≠ 0) : Interp.complex.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => Interp.complex.root w 2) (1 / (2 * Interp.complex.root u 2)) u := by
  simp only [Interp.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, FnC.sqrt])
  exact ⟨Complex.cpow_ofNat_inv_pow _ 2,
    (SymDeriv.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id u) hs).hasDerivAt⟩

omit [CharZero 𝕜] in
/-- #26: two division steps, raising the exponent of `c + d x^2`. -/
theorem rubi1135r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule27_nondegenerate.conditions
      rule27_nondegenerate.body
      rule27_nondegenerate.result rule27_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule27_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hD⟩ := hcs
  have hr : b * c + -(a * d) ≠ 0 := fun h => hD (by simp [h])
  obtain ⟨⟨hC, hE⟩, hA⟩ := hF
  have hA0 := K.ne_of_closed_neg_one hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (2) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b ^ 2 * ((b * c + -(a * d)) ^ 2)⁻¹)).add
    (h2.const_mul (-(d * ((b * c + -(a * d)) ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (2) hC0 (show q + 2 = q + ((2 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t ^ 2) q = U, P.pow (e + f * t ^ 2) r = V
  simp only [zpow_ofNat]
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC]
  rw [← hs]
  ring

theorem rule27_nondegenerate_fractional_real : rule27_nondegenerate.HoldsF .real :=
  rubi1135r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule27_nondegenerate_fractional_complex : rule27_nondegenerate.HoldsF .complex :=
  rubi1135r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #27: one division step, raising the exponent of `c + d x^2`. -/
theorem rubi1135r27Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule28_nondegenerate.conditions
      rule28_nondegenerate.body
      rule28_nondegenerate.result rule28_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule28_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hr⟩ := hcs
  obtain ⟨⟨hC, hE⟩, hA⟩ := hF
  have hA0 := K.ne_of_closed_neg_one hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (-(d * (b * c + -(a * d))⁻¹))).add
    (h2.const_mul (b * (b * c + -(a * d))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (1) hC0 (show q + 1 = q + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t ^ 2) q = U, P.pow (e + f * t ^ 2) r = V
  simp only [zpow_ofNat]
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC]
  rw [← hs]
  ring

theorem rule28_nondegenerate_fractional_real : rule28_nondegenerate.HoldsF .real :=
  rubi1135r27Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule28_nondegenerate_fractional_complex : rule28_nondegenerate.HoldsF .complex :=
  rubi1135r27Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #29: raising the exponent of `a + b x^2` next to two square roots. -/
theorem rubi1135r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions
      rule30_nondegenerate.body
      rule30_nondegenerate.result rule30_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule30_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨ha, hr⟩, hs⟩ := hcs
  obtain ⟨⟨hR, hQ⟩, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ I.root (c + d * x ^ 2) 2 ≠ 0 ∧
      I.root (e + f * x ^ 2) 2 ≠ 0 := by
    filter_upwards [hD] with x h
    have h' : ((a + b * x ^ 2) ^ 2 ≠ 0 ∧ _) ∧ _ := h.elim id fun h =>
      let h' := mul_ne_zero_iff.1 (K.ne_zero _ _ h)
      ⟨mul_ne_zero_iff.1 h'.1, h'.2⟩
    exact ⟨fun h0 => h'.1.1 (by simp [h0]), h'.1.2, h'.2⟩
  obtain ⟨hA0, hR0, hQ0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨⟨hR, hQ⟩, hz.mono fun x h => Or.inl h.2⟩, ⟨hR, hQ⟩, hz.mono fun x h => Or.inl
    (And.intro (And.intro h.1 h.2.1) h.2.2)⟩,
    fun Φ h1 h2 => ⟨⟨⟨⟨hR, hQ⟩, hz.mono fun x h => Or.inl
      (And.intro (And.intro (And.intro ha hr) hs) h.1)⟩, Or.inl ⟨⟨ha, hr⟩, hs⟩⟩, ?_⟩⟩
  have poly (a b : 𝕜) : HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul b).const_add a
  obtain ⟨hR2, dR⟩ := root _ hR.self_of_nhds hR0
  obtain ⟨hQ2, dQ⟩ := root _ hQ.self_of_nhds hQ0
  have dR := dR.comp t (poly c d)
  have dQ := dQ.comp t (poly e f)
  have hRQ : I.root (c + d * t ^ 2) 2 * I.root (e + f * t ^ 2) 2 = (c + d * t ^ 2) *
      (e + f * t ^ 2) * (I.root (c + d * t ^ 2) 2 * I.root (e + f * t ^ 2) 2)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero hR0 hQ0)]
    linear_combination I.root (e + f * t ^ 2) 2 ^ 2 * hR2 + (c + d * t ^ 2) * hQ2
  have dRQ : HasDerivAt (fun v => I.root (c + d * v ^ 2) 2 * I.root (e + f * v ^ 2) 2)
      ((d * t * (e + f * t ^ 2) + f * t * (c + d * t ^ 2)) *
        (I.root (c + d * t ^ 2) 2 * I.root (e + f * t ^ 2) 2)⁻¹) t := by
    convert dR.mul dQ using 1
    · rfl
    simp only [Function.comp_apply]
    generalize I.root (c + d * t ^ 2) 2 = R at *
    generalize I.root (e + f * t ^ 2) 2 = Q at *
    rw [← hR2, ← hQ2]
    field_simp
  have h := ((((hasDerivAt_id' t).mul dRQ).mul ((poly a b).inv hA0)).const_mul
    (b ^ 2 * (2 * a * (b * c + -(a * d)) * (b * e + -(a * f)))⁻¹)).add
    ((h1.const_mul (-(d * f * (2 * a * (b * c + -(a * d)) * (b * e + -(a * f)))⁻¹))).add
    (h2.const_mul ((b ^ 2 * c * e + 3 * a ^ 2 * d * f + -(2 * a * b * (d * e + c * f))) *
      (2 * a * (b * c + -(a * d)) * (b * e + -(a * f)))⁻¹)))
  convert h using 1
  · funext v
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply, mul_inv]
    ring
  simp only [Pi.mul_apply, Pi.inv_apply]
  simp only [mul_inv] at hRQ ⊢
  rw [hRQ]
  generalize (I.root (c + d * t ^ 2) 2)⁻¹ = R
  generalize (I.root (e + f * t ^ 2) 2)⁻¹ = Q
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hr' : b * c + -(a * d) = r at hr ⊢
  generalize hs' : b * e + -(a * f) = s at hs ⊢
  field_simp
  rw [← hzA, ← hr', ← hs']
  ring

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF .real :=
  rubi1135r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_root

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF .complex :=
  rubi1135r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_root

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule29_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.reduction_near (derivative% rule29) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule29, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    Smooth] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn1 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)
  have hn2 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : 0 ^ 2 - 4 * e * f ≠ 0 := by
    rw [show 0 ^ 2 - 4 * e * f = (-4) * e * f by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn5 : e + f * x ^ 2 ≠ 0 := fun h => E.quadratic e 0 f x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn4
          (by linear_combination 1 * h)
  have hn6 : e + f * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (c + d * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne H7 hn3)) ((L.root_ne H8 hn6))
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination (a + b * x ^ 2) * h)
  have hn9 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (a + b * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H7 hn3)) ((L.root_ne H8 hn6))) (hn8)
  have hn10 : 2 * a * (a + b * x ^ 2) ≠ 0 := by
    rw [show 2 * a * (a + b * x ^ 2) = 2 * a * (a + b * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn8)
  refine ⟨⟨⟨⟨H7, H8⟩, hn7⟩, ⟨H7, H8⟩, hn9⟩, ⟨⟨⟨⟨⟨H7, H8⟩, hn10⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (pow_ne_zero _ (H6))⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (pow_ne_zero _ (H6))⟩, fun _ => hn3,
      fun _ => hn6⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hn3)
  have hx2 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne H8 hn6)
  have hn11 : a + b * x ^ 2 ≠ 0 := fun h => hn8 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x ^ 2) + X1 ^ 2) + d * x ^ 2 = D1 at *
  generalize eD2 : (-(f * x ^ 2) + X2 ^ 2) + f * x ^ 2 = D2 at *
  generalize eD3 : a + b * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule29_fractional_real : rule29.HoldsF .real := rule29_reduction Laws.real .real

theorem rule29_fractional_complex : rule29.HoldsF .complex := rule29_reduction Laws.complex .complex

theorem rule36_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  refine L.reduction_near (derivative% rule36) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule36, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn2 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.half_pow (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2
      * (c + d * x ^ 2)) 1 (L.root_pow _ _ H8 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) * I.root (e + f
        * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (c + d * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H8 hn3)) (H10)) (hn2)
  have hn5 : 0 ^ 2 - 4 * a * b ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * b = (-4) * a * b by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 b x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn5
          (by linear_combination 1 * h)
  have hn7 : a + b * x ^ 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
      * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H7 hn7)) ((L.root_ne H8 hn3))) (H10)
  have hn9 : I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne H7 hn7)) (H10)
  have hn10 : 2 * f * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show 2 * f * I.root (c + d * x ^ 2) 2 = 2 * f * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) ((L.root_ne H8 hn3))
  have hn11 := L.of_root_ne H9 H10
  have hn12 : e + f * x ^ 2 ≠ 0 := fun h => hn11 (by linear_combination h)
  refine ⟨⟨⟨H7, ⟨Or.inr hp1.1, H9⟩, hn4⟩, ⟨⟨⟨H7, H8⟩, H9⟩, hn8⟩, H8, ⟨H7, H9⟩, hn9⟩, ⟨⟨⟨⟨⟨⟨H7, H9⟩,
      H8, hn10⟩, mul_ne_zero (by norm_num) (H6)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H6)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H6)⟩, ⟨fun _ => hn7, fun _ => hn12⟩,
      fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hn7)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne H8 hn3)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H9
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  generalize I.root (e + f * x ^ 2) 2 = X3 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : e = -(f * x ^ 2) + X3 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(b * x ^ 2) + X2 ^ 2) + b * x ^ 2 = D1 at *
  generalize eD2 : (-(f * x ^ 2) + X3 ^ 2) + f * x ^ 2 = D2 at *
  generalize eD3 : (-(d * x ^ 2) + X1 ^ 2) + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule36_fractional_real : rule36.HoldsF .real := rule36_reduction Laws.real .real

theorem rule36_fractional_complex : rule36.HoldsF .complex := rule36_reduction Laws.complex .complex

theorem rule37_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.reduction_near (derivative% rule37) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : 0 ^ 2 - 4 * e * f ≠ 0 := by
    rw [show 0 ^ 2 - 4 * e * f = (-4) * e * f by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)
  have hn2 : e + f * x ^ 2 ≠ 0 := fun h => E.quadratic e 0 f x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1) hn1
          (by linear_combination 1 * h)
  have hn3 : e + f * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.half_pow (v := e + f * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (e + f * x ^ 2) 2
      * (e + f * x ^ 2)) 1 (L.root_pow _ _ H9 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : 0 ^ 2 - 4 * a * b ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * b = (-4) * a * b by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)
  have hn5 : a + b * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 b x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn4
          (by linear_combination 1 * h)
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (a + b * x ^ 2) 2 * (I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2)) ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * (I.root (e + f * x ^ 2) 2 * (e + f
        * x ^ 2)) = I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H7 hn6)) (H10)) (hn2)
  have hn8 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn9 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn8
          (by linear_combination 1 * h)
  have hn10 : c + d * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  have hn11 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
      * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H7 hn6)) ((L.root_ne H8 hn10))) (H10)
  have hn12 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne H7 hn6)) ((L.root_ne H8 hn10))
  refine ⟨⟨⟨H8, ⟨H7, Or.inr hp1.1⟩, hn7⟩, ⟨⟨⟨H7, H8⟩, H9⟩, hn11⟩, H9, ⟨H7, H8⟩, hn12⟩, ⟨⟨⟨⟨⟨⟨H7,
      H8⟩, H9, mul_ne_zero (by norm_num) (H10)⟩, mul_ne_zero (by norm_num) (H6)⟩,
      mul_ne_zero (by norm_num) (pow_ne_zero _ (H6))⟩,
      mul_ne_zero (by norm_num) (pow_ne_zero _ (H6))⟩, ⟨fun _ => hn6, fun _ => hn10⟩,
      fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hn6)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne H8 hn10)
  have hs1 := L.root_sq _ H9
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize I.root (e + f * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  generalize I.root (c + d * x ^ 2) 2 = X3 at *
  obtain rfl : e = -(f * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : c = -(d * x ^ 2) + X3 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(b * x ^ 2) + X2 ^ 2) + b * x ^ 2 = D1 at *
  generalize eD2 : (-(d * x ^ 2) + X3 ^ 2) + d * x ^ 2 = D2 at *
  generalize eD3 : (-(f * x ^ 2) + X1 ^ 2) + f * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule37_fractional_real : rule37.HoldsF .real := rule37_reduction Laws.real .real

theorem rule37_fractional_complex : rule37.HoldsF .complex := rule37_reduction Laws.complex .complex

end

end OSR.Rubi.S1_1_2_5

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_5.rule31_fractional_complex : OSR.Rubi.S1_1_2_5.rule31.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_5.rule31_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_5.rule31, OSR.Rubi.S1_1_2_5.rule31_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_5.rule31_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_5.rule31_fractional_real : OSR.Rubi.S1_1_2_5.rule31.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_5.rule31_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_5.rule31, OSR.Rubi.S1_1_2_5.rule31_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_5.rule31_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_5.rule31_real : OSR.Rubi.S1_1_2_5.rule31.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_2_5.rule31_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_5.rule31, OSR.Rubi.S1_1_2_5.rule31_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_5.rule31_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule38_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule38, Away, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H9 := H9.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.half_pow (v := e + f * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (e + f * x ^ 2) 2
      * (e + f * x ^ 2)) 1 H9
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2] at H10 ⊢
  have hr2 : a + b * x ^ 2 ≠ 0 := L.radicand_pow (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hn1 : I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne H7 hr2)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H9)))
  have hn2 : I.root (a + b * x ^ 2) 2 * (I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2)) ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * (I.root (e + f * x ^ 2) 2 * (e + f
        * x ^ 2)) = I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H7 hr2)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H9)))) ((L.pow.ne_zero _ _ H9))
  refine ⟨⟨⟨H8, ⟨H7, hr1⟩, hn1⟩, H8, ⟨H7, Or.inr hp1.1⟩, hn2⟩, ⟨H6, H6⟩, ?_⟩
  have hr3 : c + d * x ^ 2 ≠ 0 := L.radicand_pow (a := c) (b := d) 1 (f := fun y => c + d * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne H8 hr3)
  have hx2 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hr2)
  have hx3 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H9))
  have hx4 : e + f * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H7
  generalize I.root (e + f * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  generalize I.root (c + d * x ^ 2) 2 = X3 at *
  obtain rfl : e = -(f * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(f * x ^ 2) + X1 ^ 2) + f * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule38_fractional_real : rule38.HoldsF .real := rule38_linear NearLaws.real

theorem rule38_fractional_complex : rule38.HoldsF .complex := rule38_linear NearLaws.complex

end

end OSR.Rubi.S1_1_2_5
