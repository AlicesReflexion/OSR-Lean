module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_2.Lemmas
public import OSR.Rubi.C1.S1_1_2_2.Stated
public import OSR.Rubi.C1.S1_1_2_5.Stated
public import OSR.Rubi.C1.S1_1_2_6.Stated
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
public import OSR.Toolkit.WeakerConditions
public import OSR.Toolkit.WeightedIntegral
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_6

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem r1126c1_proof (I : Interp K) : AntiderivSubstHolds I "x" rule1.conditions rule1.body rule1.result rule1.integrals rule1.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Lp42OddWeight.lower I env (guards (.int Lp42OddWeight.lowerHalf) (by simp [rule1,Lp42OddWeight.lowerHalf]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rule1,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rule1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h
    rcases hr : I.toInt? (env "r") with _|jr
    · have h := source.self_of_nhds
      simplifyExpr [rule1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rule1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "c"+(env "d"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "c"+(env "d"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h ⊢
      tauto
    have near2 : ∀ᶠ u in 𝓝 (t^2), jr<0 → (env "e"+(env "f"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "e"+(env "f"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1,near2] with u wdom d0 d1 d2
      simplifyExpr [rule1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rule1,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr]
      rw [← Lp42SquareSubstitution.weight j t avoid]
      ring

theorem rule1_real : rule1.Holds .real := r1126c1_proof Interp.real

theorem rule1_complex : rule1.Holds .complex := r1126c1_proof Interp.complex

end

section
open OSR OSR.Calculus

def rule13_nondegenerate : CRule := {rule13 with
  id := rule13.id ++ "_nondegenerate", conditions := [] ++ [.ne (.var "e") (.int 0), .eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]}

/-- `rule13` with `f / g ^ 2` for the release's `f / e ^ 2`. -/
def rule13_corrected : CRule := {rule13 with
  id := rule13.id ++ "_corrected"
  result := .app2 .add (.app2 .mul (.var "e") (.var "I1")) (.app2 .mul (.app2 .mul (.var "f")
    (.pow (.pow (.var "g") (.int 2)) (.int (-1)))) (.var "I2"))}

/-- `rule14` with `f / g ^ 2` for the release's `f / e ^ 2`. -/
def rule14_corrected : CRule := {rule14 with
  id := rule14.id ++ "_corrected"
  result := .app2 .add (.app2 .mul (.var "e") (.var "I1")) (.app2 .mul (.app2 .mul (.var "f")
    (.pow (.pow (.var "g") (.int 2)) (.int (-1)))) (.var "I2"))}

def rule14_nondegenerate : CRule := {rule14 with
  id := rule14.id ++ "_nondegenerate", conditions := [.int (.var "r"), .gt (.var "r") (.int (0))] ++ [.ne (.var "e") (.int 0), .eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]}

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

theorem r1126c13Nondeg_proof (I : Interp K) : AntiderivRecHolds I "x" rule13_nondegenerate.conditions rule13_nondegenerate.body rule13_nondegenerate.result rule13_nondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (rule13_nondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rule13_nondegenerate,rule13,Cond.Holds,Defined,eval,i2,im] from tmp
  have scale : env "f"*env "e"^2=env "f"*env "g"^2 := by
    have tmp := guards (rule13_nondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rule13_nondegenerate,rule13,Cond.Holds,Defined,eval,i2,im] from tmp
  rcases hm : I.toInt? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rule13_nondegenerate,rule13,Defined,eval,im,i2,i3,i4,hm] at hs
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rule13_nondegenerate,rule13,Defined,eval,im,i2,i3,i4,hm,hp] at hs
  have vp := (I.toInt?_eq _ _).1 hp
  rcases hq : I.toInt? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [rule13_nondegenerate,rule13,Defined,eval,im,i2,i3,i4,hm,hp,hq] at hs
  have vq := (I.toInt?_eq _ _).1 hq
  have sm : I.toInt? (env "m"+(2:K))=some (jm+(2:ℤ)) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  constructor
  · intro j mem
    esimp [rule13_nondegenerate,rule13,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rule13_nondegenerate,rule13,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rule13_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule13_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule13_nondegenerate,rule13,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule13_nondegenerate,rule13,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm,recEnv,nz]
    · have h := (h1.const_mul ((env "e"))).add (h2.const_mul (((env "f")*(((env "e")^2)⁻¹))))
      have hs := source.self_of_nhds
      esimp [rule13_nondegenerate,rule13,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm] at hs
      convert h using 1
      · funext z
        esimp [rule13_nondegenerate,rule13,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm,recEnv]
      · esimp [rule13_nondegenerate,rule13,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm]
        have dom : jm<0 → (env "g"*t)≠0 := by simpa only [ne_eq,mul_eq_zero,not_or] using (show jm<0 → env "g"≠0 ∧ t≠0 by tauto)
        rw [Toolkit.zpow_add_two_of_defined (env "g"*t) jm dom]
        generalize (env "a"+env "b"*t^2)^jp = P
        generalize (env "c"+env "d"*t^2)^jq = Q
        generalize (env "g"*t)^jm = W
        field_simp [nz]
        linear_combination W*P*Q*t^2*scale

theorem rule13_nondegenerate_real : rule13_nondegenerate.Holds .real := r1126c13Nondeg_proof _

theorem rule13_nondegenerate_complex : rule13_nondegenerate.Holds .complex := r1126c13Nondeg_proof _

theorem r1126c14Nondeg_proof   : AntiderivRecHolds Interp.real "x" rule14_nondegenerate.conditions rule14_nondegenerate.body rule14_nondegenerate.result rule14_nondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (rule14_nondegenerate.conditions[2]) (by exact List.getElem_mem ..)
    projectGuard [rule14_nondegenerate,rule14,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  have scale : env "f"*env "e"^2=env "f"*env "g"^2 := by
    have tmp := guards (rule14_nondegenerate.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [rule14_nondegenerate,rule14,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  rcases hm : intValue? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rule14_nondegenerate,rule14,Defined,eval,im,i2,i3,i4,Interp.real,hm] at hs
  have vm := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rule14_nondegenerate,rule14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp] at hs
  have vp := (intValue?_eq _ _).1 hp
  rcases hq : intValue? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [rule14_nondegenerate,rule14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq] at hs
  have vq := (intValue?_eq _ _).1 hq
  rcases hr : intValue? (env "r") with _|jr
  · have hs := source.self_of_nhds
    esimp [rule14_nondegenerate,rule14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,hr] at hs
  have vr := (intValue?_eq _ _).1 hr
  have sm : intValue? (env "m"+(2:ℝ))=some (jm+(2:ℤ)) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have sr : intValue? (env "r"+(-1:ℝ))=some (jr+(-1:ℤ)) := (intValue?_eq _ _).2 (by rw [vr];push_cast;ring)
  have pos : 0 < env "r" := by
    have tmp := guards (rule14_nondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rule14_nondegenerate,rule14,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  have positive : 0<jr := by exact_mod_cast (show (0:ℝ)<jr by rwa [←vr])
  constructor
  · intro j mem
    esimp [rule14_nondegenerate,rule14,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rule14_nondegenerate,rule14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,hr,sm,sr] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rule14_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule14_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule14_nondegenerate,rule14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,hr,sm,sr] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule14_nondegenerate,rule14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,hr,sm,sr,recEnv,nz]
    · have h := (h1.const_mul ((env "e"))).add (h2.const_mul (((env "f")*(((env "e")^2)⁻¹))))
      have hs := source.self_of_nhds
      esimp [rule14_nondegenerate,rule14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,hr,sm,sr] at hs
      convert h using 1
      · funext z
        esimp [rule14_nondegenerate,rule14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,hr,sm,sr,recEnv]
      · esimp [rule14_nondegenerate,rule14,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,hr,sm,sr]
        have dom : jm<0 → (env "g"*t)≠0 := by simpa only [ne_eq,mul_eq_zero,not_or] using (show jm<0 → env "g"≠0 ∧ t≠0 by tauto)
        rw [Toolkit.zpow_add_two_of_defined (env "g"*t) jm dom]
        rw [Toolkit.zpow_eq_zpow_add_neg_one_mul (env "e"+env "f"*t^2) jr positive]
        generalize (env "e"+env "f"*t^2)^(jr+ -1) = V
        generalize (env "a"+env "b"*t^2)^jp = P
        generalize (env "c"+env "d"*t^2)^jq = Q
        generalize (env "g"*t)^jm = W
        field_simp [nz]
        linear_combination V*W*P*Q*t^2*scale

theorem rule14_nondegenerate_real : rule14_nondegenerate.Holds .real := r1126c14Nondeg_proof

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem r1126c13_refute [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" (rule13.conditions ++ [.ne (.var "e") (.int 0)]) rule13.body rule13.result rule13.integrals := by
  let sample := fun s:String => if s="e" then 2 else (1:K)
  intro valid
  have gs : ∀ c ∈ (rule13.conditions ++ [.ne (.var "e") (.int 0)]), c.Holds I sample := by norm_num [rule13,Defined,eval,Cond.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one,Toolkit.toInt_two,Toolkit.toInt_three,Toolkit.toInt_four]
  have hf : ∀ᶠ z in 𝓝 (1:K), Defined I (Function.update sample "x" z) rule13.body := by
    filter_upwards [] with z 
    norm_num [rule13,Defined,eval,Cond.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one,Toolkit.toInt_two,Toolkit.toInt_three,Toolkit.toInt_four] at *
  have slopes : ∀ h ∈ rule13.integrals, HasDerivAt ((fun (_ : String) (v : K) => 4*v) h.1)
      (eval I (Function.update sample "x" 1) h.2) 1 := by
    intro h hh
    simp [rule13] at hh
    rcases hh with rfl|rfl <;> convert (hasDerivAt_id' (1:K)).const_mul 4 using 1 <;> norm_num [rule13,Defined,eval,Cond.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one,Toolkit.toInt_two,Toolkit.toInt_three,Toolkit.toInt_four]
  have hh := ((valid sample gs 1 hf).2 (fun (_ : String) (v : K) => 4*v) slopes).2
  have got : HasDerivAt (fun v:K => 2*(4*v)+(2^2:K)⁻¹*(4*v)) 12 1 := by
    convert hh using 1 <;> norm_num [rule13,Defined,eval,Cond.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one,Toolkit.toInt_two,Toolkit.toInt_three,Toolkit.toInt_four,recEnv]
  have actual := (((hasDerivAt_id' (1:K)).const_mul 4).const_mul 2).add (((hasDerivAt_id' (1:K)).const_mul 4).const_mul ((2^2:K)⁻¹))
  have no := got.unique actual
  norm_num at no

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule13_counterexample_real : ¬ rule13.Holds .real := by
  intro h
  apply r1126c13_refute Interp.real
  intro ρ gs
  apply h ρ
  intro c hc
  exact gs c (List.mem_append_left _ hc)

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule13_counterexample_complex : ¬ rule13.Holds .complex := by
  intro h
  apply r1126c13_refute Interp.complex
  intro ρ gs
  apply h ρ
  intro c hc
  exact gs c (List.mem_append_left _ hc)

theorem r1126c14_refute  : ¬ AntiderivRecHolds Interp.real "x" (rule14.conditions ++ [.ne (.var "e") (.int 0)]) rule14.body rule14.result rule14.integrals := by
  let sample := fun s:String => if s="e" then 2 else (1:ℝ)
  intro valid
  have gs : ∀ c ∈ (rule14.conditions ++ [.ne (.var "e") (.int 0)]), c.Holds Interp.real sample := by norm_num [rule14,Defined,eval,Cond.Holds,sample,Interp.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero']
  have hf : ∀ᶠ z in 𝓝 (1:ℝ), Defined Interp.real (Function.update sample "x" z) rule14.body := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [rule14,Defined,eval,Cond.Holds,sample,Interp.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero'] at *
  have slopes : ∀ h ∈ rule14.integrals, HasDerivAt ((fun (_ : String) (v : ℝ) => 4*v) h.1)
      (eval Interp.real (Function.update sample "x" 1) h.2) 1 := by
    intro h hh
    simp [rule14] at hh
    rcases hh with rfl|rfl <;> convert (hasDerivAt_id' (1:ℝ)).const_mul 4 using 1 <;> norm_num [rule14,Defined,eval,Cond.Holds,sample,Interp.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero']
  have hh := ((valid sample gs 1 hf).2 (fun (_ : String) (v : ℝ) => 4*v) slopes).2
  have got : HasDerivAt (fun v:ℝ => 2*(4*v)+(2^2:ℝ)⁻¹*(4*v)) 12 1 := by
    convert hh using 1 <;> norm_num [rule14,Defined,eval,Cond.Holds,sample,Interp.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero',recEnv]
  have actual := (((hasDerivAt_id' (1:ℝ)).const_mul 4).const_mul 2).add (((hasDerivAt_id' (1:ℝ)).const_mul 4).const_mul ((2^2:ℝ)⁻¹))
  have no := got.unique actual
  norm_num at no

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule14_counterexample_real : ¬ rule14.Holds .real := by
  intro h
  apply r1126c14_refute
  intro ρ gs
  apply h ρ
  intro c hc
  exact gs c (List.mem_append_left _ hc)

end

section
open OSR OSR.Calculus

def rule7_nondegenerate : CRule := {rule7 with
  id := rule7.id ++ "_nondegenerate"
  conditions := [.gt (.int (-1)) (.var "p")] ++ [.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology

def sample (a c g : ℝ) (s : String) : ℝ :=
  if s="p" then -2 else if s="m" ∨ s="q" then 0 else
  if s="a" then a else if s="c" then c else if s="g" then g else 1

/-- `rule7` without the conditions `v ≠ 0` that its pattern implies. -/
def rule7Before : CRule := { rule7 with conditions := [.gt (.int (-1)) (.var "p")] }

theorem active (a c g : ℝ) (ha : a+1≠0) :
    (∀ guard ∈ rule7Before.conditions, guard.Holds .real (sample a c g)) ∧
    (∀ᶠ z in 𝓝 (1:ℝ), Defined .real (Function.update (sample a c g) "x" z) rule7Before.body) ∧
    eval .real (Function.update (sample a c g) "x" 1) rule7Before.body ≠ 0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rule7Before, rule7,Cond.Holds,Defined,eval,Interp.real,sample]
  · have cont : ContinuousAt (fun z : ℝ => a+z^2) 1 := by fun_prop
    filter_upwards [cont.eventually_ne (by simpa using ha)] with v hv
    simpa [rule7Before, rule7,Defined,eval,Interp.real,sample] using hv
  · norm_num [rule7Before, rule7,eval,Interp.real,sample,ha]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem plusOne {v : ℝ} {j : ℤ} (hj : intValue? v=some j) :
    intValue? (v+1)=some (j+1) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hj];simp)

theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule7_nondegenerate.conditions rule7_nondegenerate.body rule7_nondegenerate.result rule7_nondegenerate.integrals
  intro env gs t hF
  have gp := gs _ (show rule7_nondegenerate.conditions[0]! ∈ rule7_nondegenerate.conditions by simp [rule7_nondegenerate,rule7])
  have gd := gs _ (show rule7_nondegenerate.conditions[1]! ∈ rule7_nondegenerate.conditions by simp [rule7_nondegenerate,rule7])
  norm_num [rule7_nondegenerate,rule7,Cond.Holds,Defined,eval,Interp.real] at gp gd
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule7_nondegenerate,rule7,Defined,eval,Interp.real,hm] at h
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule7_nondegenerate,rule7,Defined,eval,Interp.real,hp] at h
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rule7_nondegenerate,rule7,Defined,eval,Interp.real,hq] at h
  have em := (intValue?_eq _ _).1 hm
  have ep := (intValue?_eq _ _).1 hp
  have eqv := (intValue?_eq _ _).1 hq
  have hm1 := plusOne hm
  have hp1 := plusOne hp
  have hq1 := plusOne hq
  have nzp : env "p" + 1 ≠ 0 := by linarith
  have det : env "b"*env "c" - env "a"*env "d" ≠ 0 := by
    simpa [sub_eq_add_neg] using gd.2
  have ha := gd.1.1
  have hg := gd.1.2
  have point (x : ℝ) (h : Defined Interp.real (Function.update env "x" x) rule7_nondegenerate.body) :
      (m<0 → env "g"*x≠0) ∧ (p<0 → env "a"+env "b"*x^2≠0) ∧
      (q<0 → env "c"+env "d"*x^2≠0) := by
    simpa [rule7_nondegenerate,rule7,Defined,eval,Interp.real,hm,hp,hq,and_assoc] using h
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp [rule7_nondegenerate,rule7] at hj
    subst j
    filter_upwards [hF] with z hz
    obtain ⟨ml,pa,qc⟩ := point z hz
    norm_num [rule7_nondegenerate,rule7,Defined,eval,Interp.real,hm,hp,hq,hp1]
    grind
  · filter_upwards [hF] with z hz
    obtain ⟨ml,pa,qc⟩ := point z hz
    norm_num [rule7_nondegenerate,rule7,Defined,eval,recEnv,Interp.real,hm1,hp1,hq1,ha,hg,nzp,sub_eq_add_neg] at det ⊢
    grind
  · obtain ⟨ml,pa,qc⟩ := point t hF.self_of_nhds
    have hr := slopes _ (show rule7_nondegenerate.integrals[0]! ∈ rule7_nondegenerate.integrals by simp [rule7_nondegenerate,rule7])
    norm_num [rule7_nondegenerate,rule7,eval,Interp.real,hm,hp1,hq] at hr
    have hpp : (p:ℝ)+1≠0 := ep ▸ nzp
    have ans := Lp45RepeatedQuadraticKernel.recurrence
      (env "a") (env "b") (env "c") (env "d") (env "e") (env "f") (env "g") t
      m p q (Φ "I1") ha hg det hpp ml pa qc (by convert hr using 1; rw [←em,←ep,←eqv]; ring)
    norm_num [rule7_nondegenerate,rule7,eval,recEnv,Interp.real,hm,hp,hq,hm1,hp1,hq1]
    convert ans using 1
    funext x
    rw [←ep]
    simp only [mul_inv_rev, sub_eq_add_neg]
    ring

end

section
open OSR OSR.Calculus

def rule19_nondegenerate : CRule := {rule19 with
  id := rule19.id ++ "_nondegenerate", conditions := [] ++ [.ge (.int 0) (.var "m")]}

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

theorem r1126c19Nondeg_proof  : AntiderivRecHolds Interp.real "x" rule19_nondegenerate.conditions rule19_nondegenerate.body rule19_nondegenerate.result rule19_nondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have bound : env "m"≤0 := by
    have tmp := guards (rule19_nondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    esimp [rule19_nondegenerate,rule19,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] at tmp
    rcases tmp with h|h <;> linarith
  rcases hm : intValue? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rule19_nondegenerate,rule19,Defined,eval,im,i2,i3,i4,Interp.real,hm] at hs
  have vm := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rule19_nondegenerate,rule19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp] at hs
  have vp := (intValue?_eq _ _).1 hp
  rcases hq : intValue? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [rule19_nondegenerate,rule19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq] at hs
  have vq := (intValue?_eq _ _).1 hq
  have sm : intValue? (env "m"+(2:ℝ))=some (jm+(2:ℤ)) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have nonpos : jm≤0 := by exact_mod_cast (show (jm:ℝ)≤0 by rwa [←vm])
  constructor
  · intro j mem
    esimp [rule19_nondegenerate,rule19,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rule19_nondegenerate,rule19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rule19_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule19_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule19_nondegenerate,rule19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards [source] with z hz
      esimp [rule19_nondegenerate,rule19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,sm,recEnv] at hz ⊢
      by_cases mm : jm=0
      · simp [mm]
      · have zh : z≠0 := by grind
        have gh : env "g"≠0 := by grind
        simp [zh,gh,zpow_ne_zero _ zh]
    · have h := (h1.const_mul (env "e")).add (h2.const_mul (env "f"*(env "g")^jm))
      have hs := source.self_of_nhds
      esimp [rule19_nondegenerate,rule19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,sm] at hs
      apply (h.congr_deriv ?_).congr_of_eventuallyEq
      · filter_upwards [source] with z hz
        esimp [rule19_nondegenerate,rule19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,sm,recEnv] at hz ⊢
        by_cases mm : jm=0
        · simp [mm]
        · have zz : z≠0 := by grind
          rw [mul_zpow]
          field_simp [zpow_ne_zero jm zz]
          exact Or.inl True.intro
      · esimp [rule19_nondegenerate,rule19,Defined,eval,im,i2,i3,i4,Interp.real,hm,hp,hq,sm]
        have domain : jm<0 → t≠0 := by grind
        rw [Toolkit.zpow_add_two_of_defined t jm domain,mul_zpow]
        ring

theorem rule19_nondegenerate_real : rule19_nondegenerate.Holds .real := r1126c19Nondeg_proof

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1126c19_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  let sample := fun s:String => (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (0:K)) (if hole="I1" then rule19.integrals[0].2 else rule19.integrals[1].2)
  apply not_antiderivRecHolds_result sample (0:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [rule19,Defined,eval,Cond.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one,Toolkit.toInt_two,Toolkit.toInt_three,Toolkit.toInt_four]
  ·
    filter_upwards with z
    projectNum [rule19,Defined,eval,Cond.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one,Toolkit.toInt_two,Toolkit.toInt_three,Toolkit.toInt_four] at *
  · intro j mem
    simp [rule19] at mem
    rcases mem with rfl|rfl <;> simpa [slope,rule19] using (hasDerivAt_id (0:K)).const_mul _
  · projectNum [rule19,Defined,eval,Cond.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one,Toolkit.toInt_two,Toolkit.toInt_three,Toolkit.toInt_four,recEnv]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule19_counterexample_real : ¬rule19.Holds .real := r1126c19_failure _

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule19_counterexample_complex : ¬rule19.Holds .complex := r1126c19_failure _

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.6 #3: rewriting as the same integral. -/
theorem rubi1126r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions
      rule3.body rule3.result
      rule3.integrals := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two] at *
  tauto

theorem rule3_fractional_real : rule3.HoldsF .real :=
  rubi1126r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule3_fractional_complex : rule3.HoldsF .complex :=
  rubi1126r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #12: rewriting as the same integral. -/
theorem rubi1126r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions
      rule12.body rule12.result
      rule12.integrals := by
  intro env _ t hF
  simp [rule12, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule12_fractional_real : rule12.HoldsF .real :=
  rubi1126r12_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  rubi1126r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #20: rewriting as the same integral. -/
theorem rubi1126r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions
      rule20.body rule20.result
      rule20.integrals := by
  intro env _ t hF
  simp [rule20, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two] at *
  tauto

theorem rule20_fractional_real : rule20.HoldsF .real :=
  rubi1126r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule20_fractional_complex : rule20.HoldsF .complex :=
  rubi1126r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1126r11` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rule11_nondegenerate : CRule :=
  { rule11 with
    id := rule11.id ++ "_nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m")] ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.6 #11: raising `m` by 2. -/
theorem rubi1126r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule11_nondegenerate.conditions
      rule11_nondegenerate.body
        rule11_nondegenerate.result
      rule11_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule11_nondegenerate, rule11, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => g * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v ^ 2) hd4.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (q + 1) = P.pow (c + d * t ^ 2) q * (c + d * t ^ 2) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (g * t) (m + 1) = P.pow (g * t) m * (g * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (g * t) (m + 2) = P.pow (g * t) m * (g * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) q = W4 at *
  generalize P.pow (g * t) (m + 1) = W5 at *
  generalize P.pow (g * t) (m + 2) = W6 at *
  generalize P.pow (g * t) m = W7 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rule11_nondegenerate_fractional_real : rule11_nondegenerate.HoldsF .real
  :=
  rubi1126r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule11_nondegenerate_fractional_complex : rule11_nondegenerate.HoldsF
  .complex :=
  rubi1126r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.raiseRule _root_.OSR.Rubi.S1_1_2_2.rule2 _root_.OSR.Rubi.S1_1_2_2.rule3
  _root_.OSR.Toolkit.lp55QuadraticRules_affine _root_.OSR.Rubi.S1_1_2_5.rule10 _root_.OSR.Rubi.S1_1_2_5.rule31 _root_.OSR.Rubi.S1_1_2_5.rule32
  _root_.OSR.Rubi.S1_1_2_6.rule7 _root_.OSR.Rubi.S1_1_2_6.rule13 _root_.OSR.Rubi.S1_1_2_6.rule14
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.6 #1: the substitution `u = x^2` when `(m - 1) / 2` is an integer. -/
theorem r1126c1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule1.conditions rule1.body
      rule1.result rule1.integrals rule1.substs := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨⟨hX, hA⟩, hC⟩, hE⟩ := hF
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    rw [← hk]
    field_simp
    ring
  have he : t ^ (2 * k + 1) = (t ^ 2) ^ k * t := by
    rw [zpow_add₀ ht, zpow_mul, zpow_one]
    norm_cast
  rw [hk]
  refine ⟨⟨⟨⟨K.int_defined_nhds (pow_ne_zero 2 ht) k, K.defined_affine_nhds hA.self_of_nhds⟩,
    K.defined_affine_nhds hC.self_of_nhds⟩, K.defined_affine_nhds hE.self_of_nhds⟩,
    fun Φ h1 => ?_⟩
  convert (h1.comp t (hasDerivAt_pow 2 t)).const_mul 2⁻¹ using 1
  · rfl
  rw [hm, K.pow_int, K.pow_int, he]
  push_cast
  field_simp

theorem rule1_fractional_real : rule1.HoldsF .real :=
  r1126c1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  r1126c1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #13: the factor `e + f x^2` is distributed when `e^2 = g^2` or `f = 0`. -/
theorem r1126c13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions rule13_nondegenerate.body
      rule13_nondegenerate.result rule13_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule13_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hg⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  refine ⟨⟨⟨⟨hX, hA⟩, hC⟩, ⟨hX.mono fun x h => K.defined_add_two h, hA⟩, hC⟩,
    fun Φ h1 h2 => ⟨Or.inl (pow_ne_zero 2 he), ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_two m hX0]
  have key : f * (e ^ 2)⁻¹ * (g * t) ^ 2 = f * t ^ 2 := by
    rcases hg with hg | rfl
    · rw [mul_pow, ← hg]
      field_simp
    · simp
  generalize P.pow (g * t) m = X
  linear_combination X * P.pow (a + b * t ^ 2) p * P.pow (c + d * t ^ 2) q * key

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF .real :=
  r1126c13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule13_nondegenerate_fractional_complex : rule13_nondegenerate.HoldsF .complex :=
  r1126c13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #14: one factor of an integer power of `e + f x^2` is distributed when `e^2 = g^2` or
  `f = 0`. -/
theorem r1126c14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule14_nondegenerate.conditions rule14_nondegenerate.body
      rule14_nondegenerate.result rule14_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule14_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, he, hg⟩ := hcs
  obtain ⟨⟨⟨hX, hA⟩, hC⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hEi := hE.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨⟨⟨hX, hA⟩, hC⟩, hEi⟩, ⟨⟨hX.mono fun x h => K.defined_add_two h, hA⟩, hC⟩, hEi⟩,
    fun Φ h1 h2 => ⟨Or.inl (pow_ne_zero 2 he), ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  have h3 : P.pow (e + f * t ^ 2) r = P.pow (e + f * t ^ 2) (r + -1) * (e + f * t ^ 2) := by
    rw [K.pow_add_neg_one r hE0]
    field_simp
  rw [K.pow_add_two m hX0, h3]
  have key : f * (e ^ 2)⁻¹ * (g * t) ^ 2 = f * t ^ 2 := by
    rcases hg with hg | rfl
    · rw [mul_pow, ← hg]
      field_simp
    · simp
  generalize P.pow (g * t) m = X
  linear_combination X * P.pow (a + b * t ^ 2) p * P.pow (c + d * t ^ 2) q *
    P.pow (e + f * t ^ 2) (r + -1) * key

theorem rule14_nondegenerate_fractional_real : rule14_nondegenerate.HoldsF .real :=
  r1126c14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule14_nondegenerate_fractional_complex : rule14_nondegenerate.HoldsF .complex :=
  r1126c14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #13: the factor `e + f x^2` is distributed, with `g^2` for the release's `e^2`. -/
theorem r1126c13Corrected_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule13_corrected.conditions rule13_corrected.body
      rule13_corrected.result rule13_corrected.integrals := by
  intro env _ t hF
  simp [rule13_corrected, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  refine ⟨⟨⟨⟨hX, hA⟩, hC⟩, ⟨hX.mono fun x h => K.defined_add_two h, hA⟩, hC⟩,
    fun Φ h1 h2 => ⟨Or.inl (pow_ne_zero 2 (left_ne_zero_of_mul hX0)), ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_two m hX0]
  have key : f * (g ^ 2)⁻¹ * (g * t) ^ 2 = f * t ^ 2 := by
    have hg := left_ne_zero_of_mul hX0
    field_simp
  generalize P.pow (g * t) m = X
  linear_combination X * P.pow (a + b * t ^ 2) p * P.pow (c + d * t ^ 2) q * key

theorem rule13_corrected_fractional_real : rule13_corrected.HoldsF .real :=
  r1126c13Corrected_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule13_corrected_fractional_complex : rule13_corrected.HoldsF .complex :=
  r1126c13Corrected_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #14: one factor of an integer power of `e + f x^2` is distributed, with `g^2`
  for the release's `e^2`. -/
theorem r1126c14Corrected_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule14_corrected.conditions rule14_corrected.body
      rule14_corrected.result rule14_corrected.integrals := by
  intro env _ t hF
  simp [rule14_corrected, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hX, hA⟩, hC⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hEi := hE.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨⟨⟨hX, hA⟩, hC⟩, hEi⟩, ⟨⟨hX.mono fun x h => K.defined_add_two h, hA⟩, hC⟩, hEi⟩,
    fun Φ h1 h2 => ⟨Or.inl (pow_ne_zero 2 (left_ne_zero_of_mul hX0)), ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  have h3 : P.pow (e + f * t ^ 2) r = P.pow (e + f * t ^ 2) (r + -1) * (e + f * t ^ 2) := by
    rw [K.pow_add_neg_one r hE0]
    field_simp
  rw [K.pow_add_two m hX0, h3]
  have key : f * (g ^ 2)⁻¹ * (g * t) ^ 2 = f * t ^ 2 := by
    have hg := left_ne_zero_of_mul hX0
    field_simp
  generalize P.pow (g * t) m = X
  linear_combination X * P.pow (a + b * t ^ 2) p * P.pow (c + d * t ^ 2) q *
    P.pow (e + f * t ^ 2) (r + -1) * key

theorem rule14_corrected_fractional_real : rule14_corrected.HoldsF .real :=
  r1126c14Corrected_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule14_corrected_fractional_complex : rule14_corrected.HoldsF .complex :=
  r1126c14Corrected_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.6 #7: raising the exponent of `a + b x^2` next to `e + f x^2`. -/
theorem fixed6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body
      rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, ⟨ha, hg⟩, hs⟩ := hcs
  have h2 := (signs p).2 hp
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  have ht := right_ne_zero_of_mul hX0
  refine ⟨⟨⟨hX, hAi⟩, hC⟩, fun Φ h1 => ⟨⟨⟨⟨⟨hXi, hAi⟩, hCi⟩, Or.inl ⟨⟨⟨ha, hg⟩, hs⟩, h2⟩⟩,
    Or.inl ⟨⟨ha, hs⟩, h2⟩⟩, ?_⟩⟩
  refine (((((K.hasDerivAt_scale hXi.self_of_nhds).const_mul _).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).mul (Toolkit.hasDerivAt_pow_even_quadratic K hCi.self_of_nhds)).mul_const
      _ |>.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow (a + b * t ^ 2) p = U
  generalize P.pow (c + d * t ^ 2) q = V
  generalize hs' : b * c + -(a * d) = s at *
  generalize hz : a + b * t ^ 2 = z at hA0 ⊢
  generalize hw : c + d * t ^ 2 = w at hC0 ⊢
  field_simp
  subst hs' hz hw
  ring

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  fixed6_holdsF Interp.real PowerExt.real PowerCalc.real S1_1_2.real_signs

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  fixed6_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_sign_exclusions

/-- 1.1.2.6 #19: at `g = -1`, `m = -1/2`, `a = c = e = f = 1`, `b = d = p = q = 0` and `x = -1` the
integrand contains `(g x)^m`, a power of `1`, but the second integral contains a power of `x`. -/
theorem rule19_nondegenerate_fractional_counterexample_real :
    ¬rule19_nondegenerate.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "b" ∨ s = "d" ∨ s = "p" ∨ s = "q" then 0 else
    if s = "g" then -1 else if s = "m" then -1 / 2 else 1
  have hcs : ∀ c ∈ rule19_nondegenerate.conditions, CondF Interp.real PowerExt.real env c :=
    by
    simp [rule19_nondegenerate, rule19, CondF, DefinedF, evalF, env,
      PowerExt.real, Interp.real]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) rule19_nondegenerate.body := by
    simp [rule19_nondegenerate, rule19, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update]
    exact ⟨(gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)).mono fun x h => Or.inl h,
      Filter.Eventually.of_forall fun x => Toolkit.square_defined_or x _⟩
  have hG := ((h env hcs (-1) hF).1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).self_of_nhds
  simp [rule19_nondegenerate, rule19, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update] at hG
  have hk : ¬∃ k : ℤ, (-1 / 2 + 2 : ℝ) = k := by
    rintro ⟨k, hk⟩
    have h2 : (3 : ℤ) = 2 * k := by exact_mod_cast (by rw [← hk]; norm_num : (3 : ℝ) = 2 * k)
    omega
  exact hG.elim (by norm_num) hk

/-- The same constants over `ℂ`. -/
theorem rule19_nondegenerate_fractional_counterexample_complex :
    ¬rule19_nondegenerate.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "b" ∨ s = "d" ∨ s = "p" ∨ s = "q" then 0 else
    if s = "g" then -1 else if s = "m" then -1 / 2 else 1
  have hcs : ∀ c ∈ rule19_nondegenerate.conditions, CondF Interp.complex PowerExt.complex env
    c := by
    simp [rule19_nondegenerate, rule19, CondF, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule19_nondegenerate.body := by
    simp [rule19_nondegenerate, rule19, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update]
    exact ⟨(continuous_neg.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds
      (by simp))).mono fun x h => Or.inl h, Filter.Eventually.of_forall fun x => Toolkit.square_defined_or x _⟩
  have hG := ((h env hcs (-1) hF).1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).self_of_nhds
  simp [rule19_nondegenerate, rule19, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update] at hG
  have hk : ¬∃ k : ℤ, (-1 / 2 + 2 : ℂ) = k := by
    rintro ⟨k, hk⟩
    have h2 : (3 : ℤ) = 2 * k := by exact_mod_cast (by rw [← hk]; norm_num : (3 : ℂ) = 2 * k)
    omega
  exact hG.elim (by simp [Complex.mem_slitPlane_iff]) hk

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.reduction (derivative% rule5) rfl (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Ho1, Hg1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * b * g * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * g * (p + 1) = 2 * a * b * g * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H1)) (hn1)
  have hn3 : 2 * a * b * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * (p + 1) = 2 * a * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (hn1)
  refine ⟨⟨⟨H9, hp2.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H11⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule5_fractional_real : rule5.HoldsF .real := rule5_reduction Laws.real .real

theorem rule5_fractional_complex : rule5.HoldsF .complex := rule5_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule6` where the denominators of the result are not zero. -/
def rule6_nondegenerate : CRule := {rule6 with
  id := rule6.id ++ "_nondegenerate"
  conditions := rule6.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rule6_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
        rule6_nondegenerate.result rule6_nondegenerate.integrals := by
  refine L.reduction (derivative% rule6_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6_nondegenerate, rule6, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Ho1, Ho2, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := g * x) (e := m + -1 * 1) (r := P.pow (g * x) m * (g
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := g * x) (e := m + -1 * 1 + -1) (r := P.pow (g * x) m * ((g
      * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ 2) q) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := g * x) (e := m + -1 * 2) (r := P.pow (g * x) m * ((g
      * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H9 (by linear_combination h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 2 * b * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show 2 * b * (b * c + -1 * a * d) * (p + 1) = (-2) * (a * d - b * c) * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨⟨hp7.1, hp2.1⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination g * h)
  have hn5 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
    rule6_nondegenerate_reduction Laws.real .real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
    rule6_nondegenerate_reduction Laws.complex .complex

theorem rule8_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.reduction (derivative% rule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := g * x) (e := m + 2) (r := P.pow (g * x) m * (g * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * g * (m + 1) ≠ 0 := by
    rw [show a * g * (m + 1) = a * g * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : a * g ^ 2 * (m + 1) ≠ 0 := by
    rw [show a * g ^ 2 * (m + 1) = a * (m + 1) * g ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn1)) (pow_ne_zero _ H1)
  refine ⟨⟨⟨hp6.1, H10⟩, hp7.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H11⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_reduction Laws.real .real

theorem rule8_fractional_complex : rule8.HoldsF .complex := rule8_reduction Laws.complex .complex

/-- `rule9` where the denominators of the result are not zero. -/
def rule9_nondegenerate : CRule := {rule9 with
  id := rule9.id ++ "_nondegenerate"
  conditions := rule9.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul
      (.int 2) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)]}

theorem rule9_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions rule9_nondegenerate.body
        rule9_nondegenerate.result rule9_nondegenerate.integrals := by
  refine L.reduction (derivative% rule9_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9_nondegenerate, rule9, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : b * g * (m + 2 * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * g * (m + 2 * (p + q + 1) + 1) = b * g * (m + 2 * p + 2 * q + 3) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H1)) (H10)
  have hn2 : b * (m + 2 * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * (m + 2 * (p + q + 1) + 1) = b * (m + 2 * p + 2 * q + 3) by ring]
    exact mul_ne_zero (H4) (H10)
  refine ⟨⟨⟨H11, H12⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H13⟩, hn1⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn3 : m + 2 * (p + q + 1) + 1 ≠ 0 := fun h => H10 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * (p + q + 1) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
    rule9_nondegenerate_reduction Laws.real

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
    rule9_nondegenerate_reduction Laws.complex

/-- `rule10` where the denominators of the result are not zero. -/
def rule10_nondegenerate : CRule := {rule10 with
  id := rule10.id ++ "_nondegenerate"
  conditions := rule10.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)]}

theorem rule10_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions rule10_nondegenerate.body
        rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  refine L.reduction (derivative% rule10_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule10_nondegenerate, rule10, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := g * x) (e := m + -1 * 1) (r := P.pow (g * x) m * (g
      * x)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := g * x) (e := m + -1 * 1 + -1) (r := P.pow (g * x) m * ((g
      * x) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ 2) q) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := g * x) (e := m + -1 * 2) (r := P.pow (g * x) m * ((g
      * x) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : b * d * (m + 2 * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * d * (m + 2 * (p + q + 1) + 1) = b * d * (m + 2 * p + 2 * q + 3) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H6)) (H10)
  refine ⟨⟨⟨hp7.1, H12⟩, H13⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn1⟩, hn1⟩, ?_⟩
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination g * h)
  have hn3 : m + 2 * (p + q + 1) + 1 ≠ 0 := fun h => H10 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : m + 2 * (p + q + 1) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
    rule10_nondegenerate_reduction Laws.real

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex :=
    rule10_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 1.1.2.6 #19 with a positive `g` or an integer `m`. -/
def rule19_integer_or_positive : CRule := {rule19 with
  id := rule19.id ++ "_integer_or_positive"
  conditions := [.or (.int (.var "m")) (.gt (.var "g") (.int 0))]}

theorem rule19_integer_or_positive_weight (L : Laws I P) (U : Unscale I P) :
    AntiderivRecHoldsF I P "x" rule19_integer_or_positive.conditions
        rule19_integer_or_positive.body rule19_integer_or_positive.result
        rule19_integer_or_positive.integrals := by
  refine antiderivRecHoldsF_weight₂ (by decide) (by decide) (by decide)
      (by decide) fun env hc x hF => ?_
  have hb := (L.cond env _).1 (hc (.or (.int (.var "m")) (.gt (.var "g") (.int 0))) (by
      simp [rule19_integer_or_positive]))
  simp only [rule19_integer_or_positive, rule19, L.read] at hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hb hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨h4, h5⟩ := U.split L.alg hb h1
  have h6 := L.alg.ne_zero _ _ h4
  have h7 : P.pow x (m + 2) = P.pow x m * x ^ 2 := by
    rw [L.pow.pow_eq (p := m) (q := m + 2) 2 (L.pow.ne_zero _ _ h4) (by push_cast; rfl)]; norm_cast
  refine ⟨⟨⟨h1, h4, h6⟩, ⟨⟨h1, h2⟩, h3⟩, ⟨L.pow.defined_of_eq (p := m) 2 h4 (by push_cast; rfl),
      h2⟩, h3⟩, ?_,
    hasDerivAt_const _ _, ?_⟩
  · rw [h7]; field_simp
  · simpa [mul_assoc] using
      (U.weight L.pow L.alg hb (f := fun w => w) continuousAt_id h1).const_mul f

theorem rule19_integer_or_positive_fractional_real : rule19_integer_or_positive.HoldsF .real :=
  rule19_integer_or_positive_weight Laws.real Unscale.real

theorem rule19_integer_or_positive_fractional_complex : rule19_integer_or_positive.HoldsF .complex
    :=
  rule19_integer_or_positive_weight Laws.complex Unscale.complex

end

end OSR.Rubi.S1_1_2_6

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_6.rule11_fractional_complex : OSR.Rubi.S1_1_2_6.rule11.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_6.rule11_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_6.rule11, OSR.Rubi.S1_1_2_6.rule11_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_6.rule11_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_6.rule11_fractional_real : OSR.Rubi.S1_1_2_6.rule11.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_6.rule11_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_6.rule11, OSR.Rubi.S1_1_2_6.rule11_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_6.rule11_nondegenerate_fractional_real
