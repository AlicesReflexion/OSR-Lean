module

public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.Lp48AlgebraKernels
public import OSR.Handoff.Lp49AlgebraKernels
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_2_8.Proofs3
public import OSR.Rubi.C1.S1_1_3_1.Stated
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_1.Proofs1
public import OSR.Rubi.C1.S1_2_2_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Lp39IntegerFactors
public import OSR.Toolkit.Lp39QuarticSubst
public import OSR.Toolkit.Lp48AlgebraProofs
public import OSR.Toolkit.Lp49AlgebraProofs
public import OSR.Toolkit.Lp52AlgebraBounds
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_2_2_1
public import OSR.Toolkit.Statements.Lp39QuarticSubst
public import OSR.Toolkit.Syntax.Lp48AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp51AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp52AlgebraBounds

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_1

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem quartic (I : Interp K) : AntiderivRecHolds I "x" rule21.conditions
    rule21.body rule21.result rule21.integrals := by
  apply Toolkit.lp39IntegerFactors_residual
  intro env guards t source
  obtain ⟨k,hk⟩ := (guards (.int (.var "p")) (by simp [rule21])).2
  change I.toInt? (env "p") = some k at hk
  have hP : env "p" = (k:K) := (I.toInt?_eq _ _).1 hk
  have h2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have h4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have h2k : I.toInt? (2*env "p")=some (2*k) := (I.toInt?_eq _ _).2 (by rw [hP];push_cast;ring)
  have fact (z:K) : env "b"*z^2+env "c"*z^4=z^2*(env "b"+env "c"*z^2) := by ring
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    simp [rule21,Defined,eval,h2,h4,hk] at hz
    simp [Defined,eval,h2,h2k,hk]
    by_cases sign : k<0
    · have h := hz sign
      rw [fact] at h
      have nb := right_ne_zero_of_mul h
      have zz : z≠0 := by intro eq;subst z;simp at h
      simp_all
    · simp [sign,show ¬ 2*k<0 by omega]
  · simp [rule21,eval,h2,h4,hk,h2k]
    rw [fact,mul_zpow]
    norm_cast
    rw [zpow_mul]
    norm_num

theorem rule21_real : rule21.Holds .real := quartic Interp.real

theorem rule21_complex : rule21.Holds .complex := quartic Interp.complex

theorem negativeBinomial_real : S1_1_3_1.rule35.Holds .real := by
  apply Toolkit.lp39IntegerFactors_residual
  intro env guards t source
  obtain ⟨n,hn⟩ := (guards (.int (.var "n")) (by simp [S1_1_3_1.rule35])).2
  obtain ⟨p,hp⟩ := (guards (.int (.var "p")) (by simp [S1_1_3_1.rule35])).2
  change intValue? (env "n") = some n at hn
  change intValue? (env "p") = some p at hp
  have nval : env "n" = (n:ℝ) := (intValue?_eq _ _).1 hn
  have pval : env "p" = (p:ℝ) := (intValue?_eq _ _).1 hp
  have hn0 : n<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [S1_1_3_1.rule35])).2.2
    have H : env "n"<0 := by simpa [eval,Interp.real] using H
    rw [nval] at H;exact_mod_cast H
  have negn : intValue? (-env "n")=some (-n) := (intValue?_eq _ _).2 (by rw [nval];push_cast;rfl)
  have np : intValue? (env "n"*env "p")=some (n*p) := (intValue?_eq _ _).2 (by rw [nval,pval];push_cast;rfl)
  have fact (z:ℝ) (nz:z≠0) : env "a"+env "b"*z^n = z^n*(env "b"+env "a"*z^(-n)) := by
    rw [zpow_neg];field_simp;ring
  have H (z:ℝ) (hs : Defined Interp.real (Function.update env "x" z) S1_1_3_1.rule35.body) :
      z≠0 ∧ (p<0 → env "a"+env "b"*z^n≠0) := by
    simpa [S1_1_3_1.rule35,Defined,eval,Interp.real,hn,hp,hn0] using hs
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    obtain ⟨nz,cond⟩ := H z hz
    simp [Defined,eval,Interp.real,np,negn,hp,nz]
    intro sign
    have h := cond sign
    rw [fact z nz] at h
    simpa [zpow_neg] using right_ne_zero_of_mul h
  · have nz := (H t source.self_of_nhds).1
    simp [S1_1_3_1.rule35,eval,Interp.real,np,negn,hp,hn]
    rw [fact t nz,mul_zpow,zpow_mul,zpow_neg]

end

section
open OSR OSR.Calculus Filter Topology

def rule24_nondegenerate : CRule := {rule24 with
  id := rule24.id++"_nondegenerate"
  conditions := rule24.conditions++[.ne (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.v "c") (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z 0)]}

theorem quarticSubst_needs_c (extra : List Cond) (env : String → ℝ)
    (guards : ∀ g∈rule24.conditions++extra, g.Holds Interp.real env)
    (active : ∃ t:ℝ, ∀ᶠ z in 𝓝 t, Defined Interp.real (Function.update env "x" z) rule24.body)
    (good : ({rule24 with conditions := rule24.conditions++extra}:CRule).Holds .real) :
    env "c"≠0 := by
  intro ec
  obtain ⟨t,src⟩ := active
  have pos := (Toolkit.source env t).mp src.self_of_nhds
  have s0 : Toolkit.S (env "b") (env "c") t ≠0 := (Real.sqrt_pos.mpr pos).ne'
  have eq := Toolkit.identity _ _ _ pos
  rw [ec,zero_mul,mul_eq_zero] at eq
  have eq1 : 1-env "b"*Toolkit.T (env "b") (env "c") t^2=0 := by
    rw [ec]
    exact eq.resolve_right (pow_ne_zero _ (ec ▸ s0))
  have dom := ((good env guards t src).1 ("I1",_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.residual) (by simp [rule24])).2.self_of_nhds
  change Defined Interp.real (Function.update env "x" (substAt Interp.real env rule24.substs "x" "I1" t)) _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.residual at dom
  have neg := by simpa [rule24,substAt,Defined,eval,Interp.real,Toolkit.ht,Toolkit.hf,Toolkit.hm,Toolkit.T,Toolkit.S,Toolkit.P,sub_eq_add_neg] using dom
  exact neg eq1

theorem active (c : ℝ) (nonneg : 0≤c) : (∀ᶠ z in 𝓝 (1:ℝ),
    Defined Interp.real (Function.update (Toolkit.lp39QuarticSubst_sample c) "x" z) rule24.body) ∧
    eval Interp.real (Function.update (Toolkit.lp39QuarticSubst_sample c) "x" 1) rule24.body≠0 := by
  constructor
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with x nz
    apply (Toolkit.source _ _).mpr
    simp [Toolkit.lp39QuarticSubst_sample,Toolkit.P]
    positivity
  · simp [rule24,eval,Interp.real,Toolkit.ht,Toolkit.hf,Toolkit.hm,Toolkit.lp39QuarticSubst_sample,Real.sqrt_eq_zero']
    linarith

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule24_counterexample_real : ¬rule24.Holds .real := by
  intro h
  have bad := quarticSubst_needs_c [] (Toolkit.lp39QuarticSubst_sample 0) (by simp [rule24]) ⟨1,(active 0 (le_refl 0)).1⟩ (by simpa using h)
  exact bad (by simp [Toolkit.lp39QuarticSubst_sample])

theorem rule24_nondegenerate_real : rule24_nondegenerate.Holds .real := by
  intro env guards t src
  have nc : env "c"≠0 := by
    have H := (guards (.ne (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.v "c") (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z 0)) (by simp [rule24_nondegenerate,rule24])).2.2
    simpa [eval] using H
  let b := env "b"
  let c := env "c"
  have pos := (Toolkit.source env t).mp src.self_of_nhds
  have s0 : Toolkit.S b c t ≠0 := (Real.sqrt_pos.mpr pos).ne'
  have t0 : t≠0 := by intro eq; simp [Toolkit.P,eq] at pos
  have nz : 1-b*Toolkit.T b c t^2≠0 := by
    intro eq
    have hh := Toolkit.identity b c t pos
    rw [eq,zero_mul] at hh
    exact mul_ne_zero nc (pow_ne_zero _ t0) hh.symm
  have Tval : substAt Interp.real env rule24.substs "x" "I1" t=Toolkit.T b c t := by
    simp [rule24,substAt,eval,Interp.real,Toolkit.ht,Toolkit.hf,Toolkit.hm,Toolkit.T,Toolkit.S,Toolkit.P,b,c]
  have Hd : HasDerivAt (Toolkit.P b c) (2*b*t+4*c*t^3) t := by
    convert (((hasDerivAt_pow 2 t).const_mul b).add ((hasDerivAt_pow 4 t).const_mul c)) using 1
    · rfl
    · norm_num
      ring
  have Hs := (Real.hasDerivAt_sqrt pos.ne').comp t Hd
  have Ht := (hasDerivAt_id' t).mul (Hs.inv s0)
  refine ⟨?_,?_⟩
  · intro i mem
    simp only [rule24_nondegenerate,rule24,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [src] with x hx
      intro g eq
      simp only [rule24_nondegenerate,rule24,List.lookup_cons_self,Option.some.injEq] at eq
      subst g
      simpa [rule24_nondegenerate,rule24,Defined] using hx
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env rule24.substs "x" "I1" t), Defined Interp.real (Function.update env "x" u) _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.residual
      rw [Tval]
      have cv : ContinuousAt (fun x:ℝ => 1-b*x^2) (Toolkit.T b c t) := by fun_prop
      filter_upwards [cv.eventually_ne nz] with x hn
      simpa [Defined,eval,Interp.real,Toolkit.ht,Toolkit.hm,sub_eq_add_neg,b] using hn
  · intro Φ deriv
    have slope := deriv ("I1",_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.residual) (by simp [rule24_nondegenerate,rule24])
    change HasDerivAt (Φ "I1") (eval Interp.real (Function.update env "x" (substAt Interp.real env rule24.substs "x" "I1" t)) _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.residual) (substAt Interp.real env rule24.substs "x" "I1" t) at slope
    rw [Tval] at slope
    simp [eval,Interp.real,Toolkit.ht,Toolkit.hm] at slope
    refine ⟨Eventually.of_forall (fun _ => by simp [rule24_nondegenerate,rule24,Defined]),?_⟩
    have der := (slope.comp t Ht).neg
    convert der using 1
    · funext y
      simp [rule24_nondegenerate,rule24,substEnv,substAt,eval,Interp.real,Toolkit.ht,Toolkit.hf,Toolkit.hm,Toolkit.T,Toolkit.S,Toolkit.P,b,c]
    · simp [rule24_nondegenerate,rule24,eval,Interp.real,Toolkit.ht,Toolkit.hf,Toolkit.hm]
      change (Toolkit.S b c t)⁻¹ = -((1 + -(b*Toolkit.T b c t^2))⁻¹ * ((Toolkit.S b c t)⁻¹ + t*(-((Toolkit.S b c t)⁻¹*(2:ℝ)⁻¹*(2*b*t+4*c*t^3))/(Toolkit.S b c t)^2)))
      have sq : Toolkit.S b c t ^ 2 = b*t^2+c*t^4 := Real.sq_sqrt pos.le
      rw [←sub_eq_add_neg]
      field_simp
      nlinarith [Toolkit.identity b c t pos, sq]

end

section
open OSR OSR.Calculus

def rule3_nondegenerate : CRule := {rule3 with
  id := rule3.id ++ "_nondegenerate", conditions := rule3.conditions ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem r1221c3Nondeg_weighted (I : Interp K) :
    WeightedStep I rule3_nondegenerate.conditions rule3_nondegenerate.body rule3_nondegenerate.integrals[0].2 _root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have doubled := gs rule3_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule3_nondegenerate,rule3,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at doubled
  have rel := gs rule3_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rule3_nondegenerate,rule3,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at rel
  have guard := gs rule3_nondegenerate.conditions[3] (by exact List.getElem_mem ..)
  project [rule3_nondegenerate,rule3,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule3_nondegenerate,rule3,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rule3_nondegenerate,rule3,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  project [rule3_nondegenerate,rule3,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,hn,dbln,dblp,dn2] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  rw [twice z jn] at source ⊢
  obtain ⟨neg,nz,shift,val⟩ := square_power (env "a") (env "b") (env "c") (z^jn) jp (by linear_combination rel) branch (by grind)
  grind

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := scaled (C:=_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient) (by decide) (r1221c3Nondeg_weighted _)

theorem rule3_nondegenerate_complex : rule3_nondegenerate.Holds .complex := scaled (C:=_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient) (by decide) (r1221c3Nondeg_weighted _)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1221c3_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  let sample := fun s:String => if s="b" ∨ s="c" ∨ s="n" ∨ s="n2" then 0 else (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (1:K)) (if hole="I1" then rule3.integrals[0].2 else rule3.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [rule3,Defined,eval,Cond.Holds,sample,S1_2_1_1.castN1,S1_2_1_1.cast0,S1_2_1_1.cast1,S1_2_1_1.cast2,S1_2_1_1.cast3,S1_2_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [rule3,Defined,eval,Cond.Holds,sample,S1_2_1_1.castN1,S1_2_1_1.cast0,S1_2_1_1.cast1,S1_2_1_1.cast2,S1_2_1_1.cast3,S1_2_1_1.cast4] at *
  · intro j mem
    simp [rule3] at mem
    rcases mem with rfl
    simpa [slope,rule3] using (hasDerivAt_id (1:K)).const_mul _
  · projectNum [rule3,Defined,eval,Cond.Holds,sample,S1_2_1_1.castN1,S1_2_1_1.cast0,S1_2_1_1.cast1,S1_2_1_1.cast2,S1_2_1_1.cast3,S1_2_1_1.cast4,recEnv]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule3_counterexample_real : ¬rule3.Holds .real := r1221c3_failure _

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule3_counterexample_complex : ¬rule3.Holds .complex := r1221c3_failure _

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem r1221c9_weighted  :
    WeightedStep Interp.real rule9.conditions rule9.body rule9.integrals[0].2 _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff5 := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ)=some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have doubled := gs rule9.conditions[0] (by exact List.getElem_mem ..)
  project [rule9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff5,Cond.Holds] at doubled
  have negated := gs rule9.conditions[2] (by exact List.getElem_mem ..)
  project [rule9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff5,Cond.Holds] at negated
  have rel := gs rule9.conditions[1] (by exact List.getElem_mem ..)
  project [rule9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff5,Cond.Holds] at rel
  have lt := gs rule9.conditions[4] (by exact List.getElem_mem ..)
  project [rule9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff5,Cond.Holds] at lt
  have nonzero := gs rule9.conditions[5] (by exact List.getElem_mem ..)
  project [rule9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff5,Cond.Holds] at nonzero
  rcases hn : intValue? (env "n") with _|jn
  · project [rule9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff5,hn] at source
  have vn := (intValue?_eq _ _).1 hn
  rcases hq : intValue? (env "q") with _|jq
  · project [rule9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff5,hn,hq] at source
  have vq := (intValue?_eq _ _).1 hq
  have dbl : intValue? (env "n2")=some (2*jn) := (intValue?_eq _ _).2 (by rw [doubled,vn];push_cast;ring)
  have vn2 : intValue? (env "p")=some (-jq) := (intValue?_eq _ _).2 (by push_cast; rw [←vq]; linear_combination negated)
  project [rule9,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff5,hn,hq,dbl,vn2] at source ⊢
  rw [twice z jn] at source ⊢
  have hd : env "c"≠0 := by linarith
  have hb : env "e"≠0 := by intro h; rw [h] at nonzero; norm_num at nonzero
  have fac := conjugate_factor (env "d") (env "e") (env "a") (env "c") (z^jn) hb (by linear_combination rel)
  have hL : -(env "e"^2)*(env "c")⁻¹≠0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hb)) (inv_ne_zero hd)
  obtain ⟨dom,val⟩ := conjugate_power (env "d"+env "e"*z^jn) (env "d"+ -(env "e"*z^jn)) (env "a"+env "c"*(z^jn)^2) (-(env "e"^2)*(env "c")⁻¹) jq fac (by grind) (by grind)
  simp only [neg_mul,zpow_neg] at val
  have weighted := congrArg (fun x : ℝ => w*x) val
  grind

theorem rule9_real : rule9.Holds .real := scaled (C:=_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff5) (by decide) (r1221c9_weighted)

end

section
open OSR OSR.Calculus

def rule10_nondegenerate : CRule := {rule10 with
  id := rule10.id ++ "_nondegenerate", conditions := rule10.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)]}

def rule11_nondegenerate : CRule := {rule11 with
  id := rule11.id ++ "_nondegenerate", conditions := rule11.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1221c10Nondeg_weighted :
    WeightedStep Interp.real rule10_nondegenerate.conditions rule10_nondegenerate.body rule10_nondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs rule10_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rule10_nondegenerate,rule10,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at rel
  have ud := gs rule10_nondegenerate.conditions[5] (by exact List.getElem_mem ..)
  project [rule10_nondegenerate,rule10,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ud
  have ue := gs rule10_nondegenerate.conditions[6] (by exact List.getElem_mem ..)
  project [rule10_nondegenerate,rule10,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ue
  have twon := gs rule10_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule10_nondegenerate,rule10,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at twon
  rcases hn : intValue? (env "n") with _|jn
  · project [rule10_nondegenerate,rule10,weightedEnv,Defined,eval,im,i2,Interp.real,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rule10_nondegenerate,rule10,weightedEnv,Defined,eval,im,i2,Interp.real,hn,hp] at source
  rcases hq : intValue? (env "q") with _|jq
  · project [rule10_nondegenerate,rule10,weightedEnv,Defined,eval,im,i2,Interp.real,hn,hp,hq] at source
  have dbl : intValue? (2*env "n")=some (2*jn) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hn];push_cast;ring)
  have h2n : intValue? (env "n2")=some (2*jn) := by rwa [twon]
  have hsum : intValue? (env "p"+env "q")=some (jp+jq) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hp,(intValue?_eq _ _).1 hq];push_cast;ring)
  project [rule10_nondegenerate,rule10,weightedEnv,Defined,eval,im,i2,Interp.real,hn,hp,hq,h2n,hsum] at source ⊢
  have fac : ((env "a")+(env "b")*(z^jn)+(env "c")*z^(2*jn))=((env "d")+(env "e")*(z^jn))*((env "a")*(env "d")⁻¹+(env "c")*(env "e")⁻¹*(z^jn)) := by
    rw [twice]
    simpa only [zero_mul,add_zero] using split_quadratic (env "a") (env "b") (env "c") (env "d") (env "e") (z^jn) ud ue (by linear_combination rel)
  obtain ⟨nd,nr,val⟩ := S1_1_2_8.extract (w) _ _ _ jp jq fac (by grind) (by grind)
  grind

theorem rule10_nondegenerate_real : rule10_nondegenerate.Holds .real := single r1221c10Nondeg_weighted

theorem r1221c11Nondeg_weighted :
    WeightedStep Interp.real rule11_nondegenerate.conditions rule11_nondegenerate.body rule11_nondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs rule11_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rule11_nondegenerate,rule11,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at rel
  have ud := gs rule11_nondegenerate.conditions[4] (by exact List.getElem_mem ..)
  project [rule11_nondegenerate,rule11,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ud
  have ue := gs rule11_nondegenerate.conditions[5] (by exact List.getElem_mem ..)
  project [rule11_nondegenerate,rule11,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at ue
  have twon := gs rule11_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule11_nondegenerate,rule11,weightedEnv,Defined,eval,im,i2,Interp.real,Cond.Holds] at twon
  rcases hn : intValue? (env "n") with _|jn
  · project [rule11_nondegenerate,rule11,weightedEnv,Defined,eval,im,i2,Interp.real,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rule11_nondegenerate,rule11,weightedEnv,Defined,eval,im,i2,Interp.real,hn,hp] at source
  rcases hq : intValue? (env "q") with _|jq
  · project [rule11_nondegenerate,rule11,weightedEnv,Defined,eval,im,i2,Interp.real,hn,hp,hq] at source
  have dbl : intValue? (2*env "n")=some (2*jn) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hn];push_cast;ring)
  have h2n : intValue? (env "n2")=some (2*jn) := by rwa [twon]
  have hsum : intValue? (env "p"+env "q")=some (jp+jq) := (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hp,(intValue?_eq _ _).1 hq];push_cast;ring)
  project [rule11_nondegenerate,rule11,weightedEnv,Defined,eval,im,i2,Interp.real,hn,hp,hq,h2n,hsum] at source ⊢
  have fac : ((env "a")+(env "c")*z^(2*jn))=((env "d")+(env "e")*(z^jn))*((env "a")*(env "d")⁻¹+(env "c")*(env "e")⁻¹*(z^jn)) := by
    rw [twice]
    simpa only [zero_mul,add_zero] using split_quadratic (env "a") 0 (env "c") (env "d") (env "e") (z^jn) ud ue (by linear_combination rel)
  obtain ⟨nd,nr,val⟩ := S1_1_2_8.extract (w) _ _ _ jp jq fac (by grind) (by grind)
  grind

theorem rule11_nondegenerate_real : rule11_nondegenerate.Holds .real := single r1221c11Nondeg_weighted

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1221c10_without_d : ¬ rule10.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 0 else if s="a" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [rule10,Defined,eval,Cond.Holds,sample,Interp.real,S1_1_2_8.realNeg,S1_1_2_8.realZero,S1_1_2_8.realOne,S1_1_2_8.realTwo,S1_1_2_8.realThree,S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [rule10,Defined,eval,Cond.Holds,sample,Interp.real,S1_1_2_8.realNeg,S1_1_2_8.realZero,S1_1_2_8.realOne,S1_1_2_8.realTwo,S1_1_2_8.realThree,S1_1_2_8.realFour]
  · refine ⟨rule10.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [rule10,Defined,eval,Cond.Holds,sample,Interp.real,S1_1_2_8.realNeg,S1_1_2_8.realZero,S1_1_2_8.realOne,S1_1_2_8.realTwo,S1_1_2_8.realThree,S1_1_2_8.realFour]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule10_counterexample_real : ¬rule10.Holds .real := r1221c10_without_d

theorem r1221c11_without_d : ¬ rule11.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 0 else if s="a" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [rule11,Defined,eval,Cond.Holds,sample,Interp.real,S1_1_2_8.realNeg,S1_1_2_8.realZero,S1_1_2_8.realOne,S1_1_2_8.realTwo,S1_1_2_8.realThree,S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [rule11,Defined,eval,Cond.Holds,sample,Interp.real,S1_1_2_8.realNeg,S1_1_2_8.realZero,S1_1_2_8.realOne,S1_1_2_8.realTwo,S1_1_2_8.realThree,S1_1_2_8.realFour]
  · refine ⟨rule11.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [rule11,Defined,eval,Cond.Holds,sample,Interp.real,S1_1_2_8.realNeg,S1_1_2_8.realZero,S1_1_2_8.realOne,S1_1_2_8.realTwo,S1_1_2_8.realThree,S1_1_2_8.realFour]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule11_counterexample_real : ¬rule11.Holds .real := r1221c11_without_d

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1221c22_real_active : Toolkit.lp52AlgebraBounds_Active Interp.real rule22 := by
  let sample : String → ℝ := fun _ => 1
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [rule22,Defined,eval,Interp.real,Cond.Holds,Toolkit.lp52AlgebraBounds_realNeg,Toolkit.lp52AlgebraBounds_realZero,Toolkit.lp52AlgebraBounds_realOne,Toolkit.lp52AlgebraBounds_realTwo,Toolkit.lp52AlgebraBounds_realThree,Toolkit.lp52AlgebraBounds_realFour,Toolkit.lp52AlgebraBounds_threeHalves,sample]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [rule22,Defined,eval,Interp.real,Cond.Holds,Toolkit.lp52AlgebraBounds_realNeg,Toolkit.lp52AlgebraBounds_realZero,Toolkit.lp52AlgebraBounds_realOne,Toolkit.lp52AlgebraBounds_realTwo,Toolkit.lp52AlgebraBounds_realThree,Toolkit.lp52AlgebraBounds_realFour,Toolkit.lp52AlgebraBounds_threeHalves,sample]; positivity
  · projectNum [rule22,Defined,eval,Interp.real,Cond.Holds,Toolkit.lp52AlgebraBounds_realNeg,Toolkit.lp52AlgebraBounds_realZero,Toolkit.lp52AlgebraBounds_realOne,Toolkit.lp52AlgebraBounds_realTwo,Toolkit.lp52AlgebraBounds_realThree,Toolkit.lp52AlgebraBounds_realFour,Toolkit.lp52AlgebraBounds_threeHalves,sample]

theorem r1221c22_no_guard_repair (extra : List Cond) (env : String → ℝ) (t : ℝ)
    (gs : ∀ c ∈ rule22.conditions ++ extra,c.Holds Interp.real env)
    (src : ∀ᶠ z in 𝓝 t, Defined Interp.real (Function.update env "x" z) rule22.body) :
    ¬ ({rule22 with conditions := rule22.conditions ++ extra} : CRule).Holds .real := by
  apply not_antiderivHoldsUnder env t gs src
  projectNum [rule22,Defined,eval,Interp.real,Cond.Holds,Toolkit.lp52AlgebraBounds_realNeg,Toolkit.lp52AlgebraBounds_realZero,Toolkit.lp52AlgebraBounds_realOne,Toolkit.lp52AlgebraBounds_realTwo,Toolkit.lp52AlgebraBounds_realThree,Toolkit.lp52AlgebraBounds_realFour,Toolkit.lp52AlgebraBounds_threeHalves]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule22_counterexample_real : ¬ rule22.Holds .real := by
  obtain ⟨env,gs,src,_⟩ := r1221c22_real_active
  exact r1221c22_no_guard_repair [] env 1 (by simpa using gs) src

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.2.1 #2 fails over `ℝ` at `b = 0` and `c = 0` and `n = 0` and `n2 = 0` and `p = 0`, with
`1` for every other parameter: the integrand is defined near `x = 1`, and the result is not
defined at `x = 1`. -/
theorem rule2_fractional_counterexample_real : ¬rule2.HoldsF .real := by
  show ¬Toolkit.r1221c2.HoldsF .real
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Toolkit.r1221c2 h (by simp [Toolkit.r1221c2, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "n" then 0 else if s = "n2" then
      0 else if s = "p" then 0 else 1)
    (by real_defined [Toolkit.r1221c2])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Toolkit.r1221c2, h0, h0.ne', pow_pos h0 2])
  real_defined [Toolkit.r1221c2] at hΦ

/-- 1.2.2.1 #23 fails over `ℝ` at `c = 0`, `p = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule23_fractional_counterexample_real : ¬rule23.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule23 h (by simp [rule23, List.lookup])
    (fun s => if s = "c" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [rule23])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule23, h0, h0.ne', pow_pos h0 2])
  real_defined [rule23] at hΦ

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

/-- 1.2.2.1 #26 fails over `ℝ` at `b = 0`, `p = -3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule26_fractional_counterexample_real : ¬rule26.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule26 h (by simp [rule26, List.lookup])
    (fun s => if s = "b" then 0 else if s = "p" then -3 / 2 else 1)
    (by real_defined [rule26, S1_2.halves, S1_2.rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule26, h0, h0.ne', pow_pos h0 2, S1_2.halves, S1_2.rats])
  real_defined [rule26, S1_2.halves, S1_2.rats] at hΦ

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

/-- 1.2.2.1 #4 fails over `ℝ` at `b = 0` and `c = 0`, `n = 3`, `n2 = 6`, `p = 3 / 2`, `q = 4`,
with `1` for every other parameter: the integrand is defined near `x = 1`, and the result is not
defined at `x = 1`. -/
theorem rule4_fractional_counterexample_real : ¬rule4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined rule4 h
    (by simp [rule4, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "n" then 3 else if s = "n2" then
      6 else if s = "p" then 3 / 2 else if s = "q" then 4 else 1)
    (by real_defined [rule4, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds, S1.defs_more, S1.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule4, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds,
        S1.defs_more, S1.more_vals])
  real_defined [rule4, substAtF, List.lookup, S1.section1StatedCounterexamplesH_root_one, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds,
    S1.defs_more, S1.more_vals] at hΦ

/-- 1.2.2.1 #5 fails over `ℝ` at `b = 0` and `c = 0`, `p = 5 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule5_fractional_counterexample_real : ¬rule5.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined rule5 h
    (by simp [rule5, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "p" then 5 / 2 else 1)
    (by real_defined [rule5, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds, S1.defs_more, S1.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule5, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds,
        S1.defs_more, S1.more_vals])
  real_defined [rule5, substAtF, List.lookup, S1.section1StatedCounterexamplesH_root_one, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds,
    S1.defs_more, S1.more_vals] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.1 #28: rewriting as the same integral. -/
theorem r1221c28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule28.conditions
      rule28.body rule28.result
      rule28.integrals := by
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule28_fractional_real : rule28.HoldsF .real :=
  r1221c28_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule28_fractional_complex : rule28.HoldsF .complex :=
  r1221c28_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1221c26` with the condition `b ≠ 0`. -/
def rule26_nondegenerate : CRule :=
  { rule26 with
    id := rule26.id ++ "_nondegenerate"
    conditions := rule26.conditions ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.1 #26: raising `p` by 1. -/
theorem r1221c26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule26_nondegenerate.conditions
      rule26_nondegenerate.body
        rule26_nondegenerate.result
      rule26_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule26_nondegenerate, rule26, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  have hba := hF
  obtain ⟨-, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x ^ 2 = 0 ∨ P.powDefined (x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := K.ne_zero _ _ hba
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, (¬b = 0 ∧ ¬p + 1 = 0) ∧ ¬x = 0 ∨ P.powDefined (2 * b * (p + 1) * x) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := K.ne_zero _ _ hba
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => b * v ^ 2 + c * v ^ 4) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule26_nondegenerate_fractional_real : rule26_nondegenerate.HoldsF .real :=
  r1221c26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1_2.section1StatedVariantProofsH_real_ord

theorem rule26_nondegenerate_fractional_complex : rule26_nondegenerate.HoldsF .complex
  :=
  r1221c26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_2.section1StatedVariantProofsH_complex_ord

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_2_2_1.rule30 _root_.OSR.Rubi.S1_2_2_1.rule3 _root_.OSR.Rubi.S1_2_2_1.rule10
  _root_.OSR.Rubi.S1_2_2_1.rule11
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- If `a z (2 c - z) / c^2` has a power, so have the factors `z` and `a (2 c - z) / c^2`. -/
theorem real_factors (a c z p : ℝ) (ha : Interp.real.lt 0 a) (hc : Interp.real.lt 0 c)
    (h : PowerExt.real.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    Interp.real.lt 0 (a * c⁻¹) ∧ PowerExt.real.powDefined z p ∧
      PowerExt.real.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  simp only [Interp.real] at ha hc ⊢
  refine ⟨by positivity, ?_⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  rcases h with h | ⟨h0, k, hk⟩
  · have hz : 0 < z := by
      by_contra hz
      push Not at hz
      have : 0 ≤ a * (c ^ 2)⁻¹ * (2 * c - z) := mul_nonneg hr.le (by linarith)
      linarith [mul_nonpos_of_nonpos_of_nonneg hz this]
    exact ⟨Or.inl hz, Or.inl (pos_of_mul_pos_right h hz.le)⟩
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

theorem complex_factors (a c z p : ℂ) (ha : Interp.complex.lt 0 a)
    (hc : Interp.complex.lt 0 c)
    (h : PowerExt.complex.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    Interp.complex.lt 0 (a * c⁻¹) ∧ PowerExt.complex.powDefined z p ∧
      PowerExt.complex.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨c, hc', rfl⟩ : ∃ r : ℝ, 0 < r ∧ c = r := ⟨c.re, hc.2.2, Complex.ext rfl hc.2.1⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  have e1 : (a : ℂ) * ((c : ℂ) ^ 2)⁻¹ = ((a * (c ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have e2 : (a : ℂ) * (c : ℂ)⁻¹ = ((a * c⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [e1] at h ⊢
  rw [e2]
  generalize a * (c ^ 2)⁻¹ = r at *
  refine ⟨⟨rfl, rfl, Complex.zero_re ▸ mul_pos ha' (inv_pos.2 hc')⟩, ?_⟩
  rcases h with h | ⟨h0, k, hk⟩
  · have hw {w z : ℂ} (hs : z + w = 2 * c) (h : z * (r * w) ∈ Complex.slitPlane) :
        z ∈ Complex.slitPlane := by
      by_contra hz
      simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hz
      have h1 := congrArg Complex.re hs
      have h2 := congrArg Complex.im hs
      simp [hz.2] at h1 h2
      rw [Complex.mem_slitPlane_iff] at h
      simp [hz.2, h2] at h
      have : 0 ≤ r * w.re := mul_nonneg hr.le (by linarith [hz.1])
      nlinarith [mul_nonneg (neg_nonneg.2 hz.1) this]
    have h1 := hw (w := 2 * c - z) (z := z) (by ring) h
    have h2 := hw (w := z) (z := 2 * c - z) (by ring) (by convert h using 1; ring)
    refine ⟨Or.inl h1, Or.inl ?_⟩
    rw [Complex.mem_slitPlane_iff] at h2 ⊢
    simpa [hr, hr.ne'] using h2
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

theorem complex_signs (a d s : ℂ) (ha : Interp.complex.lt 0 a)
    (hd : Interp.complex.lt d 0) (hs : Interp.complex.lt 0 s) :
    Interp.complex.lt 0 (a ^ 2) ∧ Interp.complex.lt 0 (-(d * s⁻¹)) ∧
      a ≠ 0 ∧ d ≠ 0 ∧ s ≠ 0 := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨d, hd', rfl⟩ : ∃ r : ℝ, r < 0 ∧ d = r := ⟨d.re, hd.2.2, Complex.ext rfl hd.1⟩
  obtain ⟨s, hs', rfl⟩ : ∃ r : ℝ, 0 < r ∧ s = r := ⟨s.re, hs.2.2, Complex.ext rfl hs.2.1⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := Toolkit.section1_2_2_1_real_signs a d s ha' hd' hs'
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  exact ⟨⟨rfl, Complex.ofReal_im _, h1⟩, ⟨rfl, Complex.ofReal_im _, h2⟩,
    by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h5⟩

/-- A positive constant factor comes out of a power. -/
theorem real_posMul (r z p : ℝ) (hr : Interp.real.lt 0 r)
    (h : PowerExt.real.powDefined (r * z) p) : PowerExt.real.powDefined z p ∧
      PowerExt.real.pow (r * z) p = PowerExt.real.pow r p * PowerExt.real.pow z p ∧
      PowerExt.real.powDefined r⁻¹ (-p) ∧ PowerExt.real.pow r⁻¹ (-p) = PowerExt.real.pow r p := by
  simp only [Interp.real] at hr
  refine ⟨?_, ?_, Or.inl (inv_pos.2 hr), ?_⟩
  · rcases h with h | ⟨h0, k, hk⟩
    · exact Or.inl (pos_of_mul_pos_right h hr.le)
    · exact Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩
  · rcases h with h | ⟨h0, k, rfl⟩
    · exact Real.mul_rpow hr.le (pos_of_mul_pos_right h hr.le).le
    · simp only [PowerCalc.real.pow_int, mul_zpow]
  · change r⁻¹ ^ (-p) = r ^ p
    rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]

theorem complex_posMul (r z p : ℂ) (hr : Interp.complex.lt 0 r)
    (h : PowerExt.complex.powDefined (r * z) p) : PowerExt.complex.powDefined z p ∧
      PowerExt.complex.pow (r * z) p = PowerExt.complex.pow r p * PowerExt.complex.pow z p ∧
      PowerExt.complex.powDefined r⁻¹ (-p) ∧
      PowerExt.complex.pow r⁻¹ (-p) = PowerExt.complex.pow r p := by
  obtain ⟨r, hr', rfl⟩ : ∃ s : ℝ, 0 < s ∧ r = s := ⟨r.re, hr.2.2, Complex.ext rfl hr.2.1⟩
  have hz := right_ne_zero_of_mul (PowerCalc.complex.ne_zero _ _ h)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  have hs : (r : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hr')
  refine ⟨?_, ?_, Or.inl (by rw [← Complex.ofReal_inv]; exact Or.inl (by simpa using hr')), ?_⟩
  · rcases h with h | ⟨-, k, hk⟩
    · refine Or.inl ?_
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simpa [hr', hr'.ne'] using h
    · exact Or.inr ⟨hz, k, hk⟩
  · change ((r : ℂ) * z) ^ p = (r : ℂ) ^ p * z ^ p
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
      Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr' hz, ← Complex.exp_add,
      Complex.ofReal_log hr'.le]
    ring_nf
  · change ((r : ℂ)⁻¹) ^ (-p) = (r : ℂ) ^ p
    rw [Complex.inv_cpow _ _ (Complex.mem_slitPlane_iff_arg.1 hs).1, Complex.cpow_neg, inv_inv]

theorem real_product (e1 e2 f1 f2 y r : ℝ)
    (h1 : (∃ k, Interp.real.toInt? r = some k) ∨ Interp.real.lt 0 e1)
    (h2 : (∃ k, Interp.real.toInt? r = some k) ∨ Interp.real.lt 0 e2) (_ : e2 * f1 + e1 * f2 = 0)
    (d1 : PowerExt.real.powDefined (e1 + f1 * y) r) (d2 : PowerExt.real.powDefined (e2 + f2 * y) r)
      :
    PowerExt.real.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
      PowerExt.real.pow ((e1 + f1 * y) * (e2 + f2 * y)) r =
        PowerExt.real.pow (e1 + f1 * y) r * PowerExt.real.pow (e2 + f2 * y) r := by
  have n1 := PowerCalc.real.ne_zero _ _ d1
  have n2 := PowerCalc.real.ne_zero _ _ d2
  by_cases hr : ∃ k : ℤ, r = k
  · obtain ⟨k, rfl⟩ := hr
    simp only [PowerCalc.real.pow_int, mul_zpow, and_true]
    exact PowerCalc.real.int_defined _ k (mul_ne_zero n1 n2)
  · have p1 := d1.resolve_right fun h => hr h.2
    have p2 := d2.resolve_right fun h => hr h.2
    exact ⟨Or.inl (mul_pos p1 p2), Real.mul_rpow p1.le p2.le⟩

theorem complex_product (e1 e2 f1 f2 y r : ℂ)
    (h1 : (∃ k, Interp.complex.toInt? r = some k) ∨ Interp.complex.lt 0 e1)
    (h2 : (∃ k, Interp.complex.toInt? r = some k) ∨ Interp.complex.lt 0 e2)
    (h : e2 * f1 + e1 * f2 = 0)
    (d1 : PowerExt.complex.powDefined (e1 + f1 * y) r)
    (d2 : PowerExt.complex.powDefined (e2 + f2 * y) r) :
    PowerExt.complex.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
      PowerExt.complex.pow ((e1 + f1 * y) * (e2 + f2 * y)) r =
        PowerExt.complex.pow (e1 + f1 * y) r * PowerExt.complex.pow (e2 + f2 * y) r := by
  have n1 := PowerCalc.complex.ne_zero _ _ d1
  have n2 := PowerCalc.complex.ne_zero _ _ d2
  by_cases hr : ∃ k : ℤ, r = k
  · obtain ⟨k, rfl⟩ := hr
    simp only [PowerCalc.complex.pow_int, mul_zpow, and_true]
    exact PowerCalc.complex.int_defined _ k (mul_ne_zero n1 n2)
  have nr : ¬∃ k, Interp.complex.toInt? r = some k := fun ⟨k, hk⟩ =>
    hr ⟨k, (Interp.complex.toInt?_eq _ _).1 hk⟩
  have p1 := d1.resolve_right fun h => hr h.2
  have p2 := d2.resolve_right fun h => hr h.2
  obtain ⟨-, i1, q1⟩ := h1.resolve_left nr
  obtain ⟨-, i2, q2⟩ := h2.resolve_left nr
  simp only [Complex.zero_re] at q1 q2
  generalize hz : e1 + f1 * y = z at *
  generalize hw : e2 + f2 * y = w at *
  -- A positive combination of the two factors is a positive real, so their arguments have
  -- opposite signs and add up without wrapping around.
  have hs : e2 * z + e1 * w = 2 * e1 * e2 := by rw [← hz, ← hw]; linear_combination y * h
  have him : e2.re * z.im + e1.re * w.im = 0 := by
    simpa [i1, i2] using congrArg Complex.im hs
  have a1 := Complex.mem_slitPlane_iff_arg.1 p1
  have a2 := Complex.mem_slitPlane_iff_arg.1 p2
  have hsum : z.arg + w.arg ∈ Set.Ioo (-Real.pi) Real.pi := by
    have b1 := Complex.neg_pi_lt_arg z
    have b2 := Complex.neg_pi_lt_arg w
    have c1 := lt_of_le_of_ne (Complex.arg_le_pi z) a1.1
    have c2 := lt_of_le_of_ne (Complex.arg_le_pi w) a2.1
    rcases le_or_gt 0 z.im with hzi | hzi
    · have hwi : w.im ≤ 0 := by nlinarith [mul_nonneg q2.le hzi]
      have := Complex.arg_nonneg_iff.2 hzi
      rcases hwi.lt_or_eq with hwi | hwi
      · have := Complex.arg_neg_iff.2 hwi
        constructor <;> linarith
      · have hw0 : w.arg = 0 := by
          rw [Complex.arg_eq_zero_iff]
          exact ⟨((Complex.mem_slitPlane_iff.1 p2).resolve_right (by simp [hwi])).le, hwi⟩
        constructor <;> linarith
    · have hwi : 0 ≤ w.im := by nlinarith [mul_neg_of_pos_of_neg q2 hzi]
      have := Complex.arg_neg_iff.2 hzi
      have := Complex.arg_nonneg_iff.2 hwi
      constructor <;> linarith
  have hmem : z.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hsum.1, hsum.2.le⟩
  refine ⟨Or.inl (Complex.mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero n1 n2⟩), ?_⟩
  · rw [Complex.arg_mul n1 n2 hmem]
    exact hsum.2.ne
  · simp only [PowerExt.complex]
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero n1 n2), Complex.cpow_def_of_ne_zero n1,
      Complex.cpow_def_of_ne_zero n2, Complex.log_mul n1 n2 hmem, ← Complex.exp_add]
    ring_nf

theorem real_combine (u m n : ℝ) (k : ℤ) (hm : PowerExt.real.powDefined u m)
    (hn : PowerExt.real.powDefined u n) : PowerExt.real.powDefined u (m + n * k) ∧
    PowerExt.real.pow u (m + n * k) = PowerExt.real.pow u m * PowerExt.real.pow u n ^ k := by
  by_cases hu : 0 < u
  · exact ⟨Or.inl hu, (Real.rpow_add hu _ _).trans (by rw [Real.rpow_mul_intCast hu.le]; rfl)⟩
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  refine ⟨Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩, ?_⟩
  rw [← Int.cast_mul, ← Int.cast_add]
  simp only [PowerCalc.real.pow_int]
  rw [zpow_add₀ h0, zpow_mul]

theorem complex_combine (u m n : ℂ) (k : ℤ) (hm : PowerExt.complex.powDefined u m)
    (hn : PowerExt.complex.powDefined u n) : PowerExt.complex.powDefined u (m + n * k) ∧
    PowerExt.complex.pow u (m + n * k) =
      PowerExt.complex.pow u m * PowerExt.complex.pow u n ^ k := by
  refine ⟨?_, (Complex.cpow_add _ _ (PowerCalc.complex.ne_zero _ _ hm)).trans
    (by rw [mul_comm n, Complex.cpow_int_mul]; rfl)⟩
  by_cases hu : u ∈ Complex.slitPlane
  · exact Or.inl hu
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  exact Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_2_2_1.rule30 _root_.OSR.Rubi.S1_2_2_1.rule3 _root_.OSR.Rubi.S1_2_2_1.rule10
  _root_.OSR.Rubi.S1_2_2_1.rule11
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #9: `(d + e x^n)^q (a + c x^(2 n))^(-q)` when `c d^2 + a e^2 = 0`, `d > 0` and `c < 0`. -/
theorem r1221c9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r)
    (factors : ∀ a c z p : 𝕜, I.lt 0 a → I.lt 0 c →
      P.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p → I.lt 0 (a * c⁻¹) ∧
        P.powDefined z p ∧ P.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p)
    (posMul : ∀ r z p : 𝕜, I.lt 0 r → P.powDefined (r * z) p → P.powDefined z p ∧
      P.pow (r * z) p = P.pow r p * P.pow z p ∧ P.powDefined r⁻¹ (-p) ∧
        P.pow r⁻¹ (-p) = P.pow r p)
    (signs : ∀ a d s : 𝕜, I.lt 0 a → I.lt d 0 → I.lt 0 s → I.lt 0 (a ^ 2) ∧ I.lt 0 (-(d * s⁻¹)) ∧
      a ≠ 0 ∧ d ≠ 0 ∧ s ≠ 0) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body
      rule9.result rule9.integrals := by
  intro env hcs t hF
  simp [rule9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env
    "q" = q, env "u" = u, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hrel, hpq, ha, hd, hb⟩ := hcs
  obtain rfl : p = -q := by linear_combination hpq
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  obtain ⟨ha2, hr, ha0, hd0, hb2⟩ := signs d c (e ^ 2) ha hd hb
  have hs (x : 𝕜) (hx : P.powDefined x n) : a + c * P.pow x (2 * n) =
      -(c * (e ^ 2)⁻¹) * ((d + e * P.pow x n) * (d ^ 2 * (d ^ 2)⁻¹ * (2 * d -
        (d + e * P.pow x n)))) := by
    have key : a = -(d ^ 2 * c) * (e ^ 2)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hb2]
      linear_combination hrel
    have h1 := mul_inv_cancel₀ hb2
    rw [(Toolkit.section1_2_2_1_double combine hx).2, mul_inv_cancel₀ (pow_ne_zero 2 ha0), key]
    linear_combination -c * P.pow x n ^ 2 * h1
  have he (y : 𝕜) : d ^ 2 * (d ^ 2)⁻¹ * (2 * d - (d + e * y)) = d + -e * y := by
    rw [mul_inv_cancel₀ (pow_ne_zero 2 ha0)]
    ring
  have hm (x : 𝕜) (hx : P.powDefined x n) (hc : P.powDefined (a + c * P.pow x (2 * n)) (-q)) :
      P.powDefined (d + -e * P.pow x n) (-q) ∧ P.pow (a + c * P.pow x (2 * n)) (-q) =
        P.pow (-(c * (e ^ 2)⁻¹)) (-q) *
          (P.pow (d + e * P.pow x n) (-q) * P.pow (d + -e * P.pow x n) (-q)) := by
    rw [hs x hx] at hc ⊢
    obtain ⟨h1, h2, -⟩ := posMul _ _ _ hr hc
    obtain ⟨-, h3, h4⟩ := factors _ _ _ _ ha2 ha h1
    rw [he] at h4
    rw [h2, he, (product d d e (-e) _ (-q) (Or.inr ha) (Or.inr ha) (by ring) h3 h4).2]
    exact ⟨h4, rfl⟩
  have hB (y : 𝕜) : d + -(e * y) = d + -e * y := by ring
  simp only [hB]
  have hN0 := hN.self_of_nhds
  have hA0 := hA.self_of_nhds
  have hC0 := hC.self_of_nhds
  have hz := K.ne_zero _ _ hA0
  have hr1 : -(e ^ 2 * c⁻¹) = (-(c * (e ^ 2)⁻¹))⁻¹ := by
    rw [inv_neg, mul_inv, inv_inv]
    ring
  obtain ⟨-, -, h5, h6⟩ := posMul _ _ _ hr (hs t hN0 ▸ hC0)
  rw [neg_neg] at h5 h6
  have hc1 := (combine (d + e * P.pow t n) ((0 : ℤ) : 𝕜) q (-1) (K.int_defined _ 0 hz) hA0).2
  rw [K.pow_int, zpow_zero, one_mul, zpow_neg_one, Int.cast_zero, zero_add, Int.cast_neg,
    Int.cast_one, mul_neg_one] at hc1
  refine ⟨⟨hN, (hN.and hC).mono fun x h => (hm x h.1 h.2).1⟩, fun Φ h1 =>
    ⟨⟨Or.inl hd0, hr1 ▸ h5⟩, ?_⟩⟩
  convert h1.const_mul (P.pow (-(e ^ 2 * c⁻¹)) q) using 1
  rw [(hm t hN0 hC0).2, hr1, h6, hc1]
  have hU : P.pow (d + e * P.pow t n) q ≠ 0 := by
    intro h0
    have h1 := (combine (d + e * P.pow t n) q q (-1) hA0 hA0).2
    rw [show q + q * ((-1 : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) by push_cast; ring, K.pow_int, h0] at h1
    simp at h1
  field_simp

theorem rule9_fractional_real : rule9.HoldsF .real :=
  r1221c9_holdsF Interp.real PowerExt.real PowerCalc.real
    real_combine real_product real_factors real_posMul Toolkit.section1_2_2_1_real_signs

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  r1221c9_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    complex_combine complex_product complex_factors complex_posMul complex_signs

/-- The factors of #10 over `ℝ`: `c / e^2 < 0`, so they cannot both be negative. -/
theorem real_split (a c d e y p : ℝ) (hd : d ≠ 0) (he : e ≠ 0)
    (h1 : (∃ k, Interp.real.toInt? p = some k) ∨ Interp.real.lt 0 a)
    (h2 : (∃ k, Interp.real.toInt? p = some k) ∨ Interp.real.lt 0 d)
    (h3 : (∃ k, Interp.real.toInt? p = some k) ∨ Interp.real.lt c 0)
    (h : PowerExt.real.powDefined ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p) :
    PowerExt.real.powDefined (d + e * y) p ∧ PowerExt.real.powDefined (a * d⁻¹ + c * e⁻¹ * y) p ∧
      PowerExt.real.pow ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p =
        PowerExt.real.pow (d + e * y) p * PowerExt.real.pow (a * d⁻¹ + c * e⁻¹ * y) p := by
  have h0 := PowerCalc.real.ne_zero _ _ h
  by_cases hk : ∃ k, Interp.real.toInt? p = some k
  · obtain ⟨k, hk⟩ := hk
    obtain rfl := (Interp.real.toInt?_eq _ _).1 hk
    refine ⟨PowerCalc.real.int_defined _ k (left_ne_zero_of_mul h0),
      PowerCalc.real.int_defined _ k (right_ne_zero_of_mul h0), ?_⟩
    simp only [PowerCalc.real.pow_int, mul_zpow]
  · have ha := h1.resolve_left hk
    have hd1 := h2.resolve_left hk
    have hc := h3.resolve_left hk
    simp only [Interp.real] at ha hd1 hc
    have hm : 0 < (d + e * y) * (a * d⁻¹ + c * e⁻¹ * y) :=
      h.resolve_right fun ⟨_, k, hk'⟩ => hk ⟨k, (Interp.real.toInt?_eq _ _).2 hk'⟩
    have hz : 0 < d + e * y := by
      by_contra hz
      push Not at hz
      have e1 : a * d⁻¹ + c * e⁻¹ * y =
          a * d⁻¹ + (-c) * (e ^ 2)⁻¹ * d + (-c) * (e ^ 2)⁻¹ * (-(d + e * y)) := by
        field_simp; ring
      have h4 : 0 < (-c) * (e ^ 2)⁻¹ := mul_pos (by linarith) (by positivity)
      have : 0 ≤ a * d⁻¹ + c * e⁻¹ * y := by
        rw [e1]
        have := mul_nonneg h4.le (by linarith : 0 ≤ -(d + e * y))
        positivity
      linarith [mul_nonpos_of_nonpos_of_nonneg hz this]
    have hw := pos_of_mul_pos_right hm hz.le
    exact ⟨Or.inl hz, Or.inl hw, Real.mul_rpow hz.le hw.le⟩

omit [CharZero 𝕜] in
/-- #10: `a + b x^n + c x^(2 n) = (d + e x^n) (a / d + c x^n / e)` when `c d^2 - b d e + a e^2 =
  0`. -/
theorem r1221c10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (split' : ∀ a c d e y p : 𝕜, d ≠ 0 → e ≠ 0 → ((∃ k, I.toInt? p = some k) ∨ I.lt 0 a) →
      ((∃ k, I.toInt? p = some k) ∨ I.lt 0 d) → ((∃ k, I.toInt? p = some k) ∨ I.lt c 0) →
      P.powDefined ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p →
      P.powDefined (d + e * y) p ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * y) p ∧
        P.pow ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p =
          P.pow (d + e * y) p * P.pow (a * d⁻¹ + c * e⁻¹ * y) p) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions rule10_nondegenerate.body
      rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "u" = u, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hrel, h1, h2, h3, hd, he⟩ := hcs
  obtain ⟨⟨hN, hD⟩, -, hA⟩ := hF
  have split := fun y => split' a c d e y p hd he h1 h2 h3
  have eA (x : 𝕜) (hx : P.powDefined x n) : a + b * P.pow x n + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(Toolkit.section1_2_2_1_double combine hx).2]
    field_simp
    linear_combination -P.pow x n * hrel
  have hs (x : 𝕜) (h₁ : P.powDefined (d + e * P.pow x n) q)
      (h₂ : P.powDefined (d + e * P.pow x n) p) := by
    simpa using combine _ p q 1 h₂ h₁
  have hA' := (hN.and hA).mono fun x h => split (P.pow x n) (eA x h.1 ▸ h.2)
  refine ⟨⟨⟨hN, (hD.and hA').mono fun x h => (hs x h.1 h.2.1).1⟩, ⟨Or.inl hd, Or.inl he, hN⟩,
    hA'.mono fun x h => h.2.1⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [(hs t hD.self_of_nhds hA'.self_of_nhds.1).2, eA t hN.self_of_nhds,
    hA'.self_of_nhds.2.2]
  ring

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
  r1221c10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real
    real_combine real_split

omit [CharZero 𝕜] in
/-- #11: `a + c x^(2 n) = (d + e x^n) (a / d + c x^n / e)` when `c d^2 + a e^2 = 0`. -/
theorem r1221c11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r)
    (factors : ∀ a c z p : 𝕜, I.lt 0 a → I.lt 0 c →
      P.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p → I.lt 0 (a * c⁻¹) ∧
        P.powDefined z p ∧ P.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p) :
    AntiderivRecHoldsF I P "x" rule11_nondegenerate.conditions rule11_nondegenerate.body
      rule11_nondegenerate.result rule11_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule11_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env
    "q" = q, env "u" = u, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hrel, h1, h2, hd, he⟩ := hcs
  obtain ⟨⟨hN, hD⟩, -, hA⟩ := hF
  have split (y : 𝕜) (h : P.powDefined ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p) :
      P.powDefined (d + e * y) p ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * y) p ∧
        P.pow ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p =
          P.pow (d + e * y) p * P.pow (a * d⁻¹ + c * e⁻¹ * y) p := by
    by_cases hk : ∃ k, I.toInt? p = some k
    · obtain ⟨k, hk⟩ := hk
      obtain rfl := (I.toInt?_eq _ _).1 hk
      have h0 := K.ne_zero _ _ h
      refine ⟨K.int_defined _ k (left_ne_zero_of_mul h0),
        K.int_defined _ k (right_ne_zero_of_mul h0), ?_⟩
      simp only [K.pow_int, mul_zpow]
    · have ha := h1.resolve_left hk
      have hd1 := h2.resolve_left hk
      have hc : c = -(a * e ^ 2 * (d ^ 2)⁻¹) := by field_simp; linear_combination hrel
      have e1 : a * d⁻¹ + c * e⁻¹ * y = a * (d ^ 2)⁻¹ * (2 * d - (d + e * y)) := by
        rw [hc]; field_simp; ring
      have e2 : a * d⁻¹ + -(a * (d ^ 2)⁻¹) * (e * y) = a * d⁻¹ + c * e⁻¹ * y := by
        rw [hc]; field_simp
      rw [e1] at h
      obtain ⟨hq, d1, d2⟩ := factors a d (d + e * y) p ha hd1 h
      rw [← e1] at d2
      have h3 := (product d (a * d⁻¹) 1 (-(a * (d ^ 2)⁻¹)) (e * y) p (Or.inr hd1) (Or.inr hq)
        (by field_simp; ring) (by rwa [one_mul]) (by rwa [e2])).2
      rw [one_mul, e2] at h3
      exact ⟨d1, d2, h3⟩
  have eA (x : 𝕜) (hx : P.powDefined x n) : a + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(Toolkit.section1_2_2_1_double combine hx).2]
    field_simp
    linear_combination -P.pow x n * hrel
  have hs (x : 𝕜) (h₁ : P.powDefined (d + e * P.pow x n) q)
      (h₂ : P.powDefined (d + e * P.pow x n) p) := by
    simpa using combine _ p q 1 h₂ h₁
  have hA' := (hN.and hA).mono fun x h => split (P.pow x n) (eA x h.1 ▸ h.2)
  refine ⟨⟨⟨hN, (hD.and hA').mono fun x h => (hs x h.1 h.2.1).1⟩, ⟨Or.inl hd, Or.inl he, hN⟩,
    hA'.mono fun x h => h.2.1⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [(hs t hD.self_of_nhds hA'.self_of_nhds.1).2, eA t hN.self_of_nhds,
    hA'.self_of_nhds.2.2]
  ring

theorem rule11_nondegenerate_fractional_real : rule11_nondegenerate.HoldsF .real :=
  r1221c11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real
    real_combine real_product real_factors

theorem rule11_nondegenerate_fractional_complex : rule11_nondegenerate.HoldsF .complex :=
  r1221c11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    complex_combine complex_product complex_factors

/-- #3 with its nondegeneracy condition: at `a = n = u = 1`, `b = c = p = 0`, the integrand is `1`,
but the integral contains a power of `0`. -/
theorem rule3_nondegenerate_fractional_counterexample_real :
    ¬rule3_nondegenerate.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s =>
    if s = "a" ∨ s = "n" ∨ s = "u" then 1 else if s = "n2" then 2 else 0
  have hcs : ∀ c ∈ rule3_nondegenerate.conditions, CondF Interp.real PowerExt.real env c := by
    simp [rule3_nondegenerate, CondF, DefinedF, evalF,
      PowerExt.real, Interp.real, env]
    exact ⟨⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) rule3_nondegenerate.body := by
    have hn : ∀ᶠ x in 𝓝 (1 : ℝ), x ≠ 0 := eventually_ne_nhds one_ne_zero
    simp [rule3_nondegenerate, DefinedF, evalF,
      PowerExt.real, Interp.real, env,
      Function.update]
    exact ⟨hn.mono fun x h => Or.inr ⟨h, 1, by simp⟩, hn.mono fun x h => Or.inr ⟨h, 2, by simp⟩⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule3_nondegenerate, DefinedF, evalF,
      PowerExt.real, Interp.real, env,
      Function.update] at hI

/-- The same constants over `ℂ`. -/
theorem rule3_nondegenerate_fractional_counterexample_complex :
    ¬rule3_nondegenerate.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s =>
    if s = "a" ∨ s = "n" ∨ s = "u" then 1 else if s = "n2" then 2 else 0
  have hcs : ∀ c ∈ rule3_nondegenerate.conditions, CondF Interp.complex PowerExt.complex env
    c := by
    simp [rule3_nondegenerate, CondF, DefinedF, evalF,
      PowerExt.complex, Interp.complex, env]
    exact ⟨⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule3_nondegenerate.body := by
    have hn : ∀ᶠ x in 𝓝 (1 : ℂ), x ≠ 0 := eventually_ne_nhds one_ne_zero
    simp [rule3_nondegenerate, DefinedF, evalF,
      PowerExt.complex, Interp.complex, env,
      Function.update]
    exact ⟨hn.mono fun x h => Or.inr ⟨h, 1, by simp⟩, hn.mono fun x h => Or.inr ⟨h, 2, by simp⟩⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule3_nondegenerate, DefinedF, evalF,
      PowerExt.complex, Interp.complex, env,
      Function.update] at hI

/-- #10 over `ℂ`: at `a = d = n = u = 1`, `b = 2 i`, `c = -1`, `e = i`, `p = 1/2` and `q = 0`, the
  rule
claims `sqrt (z^2) = sqrt z * sqrt z` for `z = 1 + i x`, which fails at `z = -1 + i`. -/
theorem rule10_nondegenerate_fractional_counterexample_complex :
    ¬rule10_nondegenerate.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "b" then 2 * Complex.I else if s = "c" then -1 else
    if s = "e" then Complex.I else if s = "n2" then 2 else if s = "p" then 1 / 2 else
    if s = "q" then 0 else 1
  let t : ℂ := 1 + 2 * Complex.I
  have hI2 := Complex.I_mul_I
  have ht : t ≠ 0 := fun h => by simpa [t] using congrArg Complex.re h
  have hz : 1 + Complex.I * t = -1 + Complex.I := by simp only [t]; linear_combination 2 * hI2
  have hz0 : 1 + Complex.I * t ≠ 0 := fun h => by simpa [hz] using congrArg Complex.im h
  have hw : 1 + 2 * Complex.I * t + -t ^ 2 = -2 * Complex.I := by simp only [t]; ring
  have hcs : ∀ c ∈ rule10_nondegenerate.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [rule10_nondegenerate, CondF, DefinedF, evalF, env, PowerExt.complex, Interp.complex]
    exact ⟨Or.inl ⟨2, (intValue?_eq _ _).2 (by norm_num)⟩, by linear_combination -2 * hI2⟩
  have hF : ∀ᶠ v in 𝓝 t, DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule10_nondegenerate.body := by
    simp [rule10_nondegenerate, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
      Function.update]
    have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
    have hc : ContinuousAt (fun x : ℂ => 1 + Complex.I * x) t := by fun_prop
    have hc' : ContinuousAt (fun x : ℂ => 1 + 2 * Complex.I * x + -x ^ 2) t := by fun_prop
    exact ⟨⟨hx.mono fun x h => Or.inr ⟨h, 1, by simp⟩,
      (hc.eventually_ne hz0).mono fun x h => Or.inr ⟨h, 0, by simp⟩⟩,
      ⟨hx.mono fun x h => Or.inr ⟨h, 1, by simp⟩, hx.mono fun x h => Or.inr ⟨h, 2, by simp⟩⟩,
      (hc'.eventually (Complex.isOpen_slitPlane.eventually_mem
        (by change 1 + 2 * Complex.I * t + -t ^ 2 ∈ _; rw [hw]; simp
          [Complex.mem_slitPlane_iff]))).mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ rule10_nondegenerate.integrals,
      HasDerivAt (Φ i.1)
        (evalF Interp.complex PowerExt.complex (Function.update env "x" t) i.2) t := by
    refine ⟨fun _ v => evalF Interp.complex PowerExt.complex (Function.update env "x" t)
      ((rule10_nondegenerate.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have h1 := hΦ _ List.mem_cons_self
  have hG := ((h env hcs t hF).2 Φ hΦ).2
  simp [rule10_nondegenerate, evalF, recEnv, env, PowerExt.complex, Interp.complex,
    Function.update] at hG h1
  have he := hG.unique h1
  have hi : 1 + -(Complex.I ^ (-1 : ℂ) * t) = 1 + Complex.I * t := by
    rw [Complex.cpow_neg_one, Complex.inv_I]
    ring
  rw [hi, hw, hz, ← sq, Complex.cpow_ofNat_inv_pow] at he
  have hp : 0 ≤ ((-2 * Complex.I) ^ (2⁻¹ : ℂ)).re := by
    have ha : (Complex.log (-2 * Complex.I) * 2⁻¹).im = (-2 * Complex.I).arg / 2 := by
      rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]
      ring
    rw [Complex.cpow_def_of_ne_zero (by simp), Complex.exp_re, ha]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
    · linarith [Complex.neg_pi_lt_arg (-2 * Complex.I)]
    · linarith [Complex.arg_le_pi (-2 * Complex.I)]
  rw [he] at hp
  norm_num at hp

end

end OSR.Rubi.S1_2_2_1
