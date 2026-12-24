module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Rubi.C1.S1_1_2_3.Proofs1
public import OSR.Rubi.C1.S1_1_2_6.Proofs
public import OSR.Rubi.C1.S1_2_1_2.Proofs1
public import OSR.Rubi.C3.S3_1_2.Proofs
public import OSR.Rubi.C3.S3_2_2.Proofs
public import OSR.Rubi.C7.S7_3_6.Proofs1
public import OSR.Rubi.C7.S7_3_6.Proofs2
public import OSR.Rubi.C7.S7_3_7.Proofs1
public import OSR.Toolkit.MiscellaneousHyperbolic
public import OSR.Toolkit.Witnesses.InverseTangentSamples

@[expose] public section
noncomputable section

/-! Checks of rules (general): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem lp52LogBoundary_active (I : Interp K) (ok : I.lnDefined 1 ∧ I.ln 1=0)
    (fn : ∀ sh : Bool, I.fnDefined (if sh then .sinh else .cosh) 1) (sh : Bool)
    (nz : I.fn (if sh then .sinh else .cosh) 1 ≠ 0) :
    ∃ env, (∀ g∈(Lp52LogWeights.fixRule sh).conditions,g.Holds I env) ∧
       (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) (_root_.OSR.Lp52LogWeights.body sh)) ∧ eval I env (_root_.OSR.Lp52LogWeights.body sh) ≠ 0 := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  refine ⟨lp52LogBoundary_sample 1,?_,dom I ok fn sh 1,?_⟩
  · simp [Lp52LogWeights.fixRule,Cond.Holds,lp52LogBoundary_sample,Defined,eval,Lp52LogWeights.signed,one]
  · cases sh <;> simpa [lp52LogBoundary_sample,eval,zero,one,ok.2] using nz

abbrev ActiveAtOne (I : Interp K) (s : Bool) := ∃ env, (∀ g∈(Lp52LogWeights.fixRule s).conditions,g.Holds I env) ∧
  (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) (_root_.OSR.Lp52LogWeights.body s)) ∧ eval I env (_root_.OSR.Lp52LogWeights.body s)≠0

theorem active_real (s : Bool) : ActiveAtOne .real s := @lp52LogBoundary_active ℝ _ .real (by norm_num [Interp.real]) fr s (by
  cases s
  · exact (Real.cosh_pos 1).ne'
  · exact (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1)).ne')

theorem active_complex (s : Bool) : ActiveAtOne .complex s := @lp52LogBoundary_active ℂ _ .complex (by simp [Interp.complex]) fc s (by
  cases s
  · change Complex.cosh 1≠0
    simpa only [← Complex.ofReal_one,← Complex.ofReal_cosh, ne_eq, Complex.ofReal_eq_zero] using (Real.cosh_pos 1).ne'
  · change Complex.sinh 1 ≠ 0
    simpa only [← Complex.ofReal_one,← Complex.ofReal_sinh, ne_eq, Complex.ofReal_eq_zero] using
      (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1)).ne')

end

end OSR.Toolkit

namespace OSR.Lp49AlgebraKernels

end OSR.Lp49AlgebraKernels

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem cothRadicalPowerCorrected_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S7_3_7.rule22_correctedSign.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Rubi.S7_3_7.rule22_correctedSign.body) ∧
    eval Interp.real (Function.update env "x" t) Rubi.S7_3_7.rule22_correctedSign.body ≠ 0 := by
  refine ⟨(Rubi.S7_3_7.radialSample (-3) 1),2,?_,?_,?_⟩
  · norm_num [Rubi.S7_3_7.rule22_correctedSign,Rubi.S7_3_7.rule22,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [Rubi.S7_3_7.lp42HyperSamples_cothNear] with w h
    obtain ⟨pos,r,lo,hi⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [Rubi.S7_3_7.rule22_correctedSign,Rubi.S7_3_7.rule22,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,pos.ne',r.le,nz,sub_eq_add_neg] at lo hi r nz ⊢
    all_goals grind
  · norm_num [Rubi.S7_3_7.rule22_correctedSign,Rubi.S7_3_7.rule22,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,Rubi.S7_3_7.artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
    have h := Rubi.S7_3_7.artanh_half
    have h₂ := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem cothLogRootCorrected_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S7_3_7.rule20_correctedLogSign.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) Rubi.S7_3_7.rule20_correctedLogSign.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_3_7.rule20_correctedLogSign.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.env (-3) 1 1 (-12) 4,2,?_,?_,?_⟩
  · norm_num [Rubi.S7_3_7.rule20_correctedLogSign,Rubi.S7_3_7.rule20,Rubi.S7_3_7.env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [Rubi.S7_3_7.lp43HyperSamples_cothNear] with w h
    obtain ⟨pos,r,lo,hi⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [Rubi.S7_3_7.rule20_correctedLogSign,Rubi.S7_3_7.rule20,Rubi.S7_3_7.env,Defined,eval,Interp.real,sub_eq_add_neg] at *
    grind [Rubi.S7_3_7.artanh_nonzero,Real.artanh_eq_zero_iff]
  · have half := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [Rubi.S7_3_7.rule20_correctedLogSign,Rubi.S7_3_7.rule20,Rubi.S7_3_7.env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic

theorem atanhLinFixed_active : lp55AngleWitnesses_Active .real Rubi.S7_3_6.rule9_nondegenerate := sampleActive _ (by simp)

end

section
open OSR OSR.Calculus Filter Topology

theorem atanh_active (r : CRule) (hr : r=Rubi.S7_3_6.rule41_nondegenerate ∨ r=Rubi.S7_3_6.rule43_nondegenerate) :
    ∃ env : String → ℝ, (∀ g ∈ r.conditions, g.Holds .real env) ∧
      (∀ᶠ x in 𝓝 (0:ℝ), Defined .real (Function.update env r.x x) r.body) ∧
      eval .real (Function.update env r.x 0) r.body ≠ 0 := by
  refine ⟨Rubi.S7_3_6.exampleEnv 2,?_,Filter.Eventually.of_forall fun x => ?_,?_⟩ <;>
    rcases hr with h|h <;> subst r <;>
    norm_num [Rubi.S7_3_6.rule41_nondegenerate,Rubi.S7_3_6.rule43_nondegenerate,atanhExp,weightedAtanhExp,
      Cond.Holds,Defined,eval,Interp.real,Rubi.S7_3_6.exampleEnv,intValue_real_one,intValue_real_neg_one]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem withoutC (I : Interp K) :
    ¬ AntiderivHoldsUnder I "x" (lp53RepeatedQuadratic_quadratic.conditions ++ [Rubi.S1_2_1_2.nonresonance]) lp53RepeatedQuadratic_quadratic.body lp53RepeatedQuadratic_quadratic.result :=
  failsWith I _ (by norm_num [Rubi.S1_2_1_2.nonresonance, Cond.Holds, Defined, eval, lp53RepeatedQuadratic_sample])

def slope (p : K) (s : String) : K :=
  if s = "p" then p else if s = "e" ∨ s = "c" ∨ s = "m" then 1 else 0

theorem withoutResonance (I : Interp K) :
    ¬ AntiderivHoldsUnder I "x" (lp53RepeatedQuadratic_quadratic.conditions ++ [Rubi.S1_2_1_2.nonzeroC]) lp53RepeatedQuadratic_quadratic.body lp53RepeatedQuadratic_quadratic.result := by
  have h0 : I.toInt? (0 : K) = some 0 := by simpa using I.toInt?_cast 0
  have h1 : I.toInt? (1 : K) = some 1 := by simpa using I.toInt?_cast 1
  have h2 : I.toInt? (2 : K) = some 2 := by simpa using I.toInt?_cast 2
  have hm : I.toInt? (-1 : K) = some (-1) := by simpa using I.toInt?_cast (-1)
  apply not_antiderivHoldsUnder (slope (-1:K)) (1 : K)
  · norm_num [lp53RepeatedQuadratic_quadratic, Rubi.S1_2_1_2.nonzeroC, Cond.Holds, Defined, eval, slope, h0, h1, h2, hm]
  · have nz : ∀ᶠ v : K in 𝓝 1, v≠0 := isOpen_ne.mem_nhds one_ne_zero
    filter_upwards [nz] with v hv
    norm_num [lp53RepeatedQuadratic_quadratic, Defined, eval, slope, h0, h1, h2, hm,hv]
  · norm_num [lp53RepeatedQuadratic_quadratic, Defined, eval, slope, h0, h1, h2, hm]

theorem lp53QuadraticRepair_active (I : Interp K) :
    ∃ env, (∀ g∈Rubi.S1_2_1_2.rule2_nondegenerate.conditions,g.Holds I env) ∧
      (∀ᶠ v in 𝓝 (1:K), Defined I (Function.update env "x" v) Rubi.S1_2_1_2.rule2_nondegenerate.body) ∧
      eval I (Function.update env "x" 1) Rubi.S1_2_1_2.rule2_nondegenerate.body≠0 := by
  have h0 : I.toInt? (0 : K) = some 0 := by simpa using I.toInt?_cast 0
  have h1 : I.toInt? (1 : K) = some 1 := by simpa using I.toInt?_cast 1
  have h2 : I.toInt? (2 : K) = some 2 := by simpa using I.toInt?_cast 2
  have hm : I.toInt? (-1 : K) = some (-1) := by simpa using I.toInt?_cast (-1)
  refine ⟨slope 0, ?_, ?_, ?_⟩
  · norm_num [Rubi.S1_2_1_2.rule2_nondegenerate, lp53RepeatedQuadratic_quadratic, Rubi.S1_2_1_2.nonzeroC, Rubi.S1_2_1_2.nonresonance, Cond.Holds, Defined, eval, slope, h0, h1, h2, hm]
  · filter_upwards with v
    norm_num [Rubi.S1_2_1_2.rule2_nondegenerate, lp53RepeatedQuadratic_quadratic, Defined, eval, slope, h0, h1, h2, hm]
  · norm_num [Rubi.S1_2_1_2.rule2_nondegenerate, lp53RepeatedQuadratic_quadratic, eval, slope, h0, h1, h2]

end

section
open OSR OSR.Calculus Filter Topology

theorem applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ c ∈ Rubi.S1_1_2_6.rule7_nondegenerate.conditions, c.Holds .real env) ∧
    (∀ᶠ z in 𝓝 t, Defined .real (Function.update env "x" z) Rubi.S1_1_2_6.rule7_nondegenerate.body) ∧
    eval .real (Function.update env "x" t) Rubi.S1_1_2_6.rule7_nondegenerate.body ≠ 0 := by
  refine ⟨Rubi.S1_1_2_6.sample 1 2 1,1,?_,(Rubi.S1_1_2_6.active 1 2 1 (by norm_num)).2⟩
  norm_num [Rubi.S1_1_2_6.rule7_nondegenerate,Rubi.S1_1_2_6.rule7,Rubi.S1_1_2_6.sample,Cond.Holds,Defined,eval,Interp.real]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem fixedActive (I : Interp K) : lp55QuadraticWitnesses_Active I Rubi.S1_1_2_3.rule20_nondegenerate := by
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  refine ⟨Rubi.S1_1_2_3.coeff 1 0 0,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_3.rule20_nondegenerate,lp55QuadraticRules_affine,Rubi.S1_1_2_3.coeff,Cond.Holds,Defined,eval]
  · filter_upwards with v
    projectNum [Rubi.S1_1_2_3.rule20_nondegenerate,lp55QuadraticRules_affine,Rubi.S1_1_2_3.coeff,Defined,eval,one,two]
  · projectNum [Rubi.S1_1_2_3.rule20_nondegenerate,lp55QuadraticRules_affine,Rubi.S1_1_2_3.coeff,eval,one,two]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic

theorem affineFixed_active_real : lp55QuadraticWitnesses_Active .real Rubi.S1_1_2_3.rule20_nondegenerate := fixedActive .real

theorem affineFixed_active_complex : lp55QuadraticWitnesses_Active .complex Rubi.S1_1_2_3.rule20_nondegenerate := fixedActive .complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem pair_active : lp55QuadraticWitnesses_Active .real pair := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using intValue_real_intCast 2
  have one : intValue? (1:ℝ)=some 1 := by simpa using intValue_real_intCast 1
  refine ⟨Rubi.S1_1_2_3.coeff 0 0 0,?_,?_,?_⟩
  · projectNum [pair,Rubi.S1_1_2_3.coeff,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards with v
    projectNum [pair,Rubi.S1_1_2_3.coeff,Defined,eval,Interp.real,one,two]
  · projectNum [pair,Rubi.S1_1_2_3.coeff,eval,Interp.real,one,two]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r3_real : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S3_2_2.rule3_nondegenerate env (-1) := by
  let env : String → ℝ := fun k => if k="c" ∨ k="h" then 2 else if k="q" then -3 else if k="n" ∨ k="p" then 0 else 1
  have im3 : intValue? (-3:ℝ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S3_2_2.rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.real,env,im3,im,iz,io,i2]
  · have hb : ∀ᶠ v in 𝓝 ((-1):ℝ), 2+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 2+((-1):ℝ)≠0)
    filter_upwards [hb] with v hq
    rnorm [Rubi.S3_2_2.rule3_nondegenerate,Defined,eval,Interp.real,env,im3,im,iz,io,i2,hq]

theorem r3_complex : ∃ env : String → ℂ, finalAlgWitness_Admits Interp.complex Rubi.S3_2_2.rule3_nondegenerate env 0 := by
  let env : String → ℂ := fun k => if k="c" ∨ k="h" then 2 else if k="e" then -1 else if k="m" ∨ k="q" ∨ k="A" then 0 else 1
  have im3 : intValue? (-3:ℂ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℂ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S3_2_2.rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.complex,env,im3,im,iz,io,i2]
  · have ha : ∀ᶠ v in 𝓝 (0:ℂ), 1+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℂ)≠0)
    have hb : ∀ᶠ v in 𝓝 (0:ℂ), 2+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 2+(0:ℂ)≠0)
    filter_upwards [ha,hb] with v hp hq
    rnorm [Rubi.S3_2_2.rule3_nondegenerate,Defined,eval,Interp.complex,env,im3,im,iz,io,i2,hp,hq]

theorem r4_real : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S3_2_2.rule4_nondegenerate_proposal env 0 := by
  let env : String → ℝ := fun k => if k="c" ∨ k="h" then 2 else if k="mn" then -1 else if k="m" ∨ k="q" then 0 else 1
  have im3 : intValue? (-3:ℝ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S3_2_2.rule4_nondegenerate_proposal,rubi322r4Nondeg,Cond.Holds,Defined,eval,Interp.real,env,im3,im,iz,io,i2]
  · have ha : ∀ᶠ v in 𝓝 (0:ℝ), 0<1+v := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : 0<1+(0:ℝ)))
    have hb : ∀ᶠ v in 𝓝 (0:ℝ), 0<2+v := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : 0<2+(0:ℝ)))
    filter_upwards [ha,hb] with v hp hq
    have hn := hq.ne'
    have hpos := mul_pos hp (inv_pos.mpr hq)
    rnorm [Rubi.S3_2_2.rule4_nondegenerate_proposal,rubi322r4Nondeg,Defined,eval,Interp.real,env,im3,im,iz,io,i2,hp,hq,hpos,hn]

theorem r5_real : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S3_2_2.rule5_nondegenerate_proposal env (-1) := by
  let env : String → ℝ := fun k => if k="c" ∨ k="h" then 2 else if k="q" then -3 else if k="n" ∨ k="p" then 0 else 1
  have im3 : intValue? (-3:ℝ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S3_2_2.rule5_nondegenerate_proposal,rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.real,env,im3,im,iz,io,i2]
  · have hb : ∀ᶠ v in 𝓝 ((-1):ℝ), 2+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 2+((-1):ℝ)≠0)
    filter_upwards [hb] with v hq
    rnorm [Rubi.S3_2_2.rule5_nondegenerate_proposal,rubi322r5Nondeg,Defined,eval,Interp.real,env,im3,im,iz,io,i2,hq]

theorem r5_complex : ∃ env : String → ℂ, finalAlgWitness_Admits Interp.complex Rubi.S3_2_2.rule5_nondegenerate_proposal env (-1) := by
  let env : String → ℂ := fun k => if k="c" ∨ k="h" then 2 else if k="q" then -3 else if k="n" ∨ k="p" then 0 else 1
  have im3 : intValue? (-3:ℂ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℂ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S3_2_2.rule5_nondegenerate_proposal,rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.complex,env,im3,im,iz,io,i2]
  · have hb : ∀ᶠ v in 𝓝 ((-1):ℂ), 2+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 2+((-1):ℂ)≠0)
    filter_upwards [hb] with v hq
    rnorm [Rubi.S3_2_2.rule5_nondegenerate_proposal,rubi322r5Nondeg,Defined,eval,Interp.complex,env,im3,im,iz,io,i2,hq]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- Pending a maintainer decision on children of already-strengthened rules. -/
def powerLogLinearNondegConstant : CRule := { Rubi.S3_1_2.rule4_powerLogLinearNondegenerate with
  id := Rubi.S3_1_2.rule4_powerLogLinearNondegenerate.id ++ "_constant_log_term"
  conditions := Rubi.S3_1_2.rule4_powerLogLinearNondegenerate.conditions ++ [constantLogTerm] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_add_one _root_.OSR.Toolkit.intValue_complex_intCast
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem powerLogLinearNondegConstant_complex : powerLogLinearNondegConstant.Holds .complex := by
  intro env guards t source
  have c := guards constantLogTerm (by simp [powerLogLinearNondegConstant])
  simp [constantLogTerm,Cond.Holds,Defined,eval,Interp.complex] at c
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have gm := guards (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [powerLogLinearNondegConstant,Rubi.S3_1_2.rule4_powerLogLinearNondegenerate])
  norm_num [Cond.Holds,eval,Defined,Interp.complex] at gm
  rcases hm : intValue? (env "m") with _ | k
  · have hh := source.self_of_nhds
    simp [powerLogLinearNondegConstant,Rubi.S3_1_2.rule4_powerLogLinearNondegenerate,Defined,eval,Interp.complex,hm] at hh
  rcases hn : intValue? (env "n") with _ | j
  · have hh := source.self_of_nhds
    simp [powerLogLinearNondegConstant,Rubi.S3_1_2.rule4_powerLogLinearNondegenerate,Defined,eval,Interp.complex,hn] at hh
  have mk := (intValue?_eq _ _).1 hm
  have nj := (intValue?_eq _ _).1 hn
  have incr : intValue? (env "m"+1)=some (k+1) := (intValue?_eq _ _).2 (by rw [mk]; push_cast; ring)
  have hmk : (k:ℂ)+1 ≠ 0 := by simpa [mk] using gm.2
  have hd := gm.1
  have ht := source.self_of_nhds
  norm_num [powerLogLinearNondegConstant,Rubi.S3_1_2.rule4_powerLogLinearNondegenerate,Defined,eval,Interp.complex,hm,hn] at ht
  have base : env "d"*t ≠ 0 ∨ 0 ≤ k := by
    by_cases h : k < 0
    · exact Or.inl (mul_ne_zero hd (by grind))
    · exact Or.inr (by omega)
  constructor
  · filter_upwards [source] with v hv
    norm_num [powerLogLinearNondegConstant,Rubi.S3_1_2.rule4_powerLogLinearNondegenerate,Defined,eval,Interp.complex,im,i2,hm,hn,incr,gm.1,gm.2] at hv ⊢
    grind
  · rcases c with hb | hz
    · have h := hasDerivAt_power_primitive (env "d") t (env "a") k hd hmk base
      simpa [powerLogLinearNondegConstant,Rubi.S3_1_2.rule4_powerLogLinearNondegenerate,eval,Interp.complex,im,i2,hm,hn,incr,hb,mk] using h
    · have j0 : j=0 := by exact_mod_cast (hz.symm.trans nj).symm
      subst j
      have h := hasDerivAt_power_primitive (env "d") t (env "a"+env "b"*Complex.log (env "c")) k hd hmk base
      simpa [powerLogLinearNondegConstant,Rubi.S3_1_2.rule4_powerLogLinearNondegenerate,eval,Interp.complex,im,i2,hm,hn,incr,hz,mk] using h

end

end OSR.Toolkit
