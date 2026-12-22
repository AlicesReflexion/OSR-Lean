module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Rubi.C1.S1_1_2_3.Proofs1
public import OSR.Rubi.C1.S1_1_2_6.Proofs
public import OSR.Rubi.C1.S1_2_1_2.Proofs1
public import OSR.Rubi.C3.S3_1_2.Proofs
public import OSR.Rubi.C3.S3_2_2.Proofs
public import OSR.Rubi.C4.S4_1_2_2.Proofs1
public import OSR.Rubi.C7.S7_3_6.Proofs1
public import OSR.Rubi.C7.S7_3_6.Proofs2
public import OSR.Rubi.C7.S7_3_7.Proofs1
public import OSR.Toolkit.MiscellaneousHyperbolic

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

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

/-- Environment slots v and Fx can vary with the argument along with the
weight u. A locally constant coefficient suffices for the transformed primitive. -/
theorem varying_recurrence {K : Type} [NontriviallyNormedField K] {I : Interp K}
    {cs : List Cond} {F H C : Expr} (cert : WeightedStep I cs F H C)
    (ρ : K → String → K) (U : K → K) (t L : K)
    (gs : ∀ᶠ z in 𝓝 t, ∀ c ∈ cs, c.Holds I (ρ z))
    (src : ∀ᶠ z in 𝓝 t, Defined I (weightedEnv (ρ z) z (U z)) F)
    (coeff : ∀ᶠ z in 𝓝 t, eval I (ρ z) C=L) :
    (∀ᶠ z in 𝓝 t, Defined I (ρ z) C ∧ Defined I (weightedEnv (ρ z) z (U z)) H) ∧
    ∀ Φ : K → K, HasDerivAt Φ (eval I (weightedEnv (ρ t) t (U t)) H) t →
      HasDerivAt (fun z=>eval I (ρ z) C*Φ z) (eval I (weightedEnv (ρ t) t (U t)) F) t := by
  refine ⟨?_,?_⟩
  · filter_upwards [gs,src] with z g s
    exact ⟨(cert _ g _ _ s).1,(cert _ g _ _ s).2.1⟩
  · intro Φ deriv
    rw [(cert _ gs.self_of_nhds _ _ src.self_of_nhds).2.2,coeff.self_of_nhds]
    exact (deriv.const_mul L).congr_of_eventuallyEq (coeff.mono (fun z h=> congrArg (fun y=> y * Φ z) h))

end

end OSR.Lp49AlgebraKernels

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def lp54AngleDomains_Active {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ g ∈ r.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" 1) r.body ≠ 0

def lp54AngleDomains_sample {K : Type} [OfNat K 2] [One K] [Zero K] (s : String) : K :=
  if s="c" then 2 else if s="a" ∨ s="u" then 1 else 0

theorem realSamples (r : CRule) (hr : r=Rubi.S5_3_6.rule78 ∨ r=Rubi.S5_3_7.rule12 ∨ r=Rubi.S7_3_6.rule88 ∨ r=Rubi.S7_3_7.rule12) :
    lp54AngleDomains_Active .real r := by
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using intValue_real_intCast (-1)
  have zero : intValue? (0:ℝ)=some 0 := by simpa using intValue_real_intCast 0
  rcases hr with h|h|h|h <;> subst r <;> refine ⟨lp54AngleDomains_sample, ?_, ?_, ?_⟩ <;>
    first | (filter_upwards with z; norm_num [Rubi.S5_3_6.rule78,Rubi.S5_3_7.rule12,Rubi.S7_3_6.rule88,Rubi.S7_3_7.rule12,Defined,eval,lp54AngleDomains_sample,Interp.real,neg,zero])
          | norm_num [Rubi.S5_3_6.rule78,Rubi.S5_3_7.rule12,Rubi.S7_3_6.rule88,Rubi.S7_3_7.rule12,Defined,eval,lp54AngleDomains_sample,Interp.real,neg,zero]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def next2Samples_Admissible (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ h ∈ r.conditions, h.Holds Interp.real env) ∧
  ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) r.body

def finalAlgWitness_Admits {K : Type} [NontriviallyNormedField K] (I : Interp K) (R : CRule) (env : String → K) (t : K) : Prop :=
  (∀ g ∈ R.conditions, g.Holds I env) ∧ ∀ᶠ v in 𝓝 t, Defined I (Function.update env R.x v) R.body

def _root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample {R : Type} [Field R] (phase : R) (k : String) : R :=
  if k = "n2" then 2 else if k = "d" then phase else 1

def finalScaledAngleWitness_Feasible {R : Type} [NontriviallyNormedField R] (I : Interp R) (r : CRule)
    (env : String → R) (t : R) : Prop :=
  (∀ c ∈ r.conditions, c.Holds I env) ∧
    ∀ᶠ w in 𝓝 t, Defined I (Function.update env "x" w) r.body

theorem sample13 (R : Type) [NontriviallyNormedField R] [CharZero R] (I : Interp R)
    (phase : R) (near : ∀ᶠ w in 𝓝 phase, I.tanDefined w) :
    finalScaledAngleWitness_Feasible I Rubi.S4_3_9.rule19_nondegenerate (_root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample phase) 0 := by
  have it := (I.toInt?_eq (2:R) 2).2 (by norm_num)
  have io := (I.toInt?_eq (1:R) 1).2 (by norm_num)
  constructor
  · norm_num [Rubi.S4_3_9.rule19_nondegenerate, Cond.Holds, Defined, eval, _root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample,it,io]
  · have near0 : ∀ᶠ w in 𝓝 (0:R), I.tanDefined (phase+w) := by
      have c : Tendsto (fun w:R => phase+w) (𝓝 0) (𝓝 phase) := by
        have cont : ContinuousAt (fun w:R => phase+w) 0 := continuousAt_const.add continuousAt_id
        simpa using cont.tendsto
      exact c.eventually near
    filter_upwards [near0] with w hw
    norm_num [Rubi.S4_3_9.rule19_nondegenerate,Defined,eval,_root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample,it,io,hw]

theorem sample14 (R : Type) [NontriviallyNormedField R] [CharZero R] (I : Interp R)
    (phase : R) (near : ∀ᶠ w in 𝓝 phase, (I.fnDefined .cot) w) :
    finalScaledAngleWitness_Feasible I Rubi.S4_3_9.rule20_nondegenerate (_root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample phase) 0 := by
  have it := (I.toInt?_eq (2:R) 2).2 (by norm_num)
  have io := (I.toInt?_eq (1:R) 1).2 (by norm_num)
  constructor
  · norm_num [Rubi.S4_3_9.rule20_nondegenerate, Cond.Holds, Defined, eval, _root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample,it,io]
  · have near0 : ∀ᶠ w in 𝓝 (0:R), (I.fnDefined .cot) (phase+w) := by
      have c : Tendsto (fun w:R => phase+w) (𝓝 0) (𝓝 phase) := by
        have cont : ContinuousAt (fun w:R => phase+w) 0 := continuousAt_const.add continuousAt_id
        simpa using cont.tendsto
      exact c.eventually near
    filter_upwards [near0] with w hw
    norm_num [Rubi.S4_3_9.rule20_nondegenerate,Defined,eval,_root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample,it,io,hw]

end

section
open OSR OSR.Calculus Filter Topology

theorem realNear : ∀ᶠ w:ℝ in 𝓝 1, 0<w ∧ w≠0 ∧ 0<2*w ∧
    -1 < (2*w)⁻¹ ∧ (2*w)⁻¹ < 1 := by
  filter_upwards [eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)] with w hw
  have pos : 0<w := by linarith
  have hp : 1<2*w := by linarith
  have hq : 0<(2*w)⁻¹ := by positivity
  exact ⟨pos,pos.ne',by linarith,by linarith,inv_lt_one_of_one_lt₀ hp⟩

end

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
open OSR OSR.Calculus Filter Topology

theorem bounds {u:ℝ} (h:1<u) : u≠0 ∧ -1<u⁻¹ ∧ u⁻¹<1 := by
  have pos : 0 < u := by linarith
  exact ⟨pos.ne',by have := inv_pos.mpr pos; linarith,inv_lt_one_of_one_lt₀ h⟩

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

def lp55AngleWitnesses_Active (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ g∈r.conditions,g.Holds I env) ∧
    (∀ᶠ v in 𝓝 (1:K), Defined I (Function.update env "x" v) r.body) ∧
    eval I (Function.update env "x" 1) r.body ≠ 0

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem sampleActive (r : CRule)
    (hr : r=Rubi.S5_3_6.rule7_nondegenerate ∨ r=Rubi.S5_3_6.rule32 ∨ r=Rubi.S7_3_6.rule9_nondegenerate ∨ r=Rubi.S7_3_6.rule36) : lp55AngleWitnesses_Active .real r := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using (intValue?_eq (2:ℝ) 2).2 (by norm_num)
  have one : intValue? (1:ℝ)=some 1 := (intValue?_eq ..).2 (by norm_num)
  have neg : intValue? (-1:ℝ)=some (-1) := (intValue?_eq ..).2 (by norm_num)
  refine ⟨Rubi.S5_3_6.setting 1,?_,?_,?_⟩
  · rcases hr with h|h|h|h <;> subst r <;> projectNum [Rubi.S5_3_6.rule7_nondegenerate,Rubi.S5_3_6.rule7,Rubi.S5_3_6.rule32,Rubi.S7_3_6.rule9_nondegenerate,Rubi.S7_3_6.rule9,Rubi.S7_3_6.rule36,Rubi.S5_3_6.setting,Defined,Cond.Holds,eval,Interp.real,two,one]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    rcases hr with h|h|h|h <;> subst r <;> projectNum [Rubi.S5_3_6.rule7_nondegenerate,Rubi.S5_3_6.rule7,Rubi.S5_3_6.rule32,Rubi.S7_3_6.rule9_nondegenerate,Rubi.S7_3_6.rule9,Rubi.S7_3_6.rule36,Rubi.S5_3_6.setting,Defined,eval,Interp.real,neg,two,one,hv]
  · rcases hr with h|h|h|h <;> subst r <;> projectNum [Rubi.S5_3_6.rule7_nondegenerate,Rubi.S5_3_6.rule7,Rubi.S5_3_6.rule32,Rubi.S7_3_6.rule9_nondegenerate,Rubi.S7_3_6.rule9,Rubi.S7_3_6.rule36,Rubi.S5_3_6.setting,Defined,eval,Interp.real,neg,two,one]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic

theorem atanLinFixed_active : lp55AngleWitnesses_Active .real Rubi.S5_3_6.rule7_nondegenerate := sampleActive _ (by simp)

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
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology
local macro "defined_at" r:ident base:ident env:ident interp:ident : tactic =>
  `(tactic| norm_num [$r:ident, $base:ident, $env:ident, $interp:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval,
    recEnv, Real.sin_pi_div_two, Real.sqrt_pos])

theorem rubi_4_1_12_r83_refuted_complex : ¬ Rubi.S4_1_12.rule95.Holds .complex := by
  apply Rubi.S4_1_12.badOutput Interp.complex Rubi.S4_1_12.rule95 Rubi.S4_1_12.sineEnv 1
  · intro i hi
    simp only [Rubi.S4_1_12.rule95, rubi4112r83, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · defined_at Rubi.S4_1_12.rule95 rubi4112r83 Rubi.S4_1_12.sineEnv Interp.complex
  · apply Eventually.of_forall
    intro w
    defined_at Rubi.S4_1_12.rule95 rubi4112r83 Rubi.S4_1_12.sineEnv Interp.complex
  · intro Φ
    defined_at Rubi.S4_1_12.rule95 rubi4112r83 Rubi.S4_1_12.sineEnv Interp.complex

theorem rubi_4_1_12_r84_refuted_complex : ¬ Rubi.S4_1_12.rule96.Holds .complex := by
  apply Rubi.S4_1_12.badOutput Interp.complex Rubi.S4_1_12.rule96 Rubi.S4_1_12.sineEnv 1
  · intro i hi
    simp only [Rubi.S4_1_12.rule96, rubi4112r84, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · defined_at Rubi.S4_1_12.rule96 rubi4112r84 Rubi.S4_1_12.sineEnv Interp.complex
  · apply Eventually.of_forall
    intro w
    defined_at Rubi.S4_1_12.rule96 rubi4112r84 Rubi.S4_1_12.sineEnv Interp.complex
  · intro Φ
    defined_at Rubi.S4_1_12.rule96 rubi4112r84 Rubi.S4_1_12.sineEnv Interp.complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one
open OSR OSR.Calculus Filter Topology
local macro "defined_at" r:ident base:ident env:ident interp:ident : tactic =>
  `(tactic| norm_num [$r:ident, $base:ident, $env:ident, $interp:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval,
    recEnv, Real.sin_pi_div_two, Real.sqrt_pos])

theorem rubi_4_1_2_2_r3_refuted_complex : ¬ Rubi.S4_1_2_2.rule3_listRule3.Holds .complex := by
  apply Rubi.S4_1_12.badOutput Interp.complex Rubi.S4_1_2_2.rule3_listRule3 Rubi.S4_1_2_2.cosineEnv 1
  · intro i hi
    simp only [Rubi.S4_1_2_2.rule3_listRule3, rubi4122r3, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · defined_at Rubi.S4_1_2_2.rule3_listRule3 rubi4122r3 Rubi.S4_1_2_2.cosineEnv Interp.complex
  · apply Eventually.of_forall
    intro w
    defined_at Rubi.S4_1_2_2.rule3_listRule3 rubi4122r3 Rubi.S4_1_2_2.cosineEnv Interp.complex
  · intro Φ
    defined_at Rubi.S4_1_2_2.rule3_listRule3 rubi4122r3 Rubi.S4_1_2_2.cosineEnv Interp.complex

end

section
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic

def inverseSample (sgn : ℤ) (key : String) : ℝ :=
  if key="e" then sgn else if key="e2" then -1 else 1

def finalInverseExamples_Feasible (r : CRule) (ρ : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds Interp.real ρ) ∧
    ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update ρ "x" v) r.body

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

def lp55QuadraticWitnesses_Active (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ g∈r.conditions,g.Holds I env) ∧
    (∀ᶠ v in 𝓝 (1:K), Defined I (Function.update env "x" v) r.body) ∧
    eval I (Function.update env "x" 1) r.body ≠ 0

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
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
variable {K : Type} [NontriviallyNormedField K]
open Filter Topology

/-- Wildcards may vary with x. The guard and the source domain are checked
pointwise in the same environment. -/
def Varying (r : CRule) : Prop :=
  ∀ (ρ : ℝ → String → ℝ) (U : ℝ → ℝ) (t : ℝ),
    (∀ᶠ z in 𝓝 t, ∀ c ∈ r.conditions, c.Holds Interp.real (ρ z)) →
    (∀ᶠ z in 𝓝 t, Defined Interp.real (weightedEnv (ρ z) z (U z)) r.body) →
    (∀ᶠ z in 𝓝 t, Defined Interp.real (weightedEnv (ρ z) z (U z)) r.integrals[0]!.2) ∧
    ∀ Φ : ℝ → ℝ, HasDerivAt Φ (eval Interp.real (weightedEnv (ρ t) t (U t)) r.integrals[0]!.2) t →
      HasDerivAt Φ (eval Interp.real (weightedEnv (ρ t) t (U t)) r.body) t

theorem varying (r : CRule)
    (step : WeightedStep Interp.real r.conditions r.body r.integrals[0]!.2 (.int 1)) :
    Varying r := by
  intro ρ U t gs src
  have result := varying_recurrence step ρ U t 1 gs src (Eventually.of_forall (fun _ => by simp [eval]))
  simpa [Defined,eval] using result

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
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 OSR.NextInv Filter Topology
open Lean.Parser.Tactic

def finalTrigPowersWitness_Feasible (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) r.body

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

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def nextMiscWitnesses_Admissible {K : Type} [NontriviallyNormedField K] (I : Interp K) (R : CRule) : Prop :=
  ∃ env : String → K, (∀ g ∈ R.conditions, g.Holds I env) ∧
    ∃ t : K, ∀ᶠ w in 𝓝 t, Defined I (Function.update env "x" w) R.body

def finalExamples_Admits {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (ρ : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions, c.Holds I ρ) ∧ ∀ᶠ w in 𝓝 t, Defined I (Function.update ρ r.x w) r.body

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31yreal : String → ℝ
  | "m" => 0
  | "n" => 2
  | _ => 1

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1real : String → ℝ
  | _ => 1

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p479r49real : String → ℝ
  | "a" => 0
  | _ => 1

end

end OSR.Toolkit
