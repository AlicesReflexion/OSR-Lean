module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Rubi.C5.S5_3_2.Proofs
public import OSR.Rubi.C5.S5_3_4.Proofs1
public import OSR.Rubi.C5.S5_3_7.Proofs2
public import OSR.Rubi.C5.S5_3_7.Proofs3
public import OSR.Toolkit.Witnesses.General

@[expose] public section
noncomputable section

/-! Checks of rules (inverse tangent): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def weighted (s : String) : ℝ :=
  if s="n" then -1 else if s="p" then 2 else if s="a" ∨ s="c" then 1 else 0

theorem cotExp_active : lp54AngleDomains_Active .real Rubi.S5_3_6.rule78 := realSamples _ (by simp)

theorem cotPower_active : lp54AngleDomains_Active .real Rubi.S5_3_7.rule12 := realSamples _ (by simp)

theorem cotWeighted_active : lp54AngleDomains_Active .real Rubi.S5_3_2.rule16 := by
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using intValue_real_intCast (-1)
  have zero : intValue? (0:ℝ)=some 0 := by simpa using intValue_real_intCast 0
  have two : intValue? (2:ℝ)=some 2 := by simpa using intValue_real_intCast 2
  refine ⟨weighted,?_,?_,?_⟩
  · norm_num [Rubi.S5_3_2.rule16,weighted,Cond.Holds,Defined,eval,Interp.real,two,neg]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with z hz
    norm_num [Rubi.S5_3_2.rule16,weighted,Defined,eval,Interp.real,neg,zero,two,hz]
  · norm_num [Rubi.S5_3_2.rule16,weighted,eval,Interp.real,neg,zero,two]

noncomputable def _root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot (z : ℝ) : ℝ := if z = 0 then Real.pi/2 else Real.arctan z⁻¹

noncomputable def _root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeResidual (y c : ℝ) : Option ℝ :=
  if c=0 then none else some (Real.arctan (y/c))

/-- Classify the native real argument rewrite on all nonzero input denominators. -/
theorem native_domain_iff (c : ℝ) :
    (∀ y : ℝ, y≠0 → _root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeResidual y c = some (_root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot (c/y))) ↔ c≠0 := by
  constructor
  · intro all hc
    subst c
    have := all 1 one_ne_zero
    simp [_root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeResidual] at this
  · intro hc y hy
    simp [_root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeResidual,_root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot,hc,div_ne_zero hc hy,inv_div]

theorem native_zero_boundary :
    _root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot (0/1) = Real.pi/2 ∧ _root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeResidual 1 0 = none := by simp [_root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot,_root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeResidual]

theorem native_chart (a b c y : ℝ) (hc : c ≠ 0) (hy : a+b*y ≠ 0) :
    _root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot (c/(a+b*y)) = Real.arctan (a/c+b*y/c) := by
  simp [_root_.OSR.Handoff.Lp54AngleDomains.Helpers.nativeCot,div_ne_zero hc hy, inv_div, add_div]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def Attained (r : CRule) : Prop :=
  let ρ : String → ℝ := fun _ => 1
  (∀ g ∈ r.conditions, g.Holds Interp.real ρ) ∧
  (∀ᶠ t in 𝓝 (0 : ℝ), Defined Interp.real (Function.update ρ "x" t) r.body) ∧
  eval Interp.real (Function.update ρ "x" 0) r.body ≠ 0

theorem rubi537r47Nondeg_admissible : Attained Rubi.S5_3_7.rule49_nondegenerate := by
  norm_num [Attained, Rubi.S5_3_7.rule49_nondegenerate, Cond.Holds, Defined, eval, Interp.real, intValue_real_one, Real.tanh_eq_sinh_div_cosh]
  exact (Real.cosh_pos 1).ne'

theorem rubi537r49Nondeg_admissible : Attained Rubi.S5_3_7.rule51_nondegenerate := by
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), 1+t ≠ 0 :=
    (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num : 1+(0:ℝ) ≠ 0)
  norm_num [Attained, Rubi.S5_3_7.rule51_nondegenerate, Cond.Holds, Defined, eval, Interp.real, Fn.coth, intValue_real_one, Real.tanh_eq_sinh_div_cosh]
  exact ⟨hn, (Real.cosh_pos 1).ne'⟩

end

section
open OSR OSR.Calculus Filter Topology

theorem cotangent_sample_bounds : ∀ᶠ w:ℝ in 𝓝 1, 0<w ∧ 0<2-w^2 := by
  have c : ContinuousAt (fun w:ℝ => 2-w^2) 1 := by fun_prop
  exact (eventually_gt_nhds zero_lt_one).and (c.tendsto.eventually (eventually_gt_nhds (by norm_num)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem cotPolynomialSplit_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S5_3_4.rule120.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Rubi.S5_3_4.rule120.body) ∧
    eval Interp.real (Function.update env "x" t) Rubi.S5_3_4.rule120.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.sample,1,?_,?_,?_⟩
  · norm_num [Rubi.S5_3_4.rule120,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [realNear] with w hw
    obtain ⟨pos,nz,hp,lo,hi⟩ := hw
    norm_num [Rubi.S5_3_4.rule120,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,nz,pos,hp,lo,hi]
  · norm_num [Rubi.S5_3_4.rule120,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,Rubi.S7_3_7.artanh_half,Real.log_ne_zero_of_pos_of_ne_one]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology

theorem cotLogSplit_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S5_3_4.rule145.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Rubi.S5_3_4.rule145.body) ∧
    eval Interp.real (Function.update env "x" t) Rubi.S5_3_4.rule145.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.sample,1,?_,?_,?_⟩
  · norm_num [Rubi.S5_3_4.rule145,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [realNear] with w hw
    obtain ⟨pos,nz,hp,lo,hi⟩ := hw
    norm_num [Rubi.S5_3_4.rule145,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,nz,pos,hp,lo,hi]
  · norm_num [Rubi.S5_3_4.rule145,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,Rubi.S7_3_7.artanh_half,Real.log_ne_zero_of_pos_of_ne_one]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem cotRadicalParts_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S5_3_7.rule14.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Rubi.S5_3_7.rule14.body) ∧
    eval Interp.real (Function.update env "x" t) Rubi.S5_3_7.rule14.body ≠ 0 := by
  refine ⟨(Rubi.S7_3_7.radialSample 2 (-1)),1,?_,?_,?_⟩
  · norm_num [Rubi.S5_3_7.rule14,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [cotangent_sample_bounds] with w h
    obtain ⟨pos,r⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [Rubi.S5_3_7.rule14,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,pos.ne',r.le,nz,sub_eq_add_neg] at r nz ⊢
    all_goals grind
  · norm_num [Rubi.S5_3_7.rule14,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,Rubi.S7_3_7.artanh_half,Real.log_ne_zero_of_pos_of_ne_one]

theorem cotRadicalPower_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S5_3_7.rule22.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Rubi.S5_3_7.rule22.body) ∧
    eval Interp.real (Function.update env "x" t) Rubi.S5_3_7.rule22.body ≠ 0 := by
  refine ⟨(Rubi.S7_3_7.radialSample 2 (-1)),1,?_,?_,?_⟩
  · norm_num [Rubi.S5_3_7.rule22,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [cotangent_sample_bounds] with w h
    obtain ⟨pos,r⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [Rubi.S5_3_7.rule22,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,pos.ne',r.le,nz,sub_eq_add_neg] at r nz ⊢
    all_goals grind
  · norm_num [Rubi.S5_3_7.rule22,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,Rubi.S7_3_7.artanh_half,Real.log_ne_zero_of_pos_of_ne_one]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem cotMonomialParts_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S5_3_7.rule2.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) Rubi.S5_3_7.rule2.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S5_3_7.rule2.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.env 2 1 2 1 1,1,?_,?_,?_⟩
  · norm_num [Rubi.S5_3_7.rule2,Rubi.S7_3_7.env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)] with w hw
    have pos : 0<w := by linarith
    obtain ⟨h,lo,hi⟩ := bounds (show 1 < 2+w by linarith)
    obtain ⟨h',lo',hi'⟩ := bounds (show 1 < 2*w by linarith)
    simp only [mul_inv_rev] at lo' hi'
    norm_num [Rubi.S5_3_7.rule2,Rubi.S7_3_7.env,Defined,eval,Interp.real,h,lo,hi,h',lo',hi',pos.ne']
  · have half := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [Rubi.S5_3_7.rule2,Rubi.S7_3_7.env,eval,Interp.real,Real.arctan_eq_zero_iff] at *

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem cotRootRatio_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S5_3_7.rule24.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) Rubi.S5_3_7.rule24.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S5_3_7.rule24.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.env 2 (-1) 1 8 (-4),1,?_,?_,?_⟩
  · norm_num [Rubi.S5_3_7.rule24,Rubi.S7_3_7.env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [cotangent_sample_bounds] with w h
    obtain ⟨pos,r⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    have q : 0 < 8+-4*w^2 := by linarith
    have dq := (Real.sqrt_pos.mpr q).ne'
    norm_num [Rubi.S5_3_7.rule24,Rubi.S7_3_7.env,Defined,eval,Interp.real,sub_eq_add_neg] at *
    grind [Rubi.S7_3_7.artanh_nonzero,Real.artanh_eq_zero_iff]
  · have half := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [Rubi.S5_3_7.rule24,Rubi.S7_3_7.env,eval,Interp.real,Real.arctan_eq_zero_iff] at *

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic

theorem atanLin_complex : ¬ Rubi.S5_3_6.rule7.Holds .complex := by
  apply Rubi.S5_3_6.falseAt .complex _ (Or.inl rfl)
  exact ⟨Or.inl (by simp [Interp.complex,Complex.I_ne_zero.symm]),Or.inr rfl⟩

theorem atanSq_active : lp55AngleWitnesses_Active .real Rubi.S5_3_6.rule32 := sampleActive _ (by simp)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi532r5Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_3_2.rule5_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_3_2.rule5_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_3_2.rule5_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi532r6Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_3_2.rule6_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_3_2.rule6_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_3_2.rule6_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi534r19Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_3_4.rule25_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_3_4.rule25_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_3_4.rule25_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

end

end OSR.Toolkit
