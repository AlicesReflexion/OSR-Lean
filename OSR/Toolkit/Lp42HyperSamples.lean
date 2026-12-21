module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Rubi.C7.S7_3_4.Stated
public import OSR.Rubi.C7.S7_3_7.Proofs1
public import OSR.Rubi.C7.S7_3_7.Stated
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp42HyperSamples
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp42HyperSamples_iN _root_.OSR.Toolkit.lp42HyperSamples_i2 _root_.OSR.Toolkit.lp42HyperSamples_i1 _root_.OSR.Toolkit.lp42HyperSamples_i0
open OSR OSR.Calculus Filter Topology

theorem realNear : ∀ᶠ w:ℝ in 𝓝 1, 0<w ∧ w≠0 ∧ 0<2*w ∧
    -1 < (2*w)⁻¹ ∧ (2*w)⁻¹ < 1 := by
  filter_upwards [eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)] with w hw
  have pos : 0<w := by linarith
  have hp : 1<2*w := by linarith
  have hq : 0<(2*w)⁻¹ := by positivity
  exact ⟨pos,pos.ne',by linarith,by linarith,inv_lt_one_of_one_lt₀ hp⟩

theorem lp42HyperSamples_cotNear : ∀ᶠ w:ℝ in 𝓝 1, 0<w ∧ 0<2-w^2 := by
  have c : ContinuousAt (fun w:ℝ => 2-w^2) 1 := by fun_prop
  exact (eventually_gt_nhds zero_lt_one).and (c.tendsto.eventually (eventually_gt_nhds (by norm_num)))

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

theorem cotRadicalParts_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S5_3_7.rule14.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Rubi.S5_3_7.rule14.body) ∧
    eval Interp.real (Function.update env "x" t) Rubi.S5_3_7.rule14.body ≠ 0 := by
  refine ⟨(Rubi.S7_3_7.radialSample 2 (-1)),1,?_,?_,?_⟩
  · norm_num [Rubi.S5_3_7.rule14,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [lp42HyperSamples_cotNear] with w h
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
  · filter_upwards [lp42HyperSamples_cotNear] with w h
    obtain ⟨pos,r⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [Rubi.S5_3_7.rule22,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,pos.ne',r.le,nz,sub_eq_add_neg] at r nz ⊢
    all_goals grind
  · norm_num [Rubi.S5_3_7.rule22,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,Rubi.S7_3_7.artanh_half,Real.log_ne_zero_of_pos_of_ne_one]

theorem cothPolynomialSplit_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S7_3_4.rule120.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Rubi.S7_3_4.rule120.body) ∧
    eval Interp.real (Function.update env "x" t) Rubi.S7_3_4.rule120.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.sample,1,?_,?_,?_⟩
  · norm_num [Rubi.S7_3_4.rule120,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [realNear] with w hw
    obtain ⟨pos,nz,hp,lo,hi⟩ := hw
    simp only [mul_inv_rev] at lo hi
    norm_num [Rubi.S7_3_4.rule120,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,nz,pos,hp,lo,hi]
    all_goals grind
  · norm_num [Rubi.S7_3_4.rule120,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,Rubi.S7_3_7.artanh_half,Real.log_ne_zero_of_pos_of_ne_one]

theorem cothLogDifference_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S7_3_4.rule143.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Rubi.S7_3_4.rule143.body) ∧
    eval Interp.real (Function.update env "x" t) Rubi.S7_3_4.rule143.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.sample,1,?_,?_,?_⟩
  · norm_num [Rubi.S7_3_4.rule143,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [realNear] with w hw
    obtain ⟨pos,nz,hp,lo,hi⟩ := hw
    norm_num [Rubi.S7_3_4.rule143,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,nz,pos,hp,lo,hi]
  · norm_num [Rubi.S7_3_4.rule143,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,Rubi.S7_3_7.artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
    have h := Rubi.S7_3_7.artanh_half
    have h₂ := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    grind

theorem cothLogSplit_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S7_3_4.rule145.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Rubi.S7_3_4.rule145.body) ∧
    eval Interp.real (Function.update env "x" t) Rubi.S7_3_4.rule145.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.sample,1,?_,?_,?_⟩
  · norm_num [Rubi.S7_3_4.rule145,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [realNear] with w hw
    obtain ⟨pos,nz,hp,lo,hi⟩ := hw
    norm_num [Rubi.S7_3_4.rule145,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,nz,pos,hp,lo,hi]
  · norm_num [Rubi.S7_3_4.rule145,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,Rubi.S7_3_7.artanh_half,Real.log_ne_zero_of_pos_of_ne_one]

theorem cothMonomialLogDifference_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S7_3_7.rule4.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Rubi.S7_3_7.rule4.body) ∧
    eval Interp.real (Function.update env "x" t) Rubi.S7_3_7.rule4.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.sample,1,?_,?_,?_⟩
  · norm_num [Rubi.S7_3_7.rule4,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [realNear] with w hw
    obtain ⟨pos,nz,hp,lo,hi⟩ := hw
    norm_num [Rubi.S7_3_7.rule4,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,nz,pos,hp,lo,hi]
  · norm_num [Rubi.S7_3_7.rule4,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,Rubi.S7_3_7.artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
    have h := Rubi.S7_3_7.artanh_half
    have h₂ := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    grind

theorem cothRadicalParts_real_applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S7_3_7.rule14.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Rubi.S7_3_7.rule14.body) ∧
    eval Interp.real (Function.update env "x" t) Rubi.S7_3_7.rule14.body ≠ 0 := by
  refine ⟨(Rubi.S7_3_7.radialSample (-3) 1),2,?_,?_,?_⟩
  · norm_num [Rubi.S7_3_7.rule14,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [Rubi.S7_3_7.lp42HyperSamples_cothNear] with w h
    obtain ⟨pos,r,lo,hi⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [Rubi.S7_3_7.rule14,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,pos.ne',r.le,nz,sub_eq_add_neg] at lo hi r nz ⊢
    all_goals grind
  · norm_num [Rubi.S7_3_7.rule14,Rubi.S7_3_7.sample,Rubi.S7_3_7.radialSample,Cond.Holds,Defined,eval,Interp.real,Real.arctan_eq_zero_iff,Rubi.S7_3_7.artanh_half,Real.log_ne_zero_of_pos_of_ne_one]
    have h := Rubi.S7_3_7.artanh_half
    have h₂ := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    grind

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

end OSR.Toolkit
