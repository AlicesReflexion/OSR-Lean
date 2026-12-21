module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Rubi.C7.S7_3_4.Stated
public import OSR.Rubi.C7.S7_3_7.Proofs1
public import OSR.Rubi.C7.S7_3_7.Stated
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp43HyperSamples
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp43HyperSamples_iN _root_.OSR.Toolkit.lp43HyperSamples_i2 _root_.OSR.Toolkit.lp43HyperSamples_i1
open OSR OSR.Calculus Filter Topology

theorem bounds {u:ℝ} (h:1<u) : u≠0 ∧ -1<u⁻¹ ∧ u⁻¹<1 := by
  have pos : 0 < u := by linarith
  exact ⟨pos.ne',by have := inv_pos.mpr pos; linarith,inv_lt_one_of_one_lt₀ h⟩

theorem lp43HyperSamples_cotNear : ∀ᶠ w:ℝ in 𝓝 1, 0<w ∧ 0<2-w^2 := by
  have c : ContinuousAt (fun w:ℝ => 2-w^2) 1 := by fun_prop
  exact (eventually_gt_nhds zero_lt_one).and (c.tendsto.eventually (eventually_gt_nhds (by norm_num)))

theorem lp43HyperSamples_phase (w:ℝ) (p:0<w) :
   0 < Real.tanh w ∧ 0 < Fn.coth w ∧ Real.sinh w ≠ 0 := by
  have hs := Real.sinh_pos_iff.mpr p
  have ht : 0 < Real.tanh w := by rw [Real.tanh_eq_sinh_div_cosh]; positivity
  exact ⟨ht,by simpa [Fn.coth] using inv_pos.mpr ht,hs.ne'⟩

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

theorem cotRootRatio_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S5_3_7.rule24.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) Rubi.S5_3_7.rule24.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S5_3_7.rule24.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.env 2 (-1) 1 8 (-4),1,?_,?_,?_⟩
  · norm_num [Rubi.S5_3_7.rule24,Rubi.S7_3_7.env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [lp43HyperSamples_cotNear] with w h
    obtain ⟨pos,r⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    have q : 0 < 8+-4*w^2 := by linarith
    have dq := (Real.sqrt_pos.mpr q).ne'
    norm_num [Rubi.S5_3_7.rule24,Rubi.S7_3_7.env,Defined,eval,Interp.real,sub_eq_add_neg] at *
    grind [Rubi.S7_3_7.artanh_nonzero,Real.artanh_eq_zero_iff]
  · have half := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [Rubi.S5_3_7.rule24,Rubi.S7_3_7.env,eval,Interp.real,Real.arctan_eq_zero_iff] at *

theorem cothQuadraticLogs_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S7_3_4.rule46.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) Rubi.S7_3_4.rule46.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_3_4.rule46.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.env 2 1 2 1 1,1,?_,?_,?_⟩
  · norm_num [Rubi.S7_3_4.rule46,Rubi.S7_3_7.env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)] with w hw
    have pos : 0<w := by linarith
    obtain ⟨h,lo,hi⟩ := bounds (show 1 < 2+w by linarith)
    obtain ⟨h',lo',hi'⟩ := bounds (show 1 < 2*w by linarith)
    simp only [mul_inv_rev] at lo' hi'
    have denom : 1+w^2 ≠ 0 := by positivity
    norm_num [Rubi.S7_3_4.rule46,Rubi.S7_3_7.env,Defined,eval,Interp.real,h,lo,hi,h',lo',hi',pos.ne']
    all_goals grind
  · have half := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [Rubi.S7_3_4.rule46,Rubi.S7_3_7.env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind

theorem cothBinomialLogs_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S7_3_4.rule141.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) Rubi.S7_3_4.rule141.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_3_4.rule141.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.env 2 1 2 1 1,1,?_,?_,?_⟩
  · norm_num [Rubi.S7_3_4.rule141,Rubi.S7_3_7.env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)] with w hw
    have pos : 0<w := by linarith
    obtain ⟨h,lo,hi⟩ := bounds (show 1 < 2+w by linarith)
    obtain ⟨h',lo',hi'⟩ := bounds (show 1 < 2*w by linarith)
    simp only [mul_inv_rev] at lo' hi'
    norm_num [Rubi.S7_3_4.rule141,Rubi.S7_3_7.env,Defined,eval,Interp.real,h,lo,hi,h',lo',hi',pos.ne']
    all_goals grind
  · have half := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [Rubi.S7_3_4.rule141,Rubi.S7_3_7.env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind

theorem cothMonomialParts_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S7_3_7.rule2.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) Rubi.S7_3_7.rule2.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_3_7.rule2.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.env 2 1 2 1 1,1,?_,?_,?_⟩
  · norm_num [Rubi.S7_3_7.rule2,Rubi.S7_3_7.env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)] with w hw
    have pos : 0<w := by linarith
    obtain ⟨h,lo,hi⟩ := bounds (show 1 < 2+w by linarith)
    obtain ⟨h',lo',hi'⟩ := bounds (show 1 < 2*w by linarith)
    simp only [mul_inv_rev] at lo' hi'
    norm_num [Rubi.S7_3_7.rule2,Rubi.S7_3_7.env,Defined,eval,Interp.real,h,lo,hi,h',lo',hi',pos.ne']
  · have half := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [Rubi.S7_3_7.rule2,Rubi.S7_3_7.env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind

theorem cothRootRatio_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S7_3_7.rule24.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) Rubi.S7_3_7.rule24.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_3_7.rule24.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.env (-3) 1 1 (-12) 4,2,?_,?_,?_⟩
  · norm_num [Rubi.S7_3_7.rule24,Rubi.S7_3_7.env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [Rubi.S7_3_7.lp43HyperSamples_cothNear] with w h
    obtain ⟨pos,r,lo,hi⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    have q : 0 < -12+4*w^2 := by linarith
    have dq := (Real.sqrt_pos.mpr q).ne'
    norm_num [Rubi.S7_3_7.rule24,Rubi.S7_3_7.env,Defined,eval,Interp.real,sub_eq_add_neg] at *
    grind [Rubi.S7_3_7.artanh_nonzero,Real.artanh_eq_zero_iff]
  · have half := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [Rubi.S7_3_7.rule24,Rubi.S7_3_7.env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind

theorem cothTanhExpParts_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S7_3_7.rule28.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) Rubi.S7_3_7.rule28.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_3_7.rule28.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.env 0 1 2 1 1,1,?_,?_,?_⟩
  · norm_num [Rubi.S7_3_7.rule28,Rubi.S7_3_7.env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [eventually_gt_nhds zero_lt_one] with w hw
    obtain ⟨th,ch,sh⟩ := lp43HyperSamples_phase w hw
    obtain ⟨nz,lo,hi⟩ := bounds (show 1 < 2+Real.tanh w by linarith)
    norm_num [Rubi.S7_3_7.rule28,Rubi.S7_3_7.env,Defined,eval,Interp.real,nz,lo,hi,sh,hw.ne']
  · have half := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    obtain ⟨th,ch,_⟩ := lp43HyperSamples_phase 1 zero_lt_one
    obtain ⟨_,_,hi⟩ := bounds (show 1 < 2+Real.tanh 1 by linarith)
    have nn := Rubi.S7_3_7.artanh_nonzero (show 0<(2+Real.tanh 1)⁻¹ by positivity) hi
    norm_num [Rubi.S7_3_7.rule28,Rubi.S7_3_7.env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind

theorem cothCothExpParts_real_applies : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.S7_3_7.rule30.conditions, g.Holds Interp.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update ρ "x" w) Rubi.S7_3_7.rule30.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_3_7.rule30.body ≠ 0 := by
  refine ⟨Rubi.S7_3_7.env 0 1 2 1 1,1,?_,?_,?_⟩
  · norm_num [Rubi.S7_3_7.rule30,Rubi.S7_3_7.env,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards [eventually_gt_nhds zero_lt_one] with w hw
    obtain ⟨th,ch,sh⟩ := lp43HyperSamples_phase w hw
    obtain ⟨nz,lo,hi⟩ := bounds (show 1 < 2+Fn.coth w by linarith)
    norm_num [Rubi.S7_3_7.rule30,Rubi.S7_3_7.env,Defined,eval,Interp.real,nz,lo,hi,sh,hw.ne']
  · have half := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := Rubi.S7_3_7.artanh_nonzero (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    obtain ⟨th,ch,_⟩ := lp43HyperSamples_phase 1 zero_lt_one
    obtain ⟨_,_,hi⟩ := bounds (show 1 < 2+Fn.coth 1 by linarith)
    have nn := Rubi.S7_3_7.artanh_nonzero (show 0<(2+Fn.coth 1)⁻¹ by positivity) hi
    norm_num [Rubi.S7_3_7.rule30,Rubi.S7_3_7.env,eval,Interp.real,Real.arctan_eq_zero_iff] at *
    all_goals grind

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

end OSR.Toolkit
