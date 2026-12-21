module

public import OSR.Calculus
public import OSR.Export
public import OSR.Interp
public import OSR.Rubi.C4.S4_1_5.Stated
public import OSR.Rubi.C4.S4_3_2_1.Proofs2
public import OSR.Rubi.C4.S4_3_2_1.Stated
public import OSR.Rubi.C4.S4_3_3_1.Proofs1
public import OSR.Rubi.C4.S4_3_3_1.Stated
public import OSR.Rubi.C4.S4_3_4_2.Proofs
public import OSR.Rubi.C4.S4_3_4_2.Stated
public import OSR.Rubi.C4.S4_5_1_4.Stated
public import OSR.Rubi.C4.S4_7_9.Stated
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp50ElementaryApplicability
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp50ElementaryApplicability_intZ _root_.OSR.Toolkit.lp50ElementaryApplicability_intTh _root_.OSR.Toolkit.lp50ElementaryApplicability_intT _root_.OSR.Toolkit.lp50ElementaryApplicability_intS _root_.OSR.Toolkit.lp50ElementaryApplicability_intO _root_.OSR.Toolkit.lp50ElementaryApplicability_intM6 _root_.OSR.Toolkit.lp50ElementaryApplicability_intM4 _root_.OSR.Toolkit.lp50ElementaryApplicability_intM3 _root_.OSR.Toolkit.lp50ElementaryApplicability_intM2 _root_.OSR.Toolkit.lp50ElementaryApplicability_intM1 _root_.OSR.Toolkit.lp50ElementaryApplicability_intF _root_.OSR.Toolkit.lp50ElementaryApplicability_cintZ _root_.OSR.Toolkit.lp50ElementaryApplicability_cintTh _root_.OSR.Toolkit.lp50ElementaryApplicability_cintT _root_.OSR.Toolkit.lp50ElementaryApplicability_cintS _root_.OSR.Toolkit.lp50ElementaryApplicability_cintO _root_.OSR.Toolkit.lp50ElementaryApplicability_cintM6 _root_.OSR.Toolkit.lp50ElementaryApplicability_cintM4 _root_.OSR.Toolkit.lp50ElementaryApplicability_cintM3 _root_.OSR.Toolkit.lp50ElementaryApplicability_cintM2 _root_.OSR.Toolkit.lp50ElementaryApplicability_cintM1 _root_.OSR.Toolkit.lp50ElementaryApplicability_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def lp50ElementaryApplicability_AdmitsNonzero {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions,c.Holds I env) ∧ (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body) ∧
  eval I (Function.update env "x" t) r.body ≠ 0

theorem lp50ElementaryApplicability_nearTan : ∀ᶠ z in 𝓝 (0:ℝ),Real.cos z≠0 ∧ 1+Real.tan z≠0 ∧ 2+Real.tan z≠0 := by
  have hc : Real.cos (0:ℝ)≠0 := by simp
  have h := (Real.hasDerivAt_tan hc).continuousAt
  have h1 := (h.const_add 1).eventually_ne (show 1+Real.tan 0≠0 by norm_num)
  have h2 := (h.const_add 2).eventually_ne (show 2+Real.tan 0≠0 by norm_num)
  filter_upwards [Real.continuous_cos.continuousAt.eventually_ne hc,h1,h2] with z h h1 h2 using ⟨h,h1,h2⟩

theorem r415c16_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_1_5.rule16 env t := by
  let env : String → ℝ := fun s => if s = "c" then 0 else if s = "d" then 0 else if s = "m" then 1 else if s = "n" then -1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_1_5.rule16,Rubi.S4_1_5.rule16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.S4_1_5.rule16,Rubi.S4_1_5.rule16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.S4_1_5.rule16,Rubi.S4_1_5.rule16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem r415c16_complex_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.complex Rubi.S4_1_5.rule16 env t := by
  let env : String → ℂ := fun s => if s = "c" then 0 else if s = "d" then 0 else if s = "m" then 1 else if s = "n" then -1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_1_5.rule16,Rubi.S4_1_5.rule16,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.S4_1_5.rule16,Rubi.S4_1_5.rule16,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.S4_1_5.rule16,Rubi.S4_1_5.rule16,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem r4321c46_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_3_2_1.rule46 env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then 3 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_3_2_1.rule46,Rubi.S4_3_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.S4_3_2_1.rule46,Rubi.S4_3_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.S4_3_2_1.rule46,Rubi.S4_3_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem r4321c46Nondeg_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_3_2_1.rule46_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 3 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_3_2_1.rule46_nondegenerate,Rubi.S4_3_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [lp50ElementaryApplicability_nearTan] with z h
    norm_num [Rubi.S4_3_2_1.rule46_nondegenerate,Rubi.S4_3_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.S4_3_2_1.rule46_nondegenerate,Rubi.S4_3_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem r4321c49_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_3_2_1.rule49 env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then -2 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_3_2_1.rule49,Rubi.S4_3_2_1.rule49,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.S4_3_2_1.rule49,Rubi.S4_3_2_1.rule49,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.S4_3_2_1.rule49,Rubi.S4_3_2_1.rule49,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem r4321c49Nondeg_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_3_2_1.rule49_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then -2 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_3_2_1.rule49_nondegenerate,Rubi.S4_3_2_1.rule49,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [lp50ElementaryApplicability_nearTan] with z h
    norm_num [Rubi.S4_3_2_1.rule49_nondegenerate,Rubi.S4_3_2_1.rule49,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.S4_3_2_1.rule49_nondegenerate,Rubi.S4_3_2_1.rule49,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem r4321c51_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_3_2_1.rule51 env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then 2 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_3_2_1.rule51,Rubi.S4_3_2_1.rule51,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.S4_3_2_1.rule51,Rubi.S4_3_2_1.rule51,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.S4_3_2_1.rule51,Rubi.S4_3_2_1.rule51,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem r4321c51Nondeg_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_3_2_1.rule51_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 2 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_3_2_1.rule51_nondegenerate,Rubi.S4_3_2_1.rule51,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [lp50ElementaryApplicability_nearTan] with z h
    norm_num [Rubi.S4_3_2_1.rule51_nondegenerate,Rubi.S4_3_2_1.rule51,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.S4_3_2_1.rule51_nondegenerate,Rubi.S4_3_2_1.rule51,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem r4331c18_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_3_3_1.rule18 env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then 1 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_3_3_1.rule18,Rubi.S4_3_3_1.rule18,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.S4_3_3_1.rule18,Rubi.S4_3_3_1.rule18,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.S4_3_3_1.rule18,Rubi.S4_3_3_1.rule18,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem r4331c18Nondeg_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_3_3_1.rule18_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 1 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_3_3_1.rule18_nondegenerate,Rubi.S4_3_3_1.rule18,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [lp50ElementaryApplicability_nearTan] with z h
    norm_num [Rubi.S4_3_3_1.rule18_nondegenerate,Rubi.S4_3_3_1.rule18,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.S4_3_3_1.rule18_nondegenerate,Rubi.S4_3_3_1.rule18,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem r4342c5_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_3_4_2.rule5 env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then 1 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_3_4_2.rule5,Rubi.S4_3_4_2.rule5,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.S4_3_4_2.rule5,Rubi.S4_3_4_2.rule5,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.S4_3_4_2.rule5,Rubi.S4_3_4_2.rule5,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem r4342c5Nondeg_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_3_4_2.rule5_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 1 else if s = "c" then 2 else if s = "m" then 1 else if s = "n" then -2 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_3_4_2.rule5_nondegenerate,Rubi.S4_3_4_2.rule5,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards [lp50ElementaryApplicability_nearTan] with z h
    norm_num [Rubi.S4_3_4_2.rule5_nondegenerate,Rubi.S4_3_4_2.rule5,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,h.1,h.2.1,h.2.2]
  · norm_num [Rubi.S4_3_4_2.rule5_nondegenerate,Rubi.S4_3_4_2.rule5,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem r4514c10_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_5_1_4.rule10 env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "m" then 0 else if s = "n" then -1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_5_1_4.rule10,Rubi.S4_5_1_4.rule10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.S4_5_1_4.rule10,Rubi.S4_5_1_4.rule10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.S4_5_1_4.rule10,Rubi.S4_5_1_4.rule10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem r479c100_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_7_9.rule100 env t := by
  let env : String → ℝ := fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "v" then 0 else if s = "n" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_7_9.rule100,Rubi.S4_7_9.rule100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.S4_7_9.rule100,Rubi.S4_7_9.rule100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.S4_7_9.rule100,Rubi.S4_7_9.rule100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem r479c100_complex_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.complex Rubi.S4_7_9.rule100 env t := by
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "b" then 1 else if s = "v" then 0 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_7_9.rule100,Rubi.S4_7_9.rule100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.S4_7_9.rule100,Rubi.S4_7_9.rule100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.S4_7_9.rule100,Rubi.S4_7_9.rule100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

end

end OSR.Toolkit
