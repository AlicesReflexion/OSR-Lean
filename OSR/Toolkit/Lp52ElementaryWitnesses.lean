module

public import OSR.Calculus
public import OSR.Export
public import OSR.Interp
public import OSR.Rubi.C4.S4_1_2_1.Proofs2
public import OSR.Rubi.C4.S4_1_2_1.Stated
public import OSR.Rubi.C4.S4_5_1_2.Proofs2
public import OSR.Rubi.C4.S4_5_1_2.Proofs3
public import OSR.Rubi.C4.S4_5_1_2.Proofs4
public import OSR.Rubi.C4.S4_5_1_2.Stated
public import OSR.Rubi.C4.S4_5_7.Proofs1
public import OSR.Rubi.C4.S4_5_7.Stated
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp52ElementaryWitnesses
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp52ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp52ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp52ElementaryWitnesses_intT _root_.OSR.Toolkit.lp52ElementaryWitnesses_intS _root_.OSR.Toolkit.lp52ElementaryWitnesses_intO _root_.OSR.Toolkit.lp52ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp52ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp52ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp52ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp52ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp52ElementaryWitnesses_intF _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintZ _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintTh _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintT _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintS _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintO _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintM6 _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintM4 _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintM3 _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintM2 _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintM1 _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def lp52ElementaryWitnesses_AdmitsNonzero {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions,c.Holds I env) ∧ (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body) ∧
  eval I (Function.update env "x" t) r.body ≠ 0

theorem nearSin : ∀ᶠ z in 𝓝 (0:ℝ),0<1+Real.sin z ∧ 0<2+Real.sin z := by
  have h : ContinuousAt Real.sin 0 := Real.continuous_sin.continuousAt
  have h1 := (h.const_add 1) (Ioi_mem_nhds (show 0<1+Real.sin 0 by norm_num))
  have h2 := (h.const_add 2) (Ioi_mem_nhds (show 0<2+Real.sin 0 by norm_num))
  filter_upwards [h1,h2] with z h1 h2 using ⟨h1,h2⟩

theorem nearCsc : ∀ᶠ z in 𝓝 (0:ℝ),0<Real.sin (Real.pi/2+z) := by
  have h : Continuous (fun z:ℝ=>Real.sin (Real.pi/2+z)) := Real.continuous_sin.comp (continuous_const.add continuous_id)
  exact h.continuousAt (Ioi_mem_nhds (show 0<Real.sin (Real.pi/2+0) by simp))

theorem lp52ElementaryWitnesses_nearTan : ∀ᶠ z in 𝓝 (0:ℝ),Real.cos (Real.pi/4+z)≠0 ∧ Real.tan (Real.pi/4+z)≠0 := by
  have h (g:ℝ → ℝ) (hg:Continuous g) (pos:g (Real.pi/4)≠0) : ∀ᶠ z in 𝓝 (0:ℝ),g (Real.pi/4+z)≠0 :=
    (hg.comp (continuous_const.add continuous_id)).continuousAt.eventually_ne (by simpa using pos)
  filter_upwards [h _ Real.continuous_sin (by rw [Real.sin_pi_div_four];positivity),
    h _ Real.continuous_cos (by rw [Real.cos_pi_div_four];positivity)] with z hs hc
  exact ⟨hc,by rw [Real.tan_eq_sin_div_cos];exact div_ne_zero hs hc⟩

theorem r4121c45_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_1_2_1.rule45 env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 0 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_1_2_1.rule45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule45]
  · filter_upwards with z
    norm_num [Rubi.S4_1_2_1.rule45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule45]
  · norm_num [Rubi.S4_1_2_1.rule45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule45]

theorem r4121c45Nondeg_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_1_2_1.rule45_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 1 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_1_2_1.rule45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule45_nondegenerate]
  · filter_upwards [nearSin] with z h
    norm_num [Rubi.S4_1_2_1.rule45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule45_nondegenerate,h.1,h.2,h.1.le,Real.sqrt_ne_zero'.2 h.1,h.2.ne']
  · norm_num [Rubi.S4_1_2_1.rule45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule45_nondegenerate]

theorem r4121c46_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_1_2_1.rule46 env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 0 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_1_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule46]
  · filter_upwards with z
    norm_num [Rubi.S4_1_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule46]
  · norm_num [Rubi.S4_1_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule46]

theorem r4121c46Nondeg_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_1_2_1.rule46_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 1 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_1_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule46_nondegenerate]
  · filter_upwards [nearSin] with z h
    norm_num [Rubi.S4_1_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule46_nondegenerate,h.1,h.2,h.1.le,Real.sqrt_ne_zero'.2 h.1,h.2.ne']
  · norm_num [Rubi.S4_1_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule46_nondegenerate]

theorem r4512c36_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_5_1_2.rule36 env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_5_1_2.rule36,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule36]
  · filter_upwards with z
    norm_num [Rubi.S4_5_1_2.rule36,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule36]
  · norm_num [Rubi.S4_5_1_2.rule36,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule36]

theorem r4512c36Nondeg_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_5_1_2.rule36_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 1 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_5_1_2.rule36,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule36_nondegenerate]
  · filter_upwards [nearCsc] with z h
    have q : 0 < (Real.sin (Real.pi/2+z))⁻¹ := inv_pos.mpr h
    have h1 : 0<1+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    have h2 : 0<2+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    norm_num [Rubi.S4_5_1_2.rule36,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule36_nondegenerate,one_div,h.ne',q.ne',h1,h2,h1.le,h2.le,Real.sqrt_ne_zero'.2 h1,Real.sqrt_ne_zero'.2 h2]
  · norm_num [Rubi.S4_5_1_2.rule36,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule36_nondegenerate]

theorem r4512c37_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_5_1_2.rule37 env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_5_1_2.rule37,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule37]
  · filter_upwards with z
    norm_num [Rubi.S4_5_1_2.rule37,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule37]
  · norm_num [Rubi.S4_5_1_2.rule37,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule37]

theorem r4512c37Nondeg_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_5_1_2.rule37_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 1 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_5_1_2.rule37,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule37_nondegenerate]
  · filter_upwards [nearCsc] with z h
    have q : 0 < (Real.sin (Real.pi/2+z))⁻¹ := inv_pos.mpr h
    have h1 : 0<1+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    have h2 : 0<2+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    norm_num [Rubi.S4_5_1_2.rule37,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule37_nondegenerate,one_div,h.ne',q.ne',h1,h2,h1.le,h2.le,Real.sqrt_ne_zero'.2 h1,Real.sqrt_ne_zero'.2 h2]
  · norm_num [Rubi.S4_5_1_2.rule37,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule37_nondegenerate]

theorem r4512c75_b_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_5_1_2.rule75.conditions++extra) Rubi.S4_5_1_2.rule75.body Rubi.S4_5_1_2.rule75.result Rubi.S4_5_1_2.rule75.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ Rubi.S4_5_1_2.rule75.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) Rubi.S4_5_1_2.rule75.body) : env "b" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Rubi.S4_1_2_1.one_defined Rubi.S4_5_1_2.rule75.body Rubi.S4_5_1_2.rule75.result Rubi.S4_5_1_2.rule75.integrals[0]!.2 _ valid env gs t hs
  norm_num [Rubi.S4_5_1_2.rule75,Defined,eval,Interp.real,recEnv] at H
  tauto

theorem r4512c75_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_5_1_2.rule75 env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_5_1_2.rule75,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule75]
  · filter_upwards with z
    norm_num [Rubi.S4_5_1_2.rule75,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule75]
  · norm_num [Rubi.S4_5_1_2.rule75,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule75]

theorem r4512c75Nondeg_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_5_1_2.rule75_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 1 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_5_1_2.rule75,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule75_nondegenerate]
  · filter_upwards [nearCsc] with z h
    have q : 0 < (Real.sin (Real.pi/2+z))⁻¹ := inv_pos.mpr h
    have h1 : 0<1+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    have h2 : 0<2+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    norm_num [Rubi.S4_5_1_2.rule75,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule75_nondegenerate,one_div,h.ne',q.ne',h1,h2,h1.le,h2.le,Real.sqrt_ne_zero'.2 h1,Real.sqrt_ne_zero'.2 h2]
  · norm_num [Rubi.S4_5_1_2.rule75,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule75_nondegenerate]

theorem r4512c78_a_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_5_1_2.rule78.conditions++extra) Rubi.S4_5_1_2.rule78.body Rubi.S4_5_1_2.rule78.result Rubi.S4_5_1_2.rule78.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ Rubi.S4_5_1_2.rule78.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) Rubi.S4_5_1_2.rule78.body) : env "a" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Rubi.S4_1_2_1.one_defined Rubi.S4_5_1_2.rule78.body Rubi.S4_5_1_2.rule78.result Rubi.S4_5_1_2.rule78.integrals[0]!.2 _ valid env gs t hs
  norm_num [Rubi.S4_5_1_2.rule78,Defined,eval,Interp.real,recEnv] at H
  tauto

theorem r4512c78_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_5_1_2.rule78 env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_5_1_2.rule78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule78]
  · filter_upwards with z
    norm_num [Rubi.S4_5_1_2.rule78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule78]
  · norm_num [Rubi.S4_5_1_2.rule78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule78]

theorem r4512c78Nondeg_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_5_1_2.rule78_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 1 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_5_1_2.rule78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule78_nondegenerate]
  · filter_upwards [nearCsc] with z h
    have q : 0 < (Real.sin (Real.pi/2+z))⁻¹ := inv_pos.mpr h
    have h1 : 0<1+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    have h2 : 0<2+(Real.sin (Real.pi/2+z))⁻¹ := by linarith
    norm_num [Rubi.S4_5_1_2.rule78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule78_nondegenerate,one_div,h.ne',q.ne',h1,h2,h1.le,h2.le,Real.sqrt_ne_zero'.2 h1,Real.sqrt_ne_zero'.2 h2]
  · norm_num [Rubi.S4_5_1_2.rule78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_1_2.rule78_nondegenerate]

theorem r457c23_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_5_7.rule23 env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "n" then 2 else if s = "m" then 2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_5_7.rule23,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_7.rule23]
  · filter_upwards with z
    norm_num [Rubi.S4_5_7.rule23,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_7.rule23]
  · norm_num [Rubi.S4_5_7.rule23,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_7.rule23]

theorem r457c23Nondeg_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_5_7.rule23_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "n" then 2 else if s = "m" then 2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_5_7.rule23,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_7.rule23_nondegenerate]
  · filter_upwards [lp52ElementaryWitnesses_nearTan] with z h
    norm_num [Rubi.S4_5_7.rule23,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_7.rule23_nondegenerate,h.1,h.2]
  · norm_num [Rubi.S4_5_7.rule23,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_7.rule23_nondegenerate]

theorem r457c24_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_5_7.rule24 env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "n" then 2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_5_7.rule24,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_7.rule24]
  · filter_upwards with z
    norm_num [Rubi.S4_5_7.rule24,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_7.rule24]
  · norm_num [Rubi.S4_5_7.rule24,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_7.rule24]

theorem r457c24Nondeg_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_5_7.rule24_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "n" then 2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_5_7.rule24,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_7.rule24_nondegenerate]
  · filter_upwards [lp52ElementaryWitnesses_nearTan] with z h
    norm_num [Rubi.S4_5_7.rule24,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_7.rule24_nondegenerate,h.1,h.2]
  · norm_num [Rubi.S4_5_7.rule24,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_5_7.rule24_nondegenerate]

end

end OSR.Toolkit
