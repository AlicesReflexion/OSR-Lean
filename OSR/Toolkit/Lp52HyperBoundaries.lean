module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import OSR.Calculus
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C5.S5_1_4.Stated
public import OSR.Rubi.C7.S7_1_4.Stated
public import OSR.Rubi.C7.S7_2_4.Stated
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp52HyperBoundaries
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp52HyperBoundaries_iN2 _root_.OSR.Toolkit.lp52HyperBoundaries_iN1 _root_.OSR.Toolkit.lp52HyperBoundaries_i2 _root_.OSR.Toolkit.lp52HyperBoundaries_i1 _root_.OSR.Toolkit.lp52HyperBoundaries_i0
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def _root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness (hyper invcos : Bool) (k:String) : ℝ :=
  if k="m" then -2 else if k="d" then (if invcos then -1 else 1)
  else if k="e" then (if hyper then 1 else -1) else 1

theorem lp52HyperBoundaries_shifted (x:ℝ) {j k:ℤ} (hj:intValue? x=some j)
    (hk:intValue? (x+ -(1/2))=some k) : False := by
  have P := (intValue?_eq _ _).1 hj
  have H := (intValue?_eq _ _).1 hk
  have e : (2:ℤ)*(j-k)=1 := by exact_mod_cast (show (2:ℝ)*((j:ℝ)-(k:ℝ))=1 by linarith)
  omega

theorem asinLogWeight_parameters (env:String→ℝ) (gs:∀ g∈Rubi.S5_1_4.rule9.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined Interp.real (Function.update env "x" t) Rubi.S5_1_4.rule9.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show Rubi.S5_1_4.rule9.conditions[1]! ∈ Rubi.S5_1_4.rule9.conditions by simp [Rubi.S5_1_4.rule9])
  have g2:=gs _ (show Rubi.S5_1_4.rule9.conditions[2]! ∈ Rubi.S5_1_4.rule9.conditions by simp [Rubi.S5_1_4.rule9])
  norm_num [Rubi.S5_1_4.rule9,Defined,eval,Interp.real,Cond.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

theorem asinLogWeight_no_residual (env:String→ℝ) (gs:∀ g∈Rubi.S5_1_4.rule9.conditions,g.Holds .real env)
    (w:ℝ) (H:Defined Interp.real (Function.update env "x" w) Rubi.S5_1_4.rule9.integrals[0]!.2) : False := by
  have g1:=gs _ (show Rubi.S5_1_4.rule9.conditions[1]! ∈ Rubi.S5_1_4.rule9.conditions by simp [Rubi.S5_1_4.rule9])
  norm_num [Rubi.S5_1_4.rule9,Defined,eval,Interp.real,Cond.Holds] at g1 H
  obtain ⟨j,hj⟩:=g1
  have J:∃ k,intValue? (env "p"+ -(1/2))=some k := by grind
  obtain ⟨k,hk⟩:=J
  exact lp52HyperBoundaries_shifted _ hj hk

theorem asinLogWeight_witness :
    (∀ g∈Rubi.S5_1_4.rule9.conditions,g.Holds .real (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness false false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness false false) "x" u) Rubi.S5_1_4.rule9.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness false false) "x" (1/2)) Rubi.S5_1_4.rule9.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.S5_1_4.rule9,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [Rubi.S5_1_4.rule9,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,lo.ne',hi.le,a1,l,sq_nonneg]
  · have av:0<1+Real.arcsin (1/2) := by linarith [Real.arcsin_nonneg.mpr (by norm_num : (0:ℝ)≤1/2)]
    norm_num [Rubi.S5_1_4.rule9,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,av.ne']

theorem asinLogWeight_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.S5_1_4.rule9.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) Rubi.S5_1_4.rule9.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S5_1_4.rule9.body≠0 := ⟨_,(1/2),asinLogWeight_witness⟩

theorem asinLogWeight_no_guard_repair (extra : List Cond) (env:String→ℝ) (t:ℝ)
    (gs:∀ g∈Rubi.S5_1_4.rule9.conditions++extra,g.Holds .real env)
    (source:∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update env "x" u) Rubi.S5_1_4.rule9.body) :
    ¬ ({Rubi.S5_1_4.rule9 with conditions:=Rubi.S5_1_4.rule9.conditions++extra} : CRule).Holds .real := by
  intro valid
  have h := (valid env gs t source).1 _ (show Rubi.S5_1_4.rule9.integrals[0]!∈Rubi.S5_1_4.rule9.integrals by simp [Rubi.S5_1_4.rule9])
  exact asinLogWeight_no_residual env (fun g hg=>gs g (List.mem_append_left _ hg)) t h.self_of_nhds

theorem acosLogWeight_parameters (env:String→ℝ) (gs:∀ g∈Rubi.S5_1_4.rule10.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined Interp.real (Function.update env "x" t) Rubi.S5_1_4.rule10.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show Rubi.S5_1_4.rule10.conditions[1]! ∈ Rubi.S5_1_4.rule10.conditions by simp [Rubi.S5_1_4.rule10])
  have g2:=gs _ (show Rubi.S5_1_4.rule10.conditions[2]! ∈ Rubi.S5_1_4.rule10.conditions by simp [Rubi.S5_1_4.rule10])
  norm_num [Rubi.S5_1_4.rule10,Defined,eval,Interp.real,Cond.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

theorem acosLogWeight_no_residual (env:String→ℝ) (gs:∀ g∈Rubi.S5_1_4.rule10.conditions,g.Holds .real env)
    (w:ℝ) (H:Defined Interp.real (Function.update env "x" w) Rubi.S5_1_4.rule10.integrals[0]!.2) : False := by
  have g1:=gs _ (show Rubi.S5_1_4.rule10.conditions[1]! ∈ Rubi.S5_1_4.rule10.conditions by simp [Rubi.S5_1_4.rule10])
  norm_num [Rubi.S5_1_4.rule10,Defined,eval,Interp.real,Cond.Holds] at g1 H
  obtain ⟨j,hj⟩:=g1
  have J:∃ k,intValue? (env "p"+ -(1/2))=some k := by grind
  obtain ⟨k,hk⟩:=J
  exact lp52HyperBoundaries_shifted _ hj hk

theorem acosLogWeight_witness :
    (∀ g∈Rubi.S5_1_4.rule10.conditions,g.Holds .real (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness false false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness false false) "x" u) Rubi.S5_1_4.rule10.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness false false) "x" (1/2)) Rubi.S5_1_4.rule10.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.S5_1_4.rule10,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [Rubi.S5_1_4.rule10,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,lo.ne',hi.le,a1,l,sq_nonneg]
  · have av:0<1+Real.arccos (1/2) := by linarith [Real.arccos_nonneg (1/2)]
    norm_num [Rubi.S5_1_4.rule10,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,av.ne']

theorem acosLogWeight_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.S5_1_4.rule10.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) Rubi.S5_1_4.rule10.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S5_1_4.rule10.body≠0 := ⟨_,(1/2),acosLogWeight_witness⟩

theorem acosLogWeight_no_guard_repair (extra : List Cond) (env:String→ℝ) (t:ℝ)
    (gs:∀ g∈Rubi.S5_1_4.rule10.conditions++extra,g.Holds .real env)
    (source:∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update env "x" u) Rubi.S5_1_4.rule10.body) :
    ¬ ({Rubi.S5_1_4.rule10 with conditions:=Rubi.S5_1_4.rule10.conditions++extra} : CRule).Holds .real := by
  intro valid
  have h := (valid env gs t source).1 _ (show Rubi.S5_1_4.rule10.integrals[0]!∈Rubi.S5_1_4.rule10.integrals by simp [Rubi.S5_1_4.rule10])
  exact acosLogWeight_no_residual env (fun g hg=>gs g (List.mem_append_left _ hg)) t h.self_of_nhds

theorem asinWeightedRoot_parameters (env:String→ℝ) (_gs:∀ g∈Rubi.S5_1_4.rule17.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined Interp.real (Function.update env "x" t) Rubi.S5_1_4.rule17.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [Rubi.S5_1_4.rule17,Defined,eval,Interp.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq _ _).1 hj⟩,⟨k,(intValue?_eq _ _).1 hk⟩⟩

theorem asinWeightedRoot_witness :
    (∀ g∈Rubi.S5_1_4.rule17.conditions,g.Holds .real (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness false false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness false false) "x" u) Rubi.S5_1_4.rule17.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness false false) "x" (1/2)) Rubi.S5_1_4.rule17.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.S5_1_4.rule17,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [Rubi.S5_1_4.rule17,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,lo.ne',hi.le,a1,l,sq_nonneg]
  · have av:0<1+Real.arcsin (1/2) := by linarith [Real.arcsin_nonneg.mpr (by norm_num : (0:ℝ)≤1/2)]
    norm_num [Rubi.S5_1_4.rule17,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,av.ne']

theorem asinWeightedRoot_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.S5_1_4.rule17.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) Rubi.S5_1_4.rule17.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S5_1_4.rule17.body≠0 := ⟨_,(1/2),asinWeightedRoot_witness⟩

theorem acosWeightedRoot_parameters (env:String→ℝ) (_gs:∀ g∈Rubi.S5_1_4.rule18.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined Interp.real (Function.update env "x" t) Rubi.S5_1_4.rule18.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [Rubi.S5_1_4.rule18,Defined,eval,Interp.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq _ _).1 hj⟩,⟨k,(intValue?_eq _ _).1 hk⟩⟩

theorem acosWeightedRoot_witness :
    (∀ g∈Rubi.S5_1_4.rule18.conditions,g.Holds .real (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness false false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness false false) "x" u) Rubi.S5_1_4.rule18.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness false false) "x" (1/2)) Rubi.S5_1_4.rule18.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.S5_1_4.rule18,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [Rubi.S5_1_4.rule18,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,lo.ne',hi.le,a1,l,sq_nonneg]
  · have av:0<1+Real.arccos (1/2) := by linarith [Real.arccos_nonneg (1/2)]
    norm_num [Rubi.S5_1_4.rule18,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,av.ne']

theorem acosWeightedRoot_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.S5_1_4.rule18.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) Rubi.S5_1_4.rule18.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S5_1_4.rule18.body≠0 := ⟨_,(1/2),acosWeightedRoot_witness⟩

theorem asinhLogWeight_parameters (env:String→ℝ) (gs:∀ g∈Rubi.S7_1_4.rule5.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined Interp.real (Function.update env "x" t) Rubi.S7_1_4.rule5.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show Rubi.S7_1_4.rule5.conditions[1]! ∈ Rubi.S7_1_4.rule5.conditions by simp [Rubi.S7_1_4.rule5])
  have g2:=gs _ (show Rubi.S7_1_4.rule5.conditions[2]! ∈ Rubi.S7_1_4.rule5.conditions by simp [Rubi.S7_1_4.rule5])
  norm_num [Rubi.S7_1_4.rule5,Defined,eval,Interp.real,Cond.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

theorem asinhLogWeight_no_residual (env:String→ℝ) (gs:∀ g∈Rubi.S7_1_4.rule5.conditions,g.Holds .real env)
    (w:ℝ) (H:Defined Interp.real (Function.update env "x" w) Rubi.S7_1_4.rule5.integrals[0]!.2) : False := by
  have g1:=gs _ (show Rubi.S7_1_4.rule5.conditions[1]! ∈ Rubi.S7_1_4.rule5.conditions by simp [Rubi.S7_1_4.rule5])
  norm_num [Rubi.S7_1_4.rule5,Defined,eval,Interp.real,Cond.Holds] at g1 H
  obtain ⟨j,hj⟩:=g1
  have J:∃ k,intValue? (env "p"+ -(1/2))=some k := by grind
  obtain ⟨k,hk⟩:=J
  exact lp52HyperBoundaries_shifted _ hj hk

theorem asinhLogWeight_witness :
    (∀ g∈Rubi.S7_1_4.rule5.conditions,g.Holds .real (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true false) "x" u) Rubi.S7_1_4.rule5.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true false) "x" (1/2)) Rubi.S7_1_4.rule5.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.S7_1_4.rule5,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [Rubi.S7_1_4.rule5,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,lo.ne',hi.le,a1,l,sq_nonneg]
  · have av:0<1+Real.arsinh (1/2) := by linarith [Real.arsinh_nonneg_iff.mpr (by norm_num : (0:ℝ)≤1/2)]
    norm_num [Rubi.S7_1_4.rule5,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,av.ne']

theorem asinhLogWeight_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.S7_1_4.rule5.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) Rubi.S7_1_4.rule5.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_1_4.rule5.body≠0 := ⟨_,(1/2),asinhLogWeight_witness⟩

theorem asinhLogWeight_no_guard_repair (extra : List Cond) (env:String→ℝ) (t:ℝ)
    (gs:∀ g∈Rubi.S7_1_4.rule5.conditions++extra,g.Holds .real env)
    (source:∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update env "x" u) Rubi.S7_1_4.rule5.body) :
    ¬ ({Rubi.S7_1_4.rule5 with conditions:=Rubi.S7_1_4.rule5.conditions++extra} : CRule).Holds .real := by
  intro valid
  have h := (valid env gs t source).1 _ (show Rubi.S7_1_4.rule5.integrals[0]!∈Rubi.S7_1_4.rule5.integrals by simp [Rubi.S7_1_4.rule5])
  exact asinhLogWeight_no_residual env (fun g hg=>gs g (List.mem_append_left _ hg)) t h.self_of_nhds

theorem asinhWeightedRoot_parameters (env:String→ℝ) (_gs:∀ g∈Rubi.S7_1_4.rule9.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined Interp.real (Function.update env "x" t) Rubi.S7_1_4.rule9.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [Rubi.S7_1_4.rule9,Defined,eval,Interp.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq _ _).1 hj⟩,⟨k,(intValue?_eq _ _).1 hk⟩⟩

theorem asinhWeightedRoot_witness :
    (∀ g∈Rubi.S7_1_4.rule9.conditions,g.Holds .real (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true false) "x" u) Rubi.S7_1_4.rule9.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true false) "x" (1/2)) Rubi.S7_1_4.rule9.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.S7_1_4.rule9,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [Rubi.S7_1_4.rule9,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,lo.ne',hi.le,a1,l,sq_nonneg] ; positivity
  · have av:0<1+Real.arsinh (1/2) := by linarith [Real.arsinh_nonneg_iff.mpr (by norm_num : (0:ℝ)≤1/2)]
    norm_num [Rubi.S7_1_4.rule9,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,av.ne']

theorem asinhWeightedRoot_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.S7_1_4.rule9.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) Rubi.S7_1_4.rule9.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_1_4.rule9.body≠0 := ⟨_,(1/2),asinhWeightedRoot_witness⟩

theorem acoshLogWeight_parameters (env:String→ℝ) (gs:∀ g∈Rubi.S7_2_4.rule8.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined Interp.real (Function.update env "x" t) Rubi.S7_2_4.rule8.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show Rubi.S7_2_4.rule8.conditions[1]! ∈ Rubi.S7_2_4.rule8.conditions by simp [Rubi.S7_2_4.rule8])
  have g2:=gs _ (show Rubi.S7_2_4.rule8.conditions[2]! ∈ Rubi.S7_2_4.rule8.conditions by simp [Rubi.S7_2_4.rule8])
  norm_num [Rubi.S7_2_4.rule8,Defined,eval,Interp.real,Cond.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

theorem acoshLogWeight_no_residual (env:String→ℝ) (gs:∀ g∈Rubi.S7_2_4.rule8.conditions,g.Holds .real env)
    (w:ℝ) (H:Defined Interp.real (Function.update env "x" w) Rubi.S7_2_4.rule8.integrals[0]!.2) : False := by
  have g1:=gs _ (show Rubi.S7_2_4.rule8.conditions[1]! ∈ Rubi.S7_2_4.rule8.conditions by simp [Rubi.S7_2_4.rule8])
  norm_num [Rubi.S7_2_4.rule8,Defined,eval,Interp.real,Cond.Holds] at g1 H
  obtain ⟨j,hj⟩:=g1
  have J:∃ k,intValue? (env "p"+ -(1/2))=some k := by grind
  obtain ⟨k,hk⟩:=J
  exact lp52HyperBoundaries_shifted _ hj hk

theorem acoshLogWeight_witness :
    (∀ g∈Rubi.S7_2_4.rule8.conditions,g.Holds .real (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true)) ∧
    (∀ᶠ u in 𝓝 (2:ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true) "x" u) Rubi.S7_2_4.rule8.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true) "x" 2) Rubi.S7_2_4.rule8.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.S7_2_4.rule8,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(1:ℝ)<2)] with z lo
    have pos : 0<z := by linarith
    have q:0< -1+z^2 := by nlinarith [mul_pos (by linarith:0<z-1) (by linarith:0<z+1)]
    norm_num [Rubi.S7_2_4.rule8,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,lo.le,pos.ne']
  · have av:0<1+Real.arcosh 2 := by linarith [Real.arcosh_nonneg (by norm_num : (1:ℝ)≤2)]
    norm_num [Rubi.S7_2_4.rule8,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,av.ne']

theorem acoshLogWeight_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.S7_2_4.rule8.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) Rubi.S7_2_4.rule8.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_2_4.rule8.body≠0 := ⟨_,2,acoshLogWeight_witness⟩

theorem acoshLogWeight_no_guard_repair (extra : List Cond) (env:String→ℝ) (t:ℝ)
    (gs:∀ g∈Rubi.S7_2_4.rule8.conditions++extra,g.Holds .real env)
    (source:∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update env "x" u) Rubi.S7_2_4.rule8.body) :
    ¬ ({Rubi.S7_2_4.rule8 with conditions:=Rubi.S7_2_4.rule8.conditions++extra} : CRule).Holds .real := by
  intro valid
  have h := (valid env gs t source).1 _ (show Rubi.S7_2_4.rule8.integrals[0]!∈Rubi.S7_2_4.rule8.integrals by simp [Rubi.S7_2_4.rule8])
  exact acoshLogWeight_no_residual env (fun g hg=>gs g (List.mem_append_left _ hg)) t h.self_of_nhds

theorem acoshWeightedRoot_parameters (env:String→ℝ) (_gs:∀ g∈Rubi.S7_2_4.rule13.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined Interp.real (Function.update env "x" t) Rubi.S7_2_4.rule13.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [Rubi.S7_2_4.rule13,Defined,eval,Interp.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq _ _).1 hj⟩,⟨k,(intValue?_eq _ _).1 hk⟩⟩

theorem acoshWeightedRoot_witness :
    (∀ g∈Rubi.S7_2_4.rule13.conditions,g.Holds .real (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true)) ∧
    (∀ᶠ u in 𝓝 (2:ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true) "x" u) Rubi.S7_2_4.rule13.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true) "x" 2) Rubi.S7_2_4.rule13.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.S7_2_4.rule13,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(1:ℝ)<2)] with z lo
    have pos : 0<z := by linarith
    have q:0< -1+z^2 := by nlinarith [mul_pos (by linarith:0<z-1) (by linarith:0<z+1)]
    norm_num [Rubi.S7_2_4.rule13,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,lo.le,pos.ne'] ; simpa [abs_of_pos pos] using lo.le
  · have av:0<1+Real.arcosh 2 := by linarith [Real.arcosh_nonneg (by norm_num : (1:ℝ)≤2)]
    norm_num [Rubi.S7_2_4.rule13,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,av.ne']

theorem acoshWeightedRoot_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.S7_2_4.rule13.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) Rubi.S7_2_4.rule13.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_2_4.rule13.body≠0 := ⟨_,2,acoshWeightedRoot_witness⟩

end

end OSR.Toolkit
