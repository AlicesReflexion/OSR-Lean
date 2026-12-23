module

public import OSR.Toolkit.InverseHyperbolicSine
public import OSR.Rubi.C7.S7_1_4.Stated

@[expose] public section
noncomputable section

/-! # Section 7.1.4: lemmas about its own rules

The subject: where rule 5 applies.
Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem asinhLogWeight_no_residual (env:String→ℝ) (gs:∀ g∈Rubi.S7_1_4.rule5.conditions,g.Holds .real env)
    (w:ℝ) (H:Defined Interp.real (Function.update env "x" w) Rubi.S7_1_4.rule5.integrals[0]!.2) : False := by
  have g1:=gs _ (show Rubi.S7_1_4.rule5.conditions[1]! ∈ Rubi.S7_1_4.rule5.conditions by simp [Rubi.S7_1_4.rule5])
  norm_num [Rubi.S7_1_4.rule5,Defined,eval,Interp.real,Cond.Holds] at g1 H
  obtain ⟨j,hj⟩:=g1
  have J:∃ k,intValue? (env "p"+ -(1/2))=some k := by grind
  obtain ⟨k,hk⟩:=J
  exact lp52HyperBoundaries_shifted _ hj hk

end

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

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

end

end OSR.Toolkit
