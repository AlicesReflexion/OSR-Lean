module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Rubi.C5.S5_1_1.Proofs
public import OSR.Rubi.C5.S5_1_2.Proofs
public import OSR.Rubi.C5.S5_1_3.Proofs1
public import OSR.Rubi.C5.S5_1_4.Proofs2
public import OSR.Rubi.C5.S5_1_6.Proofs2
public import OSR.Toolkit.InverseHyperbolicCosine
public import OSR.Toolkit.Witnesses.SampleValues
public import OSR.Toolkit.Witnesses.Applies

@[expose] public section
noncomputable section

/-! Checks of rules (inverse sine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unusedSimpArgs false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem asinLogWeight_parameters (env:String→ℝ) (gs:∀ g∈Rubi.S5_1_4.rule9.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined Interp.real (Function.update env "x" t) Rubi.S5_1_4.rule9.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show Rubi.S5_1_4.rule9.conditions[1]! ∈ Rubi.S5_1_4.rule9.conditions by simp [Rubi.S5_1_4.rule9])
  have g2:=gs _ (show Rubi.S5_1_4.rule9.conditions[2]! ∈ Rubi.S5_1_4.rule9.conditions by simp [Rubi.S5_1_4.rule9])
  norm_num [Rubi.S5_1_4.rule9,Defined,eval,Interp.real,Cond.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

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

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem asinWeightedRoot_parameters (env:String→ℝ) (_gs:∀ g∈Rubi.S5_1_4.rule17.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined Interp.real (Function.update env "x" t) Rubi.S5_1_4.rule17.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [Rubi.S5_1_4.rule17,Defined,eval,Interp.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq _ _).1 hj⟩,⟨k,(intValue?_eq _ _).1 hk⟩⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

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

end

section
open OSR OSR.Calculus Filter Topology

theorem asinWeightedRoot_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.S5_1_4.rule17.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) Rubi.S5_1_4.rule17.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S5_1_4.rule17.body≠0 := ⟨_,(1/2),asinWeightedRoot_witness⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem acosWeightedRoot_parameters (env:String→ℝ) (_gs:∀ g∈Rubi.S5_1_4.rule18.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined Interp.real (Function.update env "x" t) Rubi.S5_1_4.rule18.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [Rubi.S5_1_4.rule18,Defined,eval,Interp.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq _ _).1 hj⟩,⟨k,(intValue?_eq _ _).1 hk⟩⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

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

end

section
open OSR OSR.Calculus Filter Topology

theorem acosWeightedRoot_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.S5_1_4.rule18.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) Rubi.S5_1_4.rule18.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S5_1_4.rule18.body≠0 := ⟨_,(1/2),acosWeightedRoot_witness⟩

end

section
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic

theorem strictUpper {f : ℝ → ℝ} {u t slope : ℝ} (df : HasDerivAt f slope t)
    (ns : slope ≠ 0) (dom : ∀ᶠ w in 𝓝 t, f w ≤ u) : f t < u := by
  rcases dom.self_of_nhds.lt_or_eq with hl|he
  · exact hl
  · have hmax : IsLocalMax f t := by
      change ∀ᶠ w in 𝓝 t, f w ≤ f t
      rwa [he]
    exact False.elim (ns (hmax.hasDerivAt_eq_zero df))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

set_option maxHeartbeats 280000 in
theorem rubi516r29NonzeroA_real : Rubi.S5_1_6.rule29_nondegenerate_proposal.Holds .real := by
  apply FinalInverse.localScaleSubst Rubi.S5_1_6.rule29_nondegenerate_proposal.body (Rubi.S5_1_6.rule29_nondegenerate_proposal.integrals[0]!).2 (Rubi.S5_1_6.rule29_nondegenerate_proposal.substs[0]!).2 (_root_.OSR.FinalInverse.scale Rubi.S5_1_6.rule29_nondegenerate_proposal.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [Rubi.S5_1_6.rule29_nondegenerate_proposal,rubi516r29Nondeg, Defined,eval,Interp.real,hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [Rubi.S5_1_6.rule29_nondegenerate_proposal,rubi516r29Nondeg, Defined,eval,Interp.real,hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ (show Rubi.S5_1_6.rule29_nondegenerate_proposal.conditions[0]! ∈ _ by simp [Rubi.S5_1_6.rule29_nondegenerate_proposal,rubi516r29Nondeg])
  ruleSimp [Rubi.S5_1_6.rule29_nondegenerate_proposal,rubi516r29Nondeg,Cond.Holds,Defined,eval,Interp.real,ep,en] at g0
  have g2 := hcs _ (show Rubi.S5_1_6.rule29_nondegenerate_proposal.conditions[2]! ∈ _ by simp [Rubi.S5_1_6.rule29_nondegenerate_proposal,rubi516r29Nondeg])
  ruleSimp [Rubi.S5_1_6.rule29_nondegenerate_proposal,rubi516r29Nondeg,Cond.Holds,Defined,eval,Interp.real,ep,en] at g2
  have g3 := hcs _ (show Rubi.S5_1_6.rule29_nondegenerate_proposal.conditions[3]! ∈ _ by simp [Rubi.S5_1_6.rule29_nondegenerate_proposal,rubi516r29Nondeg])
  ruleSimp [Rubi.S5_1_6.rule29_nondegenerate_proposal,rubi516r29Nondeg,Cond.Holds,Defined,eval,Interp.real,ep,en] at g3
  have np : (kp:ℝ) ≠ 0 := by exact_mod_cast g3
  have pn : 0<kn := by exact_mod_cast g2
  have dom := hF.self_of_nhds
  ruleSimp [Rubi.S5_1_6.rule29_nondegenerate_proposal, rubi516r29Nondeg, _root_.OSR.FinalInverse.scale,Defined,eval,Interp.real, ep,en] at dom
  have tz : t ≠0 := by tauto
  have az : env "a" ≠0 := by assumption
  have vv := mul_ne_zero az (zpow_ne_zero kp tz)
  have hu := (hasDerivAt_zpow kp t (Or.inl tz)).const_mul (env "a")
  have nn := mul_ne_zero az (mul_ne_zero np (zpow_ne_zero (kp-1) tz))
  have lo := strictLower hu nn (u:=(-1)) (by
    filter_upwards [hF] with w hw
    ruleSimp [Rubi.S5_1_6.rule29_nondegenerate_proposal, rubi516r29Nondeg, _root_.OSR.FinalInverse.scale,Defined,eval,Interp.real, ep,en] at hw
    tauto)
  have hi := strictUpper hu nn (u:=1) (by
    filter_upwards [hF] with w hw
    ruleSimp [Rubi.S5_1_6.rule29_nondegenerate_proposal, rubi516r29Nondeg, _root_.OSR.FinalInverse.scale,Defined,eval,Interp.real, ep,en] at hw
    tauto)
  have pos : 0 < 1-(env "a"*t^kp)^2 := by nlinarith only [mul_pos (sub_pos.mpr hi) (sub_pos.mpr lo)]
  have hangle := (Real.hasDerivAt_arccos lo.ne' hi.ne).comp t hu
  have hcos := Real.cos_arccos lo.le hi.le
  have vn : Real.cos (Real.arccos (env "a"*t^kp)) ≠0 := by rw [hcos]; exact vv
  have coW : ∀ᶠ w in 𝓝 (Real.arccos (env "a"*t^kp)), Real.cos w≠0 := Real.continuous_cos.continuousAt.tendsto.eventually (eventually_ne_nhds vn)
  have rn := (Real.sqrt_pos.2 pos).ne'
  have gf (w:ℝ) : eval Interp.real (Function.update env "x" w) (Rubi.S5_1_6.rule29_nondegenerate_proposal.substs[0]!).2 = Real.arccos (env "a"*w^kp) := by
    ruleSimp [Rubi.S5_1_6.rule29_nondegenerate_proposal,rubi516r29Nondeg,eval,Interp.real,ep]
  refine ⟨-((kp:ℝ)⁻¹),(-(Real.sqrt (1-(env "a"*t^kp)^2))⁻¹)*(env "a"*((kp:ℝ)*t^(kp-1))),?_,?_,?_,?_⟩
  · filter_upwards [hF] with w hw
    ruleSimp [Rubi.S5_1_6.rule29_nondegenerate_proposal, rubi516r29Nondeg, _root_.OSR.FinalInverse.scale,Defined,eval,Interp.real, ep,en] at hw ⊢
    tauto
  · rw [gf]
    filter_upwards [coW] with w hw
    ruleSimp [Rubi.S5_1_6.rule29_nondegenerate_proposal, rubi516r29Nondeg, _root_.OSR.FinalInverse.scale,Defined,eval,Interp.real, ep,en]
    exact ⟨fun hn => False.elim (by omega),hw⟩
  · simp only [gf]
    exact hangle.congr_deriv (by ring)
  · ruleSimp [Rubi.S5_1_6.rule29_nondegenerate_proposal, rubi516r29Nondeg, _root_.OSR.FinalInverse.scale,Defined,eval,Interp.real, ep,en, Real.tan_arccos]
    generalize Real.arccos (env "a"*t^kp)^kn=B
    generalize Real.sqrt (1-(env "a"*t^kp)^2)=R at rn ⊢
    rw [predPower (x:=t) (k:=kp) (fun _ => tz)]
    have nz := zpow_ne_zero (kp-1) tz
    field_simp [np,tz,az,nz,rn]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi511r5Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_1.rule5_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_1.rule5_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_1.rule5_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi511r6Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_1.rule6_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_1.rule6_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_1.rule6_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi512r11Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_2.rule13_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_2.rule13_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_2.rule13_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi512r12Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_2.rule14_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_2.rule14_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_2.rule14_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi513r13Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_3.rule17_nondegenerate (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_3.rule17_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_3.rule17_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi513r14Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_3.rule18_nondegenerate (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_3.rule18_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_3.rule18_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi514r1Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_4.rule1_nondegenerate (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_4.rule1_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_4.rule1_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi514r2Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_4.rule2_nondegenerate (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_4.rule2_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_4.rule2_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi514r36Nondeg_feasible : finalInverseExamples_Feasible rubi514r36Nondeg (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi514r36Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    have sq : 0 < 1 + -w^2 := by nlinarith only [mul_pos (sub_pos.mpr h₂) (show 0 < 1+w by linarith)]
    have rn := (Real.sqrt_pos.2 sq).ne'
    norm_num [rubi514r36Nondeg, Defined, eval, Interp.real, inverseSample, abs_of_pos h₁, rn]
    all_goals domainCheck

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_four
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi514r41Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_4.rule47_nondegenerate (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_4.rule47_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_4.rule47_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi514r42Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_4.rule48_nondegenerate (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_4.rule48_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_4.rule48_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi516r29Nondeg_feasible : finalInverseExamples_Feasible rubi516r29Nondeg (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi516r29Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi516r29Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

end

end OSR.Toolkit
