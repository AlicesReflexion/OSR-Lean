module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Calculus
public import OSR.Handoff.FinalInverseLocal
public import OSR.Handoff.FinalInverseSupport
public import OSR.Handoff.NextInvSupport
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C5.S5_1_6.Proofs2
public import OSR.Rule
public import OSR.Toolkit.InverseTrigonometric
public import OSR.Toolkit.LocalSimp.FinalInversePowers
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.finalInversePowers_readTwo _root_.OSR.Toolkit.finalInversePowers_readPlus _root_.OSR.Toolkit.finalInversePowers_readMinusOne _root_.OSR.Toolkit.finalInversePowers_readMinus _root_.OSR.Toolkit.finalInversePowers_readCast
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

theorem strictLower {f : ℝ → ℝ} {u t slope : ℝ} (df : HasDerivAt f slope t)
    (ns : slope ≠ 0) (dom : ∀ᶠ w in 𝓝 t, u ≤ f w) : u < f t := by
  rcases dom.self_of_nhds.lt_or_eq with hl|he
  · exact hl
  · have hmin : IsLocalMin f t := by
      change ∀ᶠ w in 𝓝 t, f t ≤ f w
      rwa [← he]
    exact False.elim (ns (hmin.hasDerivAt_eq_zero df))

theorem strictUpper {f : ℝ → ℝ} {u t slope : ℝ} (df : HasDerivAt f slope t)
    (ns : slope ≠ 0) (dom : ∀ᶠ w in 𝓝 t, f w ≤ u) : f t < u := by
  rcases dom.self_of_nhds.lt_or_eq with hl|he
  · exact hl
  · have hmax : IsLocalMax f t := by
      change ∀ᶠ w in 𝓝 t, f w ≤ f t
      rwa [he]
    exact False.elim (ns (hmax.hasDerivAt_eq_zero df))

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

end OSR.Toolkit
