module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.CalculusLogCut
public import OSR.Handoff.FinalInverseSupport
public import OSR.Handoff.FinalSubst
public import OSR.Handoff.Next2ArcoshDomain
public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrinomialSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C3.S3.Lemmas
public import OSR.Rubi.C3.S3_1_5.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec120
public import OSR.Toolkit.IntegrationRec25
public import OSR.Toolkit.IntegrationRec26
public import OSR.Toolkit.IntegrationRec27
public import OSR.Toolkit.IntegrationRec3
public import OSR.Toolkit.IntegrationRec66
public import OSR.Toolkit.IntegrationRec7
public import OSR.Toolkit.LocalSimp.FinalExp315R27
public import OSR.Toolkit.Logarithmic
public import OSR.Toolkit.Lp60Cx9
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_1_5

section
attribute [local simp] _root_.OSR.Toolkit.readSub _root_.OSR.Toolkit.finalExp315R27_readPred _root_.OSR.Toolkit.finalExp315R27_readMinusOne _root_.OSR.Toolkit.finalExp315R27_readCast
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;>
    first | assumption | omega | positivity | tauto | linarith | grind | skip)

/-- `S3_1_5.rule37_nondegenerate`, stated through its shared definition. -/
def rule37_nondegenerate : CRule := Toolkit.rubi315r27Nondeg

set_option maxHeartbeats 1000000 in
theorem rule37_nondegenerate_real : rule37_nondegenerate.Holds .real := by
  show Toolkit.rubi315r27Nondeg.Holds .real
  apply antiderivSubst_chain_open Calc.real Toolkit.rubi315r27Nondeg.body
    (Toolkit.rubi315r27Nondeg.integrals[0]!).2 (Toolkit.rubi315r27Nondeg.substs[0]!).2
    (OSR.FinalInverse.scale Toolkit.rubi315r27Nondeg.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [Toolkit.rubi315r27Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    ruleSimp [Toolkit.rubi315r27Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hq : intValue? (env "q") with _ | kq
  · have hh := hF.self_of_nhds
    ruleSimp [Toolkit.rubi315r27Nondeg, Defined, eval, Interp.real, hq] at hh
  have eq := (intValue?_eq _ _).1 hq
  have hn0 := hcs _ List.mem_cons_self
  ruleSimp [Toolkit.rubi315r27Nondeg, Cond.Holds, Defined, eval, Interp.real, en, ep, eq] at hn0
  have hpoint := hF.self_of_nhds
  ruleSimp [Toolkit.rubi315r27Nondeg, OSR.FinalInverse.scale, Defined, eval, Ok, d,
    Expr.varList, Interp.real, Calc.real, en, ep, eq] at hpoint
  have ht : t ≠ 0 := by grind
  have hpos : 0 < env "c" * t ^ kn := by grind
  have hc : env "c" ≠ 0 := by
    intro hz
    simp [hz] at hpos
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals ruleSimp [Toolkit.rubi315r27Nondeg, OSR.FinalInverse.scale, Defined, eval, Ok, d,
    Expr.varList, Interp.real, Calc.real, en, ep, eq]
  case refine_6 =>
    rw [predPower (x := t) (k := kn) (fun _ => ht)]
    field_simp [hc, ht]
  all_goals basicGuard

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

noncomputable def env (s : String) : ℂ :=
  if s = "c" then -1 else if s = "n" then 1 else 0

def phi (_ : String) (z : ℂ) : ℂ := z

/-- counterexample: With c = −1, n = 1 and p = q = 0, the original complex substitution log(−x) is discontinuous at x = 1. Substitute c·x^n and put the logarithm and its reciprocal Jacobian in the residual. The original real statement already holds. -/
theorem rule37_nondegenerate_counterexample_complex : ¬ rule37_nondegenerate.Holds .complex := by
  show ¬ Toolkit.rubi315r27Nondeg.Holds .complex
  show ¬ AntiderivSubstHolds Interp.complex "x" Toolkit.rubi315r27Nondeg.conditions
    Toolkit.rubi315r27Nondeg.body Toolkit.rubi315r27Nondeg.result Toolkit.rubi315r27Nondeg.integrals Toolkit.rubi315r27Nondeg.substs
  have i0 : intValue? (0 : ℂ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1 : ℂ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  intro rule
  have guards : ∀ g ∈ Toolkit.rubi315r27Nondeg.conditions, g.Holds Interp.complex env := by
    norm_num [Toolkit.rubi315r27Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, i0, i1, im1]
  have nonzero : ∀ᶠ w in 𝓝 (1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hdom : ∀ᶠ w in 𝓝 (1 : ℂ),
      Defined Interp.complex (Function.update env "x" w) Toolkit.rubi315r27Nondeg.body := by
    filter_upwards [nonzero] with w hw
    norm_num [Toolkit.rubi315r27Nondeg, Defined, eval, Interp.complex, env, i0, i1, im1, hw]
  have hphi : ∀ i ∈ Toolkit.rubi315r27Nondeg.integrals,
      HasDerivAt (phi i.1)
        (eval Interp.complex (Function.update env "x"
          (substAt Interp.complex env Toolkit.rubi315r27Nondeg.substs "x" i.1 (1 : ℂ))) i.2)
        (substAt Interp.complex env Toolkit.rubi315r27Nondeg.substs "x" i.1 (1 : ℂ)) := by
    intro i hi
    simp only [Toolkit.rubi315r27Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    change HasDerivAt id _ _
    convert hasDerivAt_id (Complex.log (-1)) using 1 <;>
      simp [Toolkit.rubi315r27Nondeg, eval, substAt, Interp.complex, env, i0, i1]
  have hc := ((rule env guards (1 : ℂ) hdom).2 phi hphi).2.continuousAt
  have hcneg : ContinuousAt (fun w : ℂ => Complex.log (-w)) 1 := by
    simpa [Toolkit.rubi315r27Nondeg, phi, eval, substEnv, substAt, Interp.complex, env, i0, i1, im1] using hc
  have hclog : ContinuousAt Complex.log (-1 : ℂ) := by
    have hneg : ContinuousAt (fun z : ℂ => -z) (-1) := continuousAt_neg
    have hnegT : Tendsto (fun z : ℂ => -z) (𝓝 (-1)) (𝓝 (1 : ℂ)) := by
      simpa using hneg.tendsto
    change Tendsto Complex.log (𝓝 (-1)) (𝓝 (Complex.log (-1)))
    have hcomp := hcneg.tendsto.comp hnegT
    simpa [Function.comp_def] using hcomp
  exact CalculusAudit.log_cut_discontinuous (by norm_num) (by norm_num) hclog

end

section
open OSR OSR.Calculus OSR.FinalSubst Filter Topology
open OSR.IntegrationNum1
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- Not the exported rule: an adjusted form of `rule37_nondegenerate` used for other variants. -/
def rule37_nondegenerate_proposal : CRule := { Toolkit.rubi315r27Nondeg with
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.var "x")))) (.var "q"))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))] }

theorem unlogged {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    (I : Interp K) (nzLog : ∀ z, I.lnDefined z → z≠0) :
    AntiderivSubstHolds I "x" rule37_nondegenerate_proposal.conditions rule37_nondegenerate_proposal.body rule37_nondegenerate_proposal.result
      rule37_nondegenerate_proposal.integrals rule37_nondegenerate_proposal.substs := by
  apply chain rule37_nondegenerate_proposal.body (rule37_nondegenerate_proposal.integrals[0]!).2 (rule37_nondegenerate_proposal.substs[0]!).2
    (coefficient rule37_nondegenerate_proposal.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:K) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have gn := hc _ (show rule37_nondegenerate_proposal.conditions[0]! ∈ rule37_nondegenerate_proposal.conditions by simp [rule37_nondegenerate_proposal,Toolkit.rubi315r27Nondeg])
  rnorm [rule37_nondegenerate_proposal,Toolkit.rubi315r27Nondeg,Cond.Holds,Defined,eval] at gn
  rcases hn : I.toInt? (env "n") with _ | kn
  · have H := hF.self_of_nhds
    rnorm [rule37_nondegenerate_proposal,Toolkit.rubi315r27Nondeg,Defined,eval,hn] at H
  rcases hp : I.toInt? (env "p") with _ | kp
  · have H := hF.self_of_nhds
    rnorm [rule37_nondegenerate_proposal,Toolkit.rubi315r27Nondeg,Defined,eval,hp] at H
  rcases hq : I.toInt? (env "q") with _ | kq
  · have H := hF.self_of_nhds
    rnorm [rule37_nondegenerate_proposal,Toolkit.rubi315r27Nondeg,Defined,eval,hq] at H
  have en := (I.toInt?_eq _ _).1 hn
  let u (w : K) := env "c"*w^kn
  have ht := hF.self_of_nhds
  rnorm [rule37_nondegenerate_proposal,Toolkit.rubi315r27Nondeg,coefficient,Defined,eval,im,hn,hp,hq] at ht hF ⊢
  have t0 : t≠0 := by tauto
  have logok : I.lnDefined (u t) := by tauto
  have c0 : env "c"≠0 := left_ne_zero_of_mul (nzLog _ logok)
  have du := (hasStrictDerivAt_zpow kn t (Or.inl t0)).const_mul (env "c")
  have slope : env "c"*((kn:K)*t^(kn-1))≠0 := by rw [←en]; exact mul_ne_zero c0 (mul_ne_zero gn (zpow_ne_zero _ t0))
  have onto : Filter.map u (𝓝 t) = 𝓝 (u t) := du.map_nhds_eq slope
  have transfer {P : K → Prop} (h : ∀ᶠ w in 𝓝 t, P (u w)) : ∀ᶠ v in 𝓝 (u t), P v := by
    rw [←onto]
    exact h
  have l : ∀ᶠ v in 𝓝 (u t), I.lnDefined v := transfer hF.1.1.1.2
  have nr : ∀ᶠ v in 𝓝 (u t), v≠0 := l.mono (fun v hv => nzLog v hv)
  refine ⟨gn, fun _ => hF.2, ⟨⟨⟨l,fun h => transfer (hF.1.1.2 h)⟩,⟨l,fun h => transfer (hF.1.2.2 h)⟩⟩,nr⟩, _, du.hasDerivAt, ?_⟩
  generalize (env "a"+env "b"*I.ln (env "c"*t^kn))^kp = A
  generalize (env "d"+env "e"*I.ln (env "c"*t^kn))^kq = B
  have pred : t^(kn-1)*t=t^kn := by simpa using (zpow_add_one₀ t0 (kn-1)).symm
  rw [←en]
  field_simp [gn,t0,c0,zpow_ne_zero kn t0]
  linear_combination -A*B*pred

theorem rubi315r27Nondeg_real : rule37_nondegenerate_proposal.Holds .real := unlogged Interp.real (fun _ h => ne_of_gt h)

theorem rubi315r27Nondeg_complex : rule37_nondegenerate_proposal.Holds .complex := unlogged Interp.complex (fun _ h => h)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx9.rubi315r1_counterexample_complex). -/
theorem rule1_counterexample_complex : ¬ rule1.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule1.conditions rule1.body rule1.result rule1.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) (1 : ℂ) rule1.body (by simp [rule1, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule1, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule1.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule1, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule1, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp60Cx9_cx_sqrt_eq_zero, Toolkit.lp60Cx9_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp60Cx9_cx_sqrt_2, Toolkit.lp60Cx9_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp60Cx9_cx_sqrt_3, Toolkit.lp60Cx9_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp60Cx9_cx_sqrt_4, Toolkit.lp60Cx9_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp60Cx9_cx_sqrt_5, Toolkit.lp60Cx9_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp60Cx9_cx_sqrt_6, Toolkit.lp60Cx9_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp60Cx9_cx_sqrt_7, Toolkit.lp60Cx9_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp60Cx9_cx_sqrt_8, Toolkit.lp60Cx9_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp60Cx9_cx_sqrt_9, Toolkit.lp60Cx9_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp60Cx9_cx_sqrt_10, Toolkit.lp60Cx9_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp60Cx9_cx_sqrt_11, Toolkit.lp60Cx9_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp60Cx9_cx_sqrt_12, Toolkit.lp60Cx9_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_3_1_5_r1 with non-degeneracy conditions (numerically checked) -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_3_1_5_r1_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2))) (.pow (.app2 .mul (.var "b") (.var "e")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.var "b") (.var "n"))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.ne (.app2 .mul (.var "b") (.var "e")) (.int 0)]
  priority := 9518
  description := "RUBI 3.1.5 #1"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:1" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#1"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule1_nondegenerate.conditions rule1_nondegenerate.body rule1_nondegenerate.result rule1_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rule1_nondegenerate.result) (rule1_nondegenerate.integrals[0]!.2) (lastCoefficient rule1_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule1_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g0 := hc (.ne (.app2 .mul (.var "b") (.var "e")) (.int 0)) (by simp [rule1_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0] at g0
  have hd := hF.self_of_nhds
  trigSimp [rule1_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0] at hd
  have hlog : 0 < ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))) := by
    change Interp.real.lnDefined _; clear * - hd; tauto
  have hnzlog : ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))) ≠ 0 := ne_of_gt hlog
  have hoklog : Calc.real.lnOk ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))) := hlog
  have logLeft := (mul_ne_zero_iff.mp hnzlog).1
  have logRight := (mul_ne_zero_iff.mp hnzlog).2
  have hroot : Interp.real.root ((env "a" + (env "b" * Interp.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) ((2)) ≠ 0 := by clear * - hd; tauto
  have hrad : 0 < (env "a" + (env "b" * Interp.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))))) := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) hroot.symm)
  have hrootok : Calc.real.rootOk ((env "a" + (env "b" * Interp.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) := hrad
  have hrad0 := hrad.le
  have hsquare : (Interp.real.root ((env "a" + (env "b" * Interp.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) ((2)))^2 = (env "a" + (env "b" * Interp.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n)))))) := Real.sq_sqrt hrad.le
  have src0 : n<0 → ((env "d" + (env "e" * t))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : n<0 → ((env "d" + (env "e" * t)))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "d" + (env "e" * t)))≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule1_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rule1_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rule1_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rule1_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigObligation (trigSimp [rule1_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef])
  · trigSimp [rule1_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hn, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, sinhDef, coshDef, d]
    have wn := consecutive_deriv ((env "d"+env "e"*t)) (n-1)
    rw [show n-1+1=n by omega, ← en] at wn
    generalize (Interp.real.root ((env "a" + (env "b" * Interp.real.ln ((env "c" * (((env "d" + (env "e" * t))) ^ (n))))))) ((2))) = S at hroot hsquare ⊢
    generalize (env "d"+env "e"*t)^(n-1) = N0 at wn ⊢
    generalize (env "d"+env "e"*t)^n = N at hnzlog logRight wn hsquare ⊢
    field_simp
    grobner

end

section
open OSR.Calculus OSR.IntegrationNum1

/-- The extra guard of the strengthened version still admits the branch-cut witness. -/
theorem rule37_counterexample_complex : ¬ rule37.Holds .complex := by
  intro original
  apply rule37_nondegenerate_counterexample_complex
  intro env _guards
  apply original env
  intro c hc
  simp [rule37] at hc

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_3_1_5_r13 with NeQ[d, 0] (numerically checked) -/
def rule15_nondegenerate : CRule where
  id := "integration.rubi_3_1_5_r13_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9030
  description := "rubi_3_1_5_r13 with NeQ[d, 0] (numerically checked)"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:13" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#13"

/-- rubi_3_1_5_r28 with NeQ[Multiply[g, Add[m, 1]], 0]; NeQ[Add[m, 1], 0] (numerically checked) -/
def rule39_nondegenerate : CRule where
  id := "integration.rubi_3_1_5_r28_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q"))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "q")) (.var "r")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "r", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  priority := 9077
  description := "rubi_3_1_5_r28 with NeQ[Multiply[g, Add[m, 1]], 0]; NeQ[Add[m, 1], 0] (numerically checked)"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:28" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#28"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi_3_1_5_r33 with NeQ[Multiply[b, n, Add[p, 1]], 0]; NeQ[r, 0] -/
def rule47_nondegenerate : CRule where
  id := "integration.rubi_3_1_5_r33_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.var "r")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "r", "m", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int 0), .ne (.app2 .mul (.var "d") (.var "e")) (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 9293
  description := "rubi_3_1_5_r33 with NeQ[Multiply[b, n, Add[p, 1]], 0]; NeQ[r, 0]"
  provenance := S3.Helpers.integrationRec111_migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:33" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#33"

theorem rule47_nondegenerate_real : rule47_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule47_nondegenerate.conditions rule47_nondegenerate.body rule47_nondegenerate.result rule47_nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hi2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), Interp.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : Interp.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (Interp.real_lt_rat _ _).1 h'
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule47_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hA0
  have hr0 : env "r" ≠ 0 := by have h := hc (.ne (.var "r") (.int 0)) (by simp [rule47_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  rcases hk_r : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rule47_nondegenerate, Defined, eval, Interp.real, hm1, hk_r, -Real.log_eq_zero] at h
  have h_r : env "r" = (kr : ℝ) := (intValue?_eq _ _).1 hk_r
  rcases hk_m : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule47_nondegenerate, Defined, eval, Interp.real, hm1, hk_r, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rule47_nondegenerate, Defined, eval, Interp.real, hm1, hk_r, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule47_nondegenerate, Defined, eval, Interp.real, hm1, hk_r, hk_m, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have g_p := hc (.gt (.var "p") (.int 0)) (by simp [rule47_nondegenerate])
  have hkp : 0 < kp := by
    simp only [Cond.Holds, Defined, eval, true_and] at g_p; simp only [h_p] at g_p; exact ord _ _ (by simpa using g_p)
  have ep1 : intValue? (env "p" + 1) = some (kp + 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ej1 : intValue? (env "m" + -1 * 1) = some (j - 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ej1' : intValue? (env "m" + -1) = some (j - 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hp0 : ¬ kp < 0 := by omega
  have hp1 : ¬ kp + 1 < 0 := by omega
  have hkr0 : kr ≠ 0 := by intro h; apply hr0; rw [h_r, h]; simp
  have hEne : ∀ w : ℝ, 0 < env "d" * (env "e" + env "f" * w ^ j) ^ kr → (env "e" + env "f" * w ^ j) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow kr hkr0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule47_nondegenerate.body →
      0 < env "d" * (env "e" + env "f" * w ^ j) ^ kr ∧ 0 < env "c" * w ^ i ∧ w ≠ 0 ∧ (j < 0 → w ≠ 0) := by
    intro w h
    simp [rule47_nondegenerate, Defined, eval, Interp.real, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero, hp0] at h
    first | tauto | (trace_state; sorry)
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule47_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    simp [Defined, eval, Interp.real, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero, hp1, h2, h3, hEne w h1]
    first | done | exact ⟨fun _ => h3, fun _ => h3⟩ | exact fun _ => h3 | exact fun _ => hEne w h1 | exact ⟨fun _ => h3, fun _ => hEne w h1⟩ | exact ⟨h4, fun _ => hEne w h1⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    simp [rule47_nondegenerate, Defined, eval, Interp.real, recEnv, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero, hp1, h1, h2, h3, hA0]
    first | done | exact ⟨h4, fun _ => h3⟩ | exact h4 | exact fun _ => hEne w h1 | exact ⟨fun _ => hEne w h1, h4⟩ | exact ⟨h4, fun _ => hEne w h1⟩ | exact ⟨⟨h4, fun _ => hEne w h1⟩, fun _ => h3⟩ | (trace_state; sorry)
  · simp only [rule47_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hp1', hp2', ht0, -⟩ := hBody t hF.self_of_nhds
    have hE0 := hEne t hp1'
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (j - 1) * (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp + 1) * (env "e" + env "f" * t ^ j)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero]
    have hEF : eval Interp.real (Function.update env "x" t) rule47_nondegenerate.body = Real.log (env "d" * (env "e" + env "f" * t ^ j) ^ kr) * (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp * t⁻¹ := by
      simp [rule47_nondegenerate, eval, Interp.real, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero]
    have hfun : (fun w => eval Interp.real (recEnv env (rule47_nondegenerate.integrals.map (·.1)) Φ "x" w) rule47_nondegenerate.result) =
        fun w => Real.log (env "d" * (env "e" + env "f" * w ^ j) ^ kr) * (env "a" + env "b" * Real.log (env "c" * w ^ i)) ^ (kp + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ + -1 * env "f" * env "m" * env "r" * (env "b" * env "n" * (env "p" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule47_nondegenerate, eval, Interp.real, recEnv, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hEd : HasDerivAt (fun w => (env "e" + env "f" * w ^ j)) (env "f" * ((j : ℝ) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inl ht0)).const_mul _).const_add _
    have hL1 := (Toolkit.hasDerivAt_log_monomial (env "d") (env "e" + env "f" * t ^ j) kr hp1').comp t hEd
    have hL2 := ((Toolkit.hasDerivAt_log_monomial (env "c") t i hp2').const_mul (env "b")).const_add (env "a")
    have hL2p := HasDerivAt.comp t (hasDerivAt_zpow (kp + 1) _ (Or.inr (by omega))) hL2
    refine (((hL1.mul hL2p).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [zpow_sub_one₀ ht0]
    all_goals first
      | (rw [show (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp + 1) = (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp * (env "a" + env "b" * Real.log (env "c" * t ^ i)) by rw [S3.integrationRec111_zpow_succ_of _ _ (Or.inr (by omega))]]
         generalize (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp = Lk
         generalize (env "a" + env "b" * Real.log (env "c" * t ^ i)) = L2
         generalize Real.log (env "d" * (env "e" + env "f" * t ^ j) ^ kr) = L1
         simp only [div_eq_mul_inv]
         generalize hEe : (env "e" + env "f" * t ^ j) = E at hE0 ⊢
         simp only [h_m, h_n, h_p, h_r] at *
         try casesm* _ ∧ _
         field_simp
         push_cast
         ring)
      | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, b = 1, c = 1, d = 1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi315r1_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule1_counterexample_real : ¬ rule1.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule1.conditions rule1.body rule1.result rule1.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) (1 : ℝ) (by simp [rule1, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec120_iv0, Toolkit.integrationRec120_iv1, Toolkit.integrationRec120_iv2, Toolkit.integrationRec120_iv3, Toolkit.integrationRec120_iv4, Toolkit.integrationRec120_ivm1, Toolkit.integrationRec120_ivm2, Toolkit.integrationRec120_ivm3, Toolkit.integrationRec120_ivm4, Toolkit.integrationRec120_ivm5, Toolkit.integrationRec120_ivm6, Toolkit.integrationRec120_ivm7, Toolkit.integrationRec120_ivm8, Toolkit.integrationRec120_ivm9, Toolkit.integrationRec120_ivm10, Toolkit.integrationRec120_ivm11, Toolkit.integrationRec120_ivm12, Toolkit.integrationRec120_ivnat, Toolkit.integrationRec120_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec120_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec120_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule1, Defined, eval, Interp.real, Toolkit.integrationRec120_iv0, Toolkit.integrationRec120_iv1, Toolkit.integrationRec120_iv2, Toolkit.integrationRec120_iv3, Toolkit.integrationRec120_iv4, Toolkit.integrationRec120_ivm1, Toolkit.integrationRec120_ivm2, Toolkit.integrationRec120_ivm3, Toolkit.integrationRec120_ivm4, Toolkit.integrationRec120_ivm5, Toolkit.integrationRec120_ivm6, Toolkit.integrationRec120_ivm7, Toolkit.integrationRec120_ivm8, Toolkit.integrationRec120_ivm9, Toolkit.integrationRec120_ivm10, Toolkit.integrationRec120_ivm11, Toolkit.integrationRec120_ivm12, Toolkit.integrationRec120_ivnat, Toolkit.integrationRec120_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec120_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec120_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule1.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule1, Defined, eval, Interp.real, Toolkit.integrationRec120_iv0, Toolkit.integrationRec120_iv1, Toolkit.integrationRec120_iv2, Toolkit.integrationRec120_iv3, Toolkit.integrationRec120_iv4, Toolkit.integrationRec120_ivm1, Toolkit.integrationRec120_ivm2, Toolkit.integrationRec120_ivm3, Toolkit.integrationRec120_ivm4, Toolkit.integrationRec120_ivm5, Toolkit.integrationRec120_ivm6, Toolkit.integrationRec120_ivm7, Toolkit.integrationRec120_ivm8, Toolkit.integrationRec120_ivm9, Toolkit.integrationRec120_ivm10, Toolkit.integrationRec120_ivm11, Toolkit.integrationRec120_ivm12, Toolkit.integrationRec120_ivnat, Toolkit.integrationRec120_ivneg, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 1/2, d = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi315r27_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule37_counterexample_real : ¬ rule37.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule37.conditions rule37.body rule37.result rule37.integrals rule37.substs
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivSubstHolds_result (fun s => if s = "c" then ((1 : ℝ) / 2) else if s = "d" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule37, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule37, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule37.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" then ((1 : ℝ) / 2) else if s = "d" then (1 : ℝ) else 0) "x"
      (substAt Interp.real (fun s => if s = "c" then ((1 : ℝ) / 2) else if s = "d" then (1 : ℝ) else 0) rule37.substs "x" h (1 : ℝ))))).getD 0)) ?_ ?_
  · simp [rule37, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule37, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule37, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, substEnv, substAt, List.lookup] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 2, d = 2, f = 2, m = 2, n = 2, p = 2, r = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi315r33_counterexample_real and rubi315r33_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule47_counterexample_real : ¬ rule47.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule47.conditions rule47.body rule47.result rule47.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "d" ∨ s = "f" ∨ s = "m" ∨ s = "n" ∨ s = "p" ∨ s = "r" then 2 else 0) (1 : ℝ) (by simp [rule47, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec25_iv0, Toolkit.integrationRec25_iv1, Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_iv3, Toolkit.integrationRec25_iv4, Toolkit.integrationRec25_ivm1, Toolkit.integrationRec25_ivm2, Toolkit.integrationRec25_ivm3] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule47, Defined, eval, Interp.real, Toolkit.integrationRec25_iv0, Toolkit.integrationRec25_iv1, Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_iv3, Toolkit.integrationRec25_iv4, Toolkit.integrationRec25_ivm1, Toolkit.integrationRec25_ivm2, Toolkit.integrationRec25_ivm3, hw] <;> exact ⟨lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (mul_ne_zero two_ne_zero (pow_ne_zero 2 hw)))), lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hw))⟩)
    (fun h w => w * (((rule47.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" ∨ s = "d" ∨ s = "f" ∨ s = "m" ∨ s = "n" ∨ s = "p" ∨ s = "r" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule47, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule47, Defined, eval, Interp.real, Toolkit.integrationRec25_iv0, Toolkit.integrationRec25_iv1, Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_iv3, Toolkit.integrationRec25_iv4, Toolkit.integrationRec25_ivm1, Toolkit.integrationRec25_ivm2, Toolkit.integrationRec25_ivm3, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- complex: counterexample at the branch cut of the principal logarithm: at a = e = 0 and b = c = n = p = d = f = r = q = 1 the integrand log x is defined near x = -1, but the result x log x - Φ(x) jumps across the cut (Lean theorem logPowLogPow_counterexample_complex). -/
theorem rule34_counterexample_complex : ¬ rule34.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule34.conditions rule34.body rule34.result
    rule34.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rule34.integrals.lookup h).map
        (eval Interp.complex (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" ∨ s = "d" ∨ s = "f" ∨ s = "r" ∨ s = "q" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_antiderivRecHolds_discont (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" ∨ s = "d" ∨ s = "f" ∨ s = "r" ∨ s = "q" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rule34, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec27_iv0, Toolkit.integrationRec27_iv1, Toolkit.integrationRec27_iv2, Toolkit.integrationRec27_ivm1]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rule34, Defined, eval, Interp.complex, Toolkit.integrationRec27_iv0, Toolkit.integrationRec27_iv1, Toolkit.integrationRec27_iv2, Toolkit.integrationRec27_ivm1, hv]
  · simp only [rule34, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval Interp.complex (recEnv (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" ∨ s = "d" ∨ s = "f" ∨ s = "r" ∨ s = "q" then 1 else 0 : String → ℂ)
        (rule34.integrals.map (·.1)) Φ "x" v) rule34.result) = fun w => (fun w l => w * l) w (Complex.log w) + (fun w => -Φ "I2" w) w := by
      funext w
      simp [rule34, eval, recEnv, Interp.complex, Toolkit.integrationRec27_iv0, Toolkit.integrationRec27_iv1, Toolkit.integrationRec27_iv2, Toolkit.integrationRec27_ivm1, Toolkit.ivs]
      try ring
    rw [hfun]
    exact Toolkit.not_continuous_clog_add (fun w l => w * l) (by fun_prop) (by intro h; have := congrArg Complex.im h; simp at this; linarith [Real.pi_pos])
      (fun w => -Φ "I2" w) (by simp only [hΦd]; fun_prop)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 2, e = 2, n = 2, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi315r13_counterexample_real and rubi315r13_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule15_counterexample_real : ¬ rule15.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule15.conditions rule15.body rule15.result rule15.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "e" ∨ s = "n" ∨ s = "p" then 2 else 0) (1 : ℝ) (by simp [rule15, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule15, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rule15.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" ∨ s = "e" ∨ s = "n" ∨ s = "p" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule15, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule15, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at c = 2, e = 2, n = 2, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi315r13_counterexample_real and rubi315r13_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule15_counterexample_complex : ¬ rule15.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule15.conditions rule15.body rule15.result rule15.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "e" ∨ s = "n" ∨ s = "p" then 2 else 0) (1 : ℂ) (by simp [rule15, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule15, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rule15.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "c" ∨ s = "e" ∨ s = "n" ∨ s = "p" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule15, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule15, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, b = 1, c = 1, d = 1, e = 1, f = 1, m = 1, p = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi315r28_counterexample_real and rubi315r28_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule39_counterexample_real : ¬ rule39.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule39.conditions rule39.body rule39.result rule39.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "f" ∨ s = "m" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℝ) (by simp [rule39, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule39, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rule39.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "f" ∨ s = "m" ∨ s = "p" ∨ s = "q" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule39, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule39, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, b = 1, c = 1, d = 1, e = 1, f = 1, m = 1, p = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi315r28_counterexample_real and rubi315r28_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule39_counterexample_complex : ¬ rule39.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule39.conditions rule39.body rule39.result rule39.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "f" ∨ s = "m" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℂ) (by simp [rule39, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule39, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rule39.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "f" ∨ s = "m" ∨ s = "p" ∨ s = "q" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule39, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule39, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at c = 2, d = 2, f = 2, m = 2, n = 2, p = 2, r = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi315r33_counterexample_real and rubi315r33_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule47_counterexample_complex : ¬ rule47.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule47.conditions rule47.body rule47.result rule47.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "d" ∨ s = "f" ∨ s = "m" ∨ s = "n" ∨ s = "p" ∨ s = "r" then 2 else 0) (1 : ℂ) (by simp [rule47, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule47, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rule47.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "c" ∨ s = "d" ∨ s = "f" ∨ s = "m" ∨ s = "n" ∨ s = "p" ∨ s = "r" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule47, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule47, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.5 #13** with `d ≠ 0`: `1/x - e/(d + e x) = d/(x (d + e x))`.** -/
theorem rubi315r13Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule15_nondegenerate.conditions rule15_nondegenerate.body rule15_nondegenerate.result rule15_nondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule15_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hk_p : I.toInt? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_nondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (i : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_nondegenerate, Defined, eval, hk_p, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h0 := hF.self_of_nhds
  simp [rule15_nondegenerate, Defined, eval, hk_p, hk_n, Toolkit.integrationRec66_toInt?_neg_one] at h0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rule15_nondegenerate, Defined, eval, hk_p, hk_n, Toolkit.integrationRec66_toInt?_neg_one] at hw
      simp [Defined, eval, hk_p, hk_n, Toolkit.integrationRec66_toInt?_neg_one]
      first
        | done
        | exact hw.1
        | exact ⟨⟨fun h => hw.1.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨hw.1, hw.2.1⟩
        | exact ⟨hw.1, hw.2.2⟩
        | exact ⟨⟨fun h => by
            by_cases hm : mm < 0
            · exact hw.1.1 hm
            · exact hw.2.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨⟨⟨hw.1.1.1, fun h => hw.1.1.2 (by omega)⟩, hw.1.2⟩, hw.2⟩
        | exact ⟨⟨fun _ => hw.2, hw.1.1.1, hw.1.1.2⟩, hw.1.2⟩
  · exact Eventually.of_forall fun w => by simp [rule15_nondegenerate, Defined, eval, recEnv, Toolkit.integrationRec66_toInt?_neg_one, hd0]
  · simp only [rule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (((env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i * (t)⁻¹)) t := by
      convert hΦ1 using 1
      simp [eval, hk_p, hk_n, Toolkit.integrationRec66_toInt?_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i * (env "d" + (env "e" * t))⁻¹)) t := by
      convert hΦ2 using 1
      simp [eval, hk_p, hk_n, Toolkit.integrationRec66_toInt?_neg_one]
    have hEF : eval I (Function.update env "x" t) rule15_nondegenerate.body = ((env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i * (t * (env "d" + (env "e" * t)))⁻¹) := by
      simp [rule15_nondegenerate, eval, hk_p, hk_n, Toolkit.integrationRec66_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (rule15_nondegenerate.integrals.map (·.1)) Φ "x" w) rule15_nondegenerate.result) =
        fun w => (((1 * (env "d")⁻¹) * Φ "I1" w) + ((((-1) * env "e") * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rule15_nondegenerate, eval, recEnv, Toolkit.integrationRec66_toInt?_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    rw [mul_inv]
    have hx : t * t⁻¹ = 1 := mul_inv_cancel₀ (by simp_all)
    have hD : (env "d" + (env "e" * t)) * (env "d" + (env "e" * t))⁻¹ = 1 := mul_inv_cancel₀ (by simp_all)
    have hd : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd0
    generalize (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i = Lp
    generalize t⁻¹ = xi at hx ⊢
    generalize (env "d" + (env "e" * t))⁻¹ = Di at hD ⊢
    generalize (env "d")⁻¹ = di at hd ⊢
    linear_combination (Lp * xi * Di) * hd + (Lp * env "e" * di * Di) * hx - (Lp * di * xi) * hD

theorem rule15_nondegenerate_real : rule15_nondegenerate.Holds .real :=
  rubi315r13Nondeg_holds Interp.real

theorem rule15_nondegenerate_complex : rule15_nondegenerate.Holds .complex :=
  rubi315r13Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- Integration by parts for a product of two powers of logarithms, over ℝ. -/
theorem rule34_real : rule34.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule34.conditions rule34.body
    rule34.result rule34.integrals
  intro env hc t hF
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rule34])
  have hgq := hc (.gt (.var "q") (.int 0)) (by simp [rule34])
  have hip := hc (.int (.var "p")) (by simp [rule34])
  have hiq := hc (.int (.var "q")) (by simp [rule34])
  obtain ⟨-, p, hkp⟩ := hip
  obtain ⟨-, q, hkq⟩ := hiq
  simp only [Cond.Holds, Defined, eval, Interp.real, true_and] at hgp hgq hkp hkq
  have hp : 0 < p := by rw [Toolkit.iv_val hkp] at hgp; exact_mod_cast hgp
  have hq : 0 < q := by rw [Toolkit.iv_val hkq] at hgq; exact_mod_cast hgq
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34, Defined, eval, Interp.real, hkn] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34, Defined, eval, Interp.real, hkr] at h
  have hp1 : intValue? (env "p" + -1) = some (p - 1) :=
    (intValue?_eq _ _).2 (by rw [Toolkit.iv_val hkp]; push_cast; ring)
  have hq1 : intValue? (env "q" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [Toolkit.iv_val hkq]; push_cast; ring)
  have hp1n : ¬ p - 1 < 0 := by omega
  have hq1n : ¬ q - 1 < 0 := by omega
  have hpn : ¬ p < 0 := by omega
  have hqn : ¬ q < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule34.body →
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n ∧ (r < 0 → w ≠ 0) ∧ 0 < env "f" * w ^ r := by
    intro w h
    simp [rule34, Defined, eval, Interp.real, hkn, hkr, hkp, hkq, hpn, hqn] at h
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule34, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨h1, h2, h3, h4⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkn, hkr, hkp, hkq, hp1, hq1, hpn, hqn, hp1n, hq1n]
      exact ⟨⟨h1, h2⟩, h3, h4⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [rule34, Defined, eval, Interp.real, recEnv, hkn, hkr, hkp, hkq, hpn, hqn]
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  · simp only [rule34, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨-, hc0, -, hf0⟩ := hD t hF.self_of_nhds
    set L1 : ℝ → ℝ := fun w => env "a" + env "b" * Real.log (env "c" * w ^ n) with hL1
    set L2 : ℝ → ℝ := fun w => env "d" + env "e" * Real.log (env "f" * w ^ r) with hL2
    have hd1 : HasDerivAt L1 (env "b" * ((n : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t n hc0).const_mul _).const_add _
    have hd2 : HasDerivAt L2 (env "e" * ((r : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t r hf0).const_mul _).const_add _
    have hP : HasDerivAt (fun w => L1 w ^ p) ((p : ℝ) * L1 t ^ (p - 1) * (env "b" * ((n : ℝ) / t))) t :=
      (hasDerivAt_zpow p (L1 t) (Or.inr hp.le)).comp t hd1
    have hQ : HasDerivAt (fun w => L2 w ^ q) ((q : ℝ) * L2 t ^ (q - 1) * (env "e" * ((r : ℝ) / t))) t :=
      (hasDerivAt_zpow q (L2 t) (Or.inr hq.le)).comp t hd2
    have key := ((((hasDerivAt_id t).mul hP).mul hQ).add (hΦ1.const_mul
      (-1 * env "e" * env "q" * env "r"))).add (hΦ2.const_mul (-1 * env "b" * env "n" * env "p"))
    convert key using 1
    · funext w
      simp [rule34, eval, recEnv, Interp.real, hkn, hkr, hkp, hkq, hL1, hL2]
    · simp [rule34, eval, Interp.real, hkn, hkr, hkp, hkq, hp1, hq1, hL1, hL2]
      have e1 := Toolkit.mul_div_of_log_monomial _ t n hc0
      have e2 := Toolkit.mul_div_of_log_monomial _ t r hf0
      rw [Toolkit.iv_val hkn, Toolkit.iv_val hkr, Toolkit.iv_val hkp, Toolkit.iv_val hkq]
      generalize env "a" + env "b" * Real.log (env "c" * t ^ n) = A
      generalize env "d" + env "e" * Real.log (env "f" * t ^ r) = B
      linear_combination (-(p : ℝ) * env "b" * A ^ (p - 1) * B ^ q) * e1 +
        (-(q : ℝ) * env "e" * A ^ p * B ^ (q - 1)) * e2

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem toInt?_neg_one (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem zpow_succ_of (A : 𝕜) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A ^ (k + 1) = A ^ k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_succ]

theorem toInt?_two (I : Interp 𝕜) : I.toInt? (2 : 𝕜) = some 2 :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt?_four (I : Interp 𝕜) : I.toInt? (4 : 𝕜) = some 4 :=
  (I.toInt?_eq _ _).2 (by simp)

/-- **3.1.5 #28** with `g (m + 1) ≠ 0`, `p > 0` and `q > 0`, over ℝ: integration by parts, from
`x (n/x) = n` and `x (r/x) = r`. -/
theorem rule39_nondegenerate_real : rule39_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule39_nondegenerate.conditions rule39_nondegenerate.body
    rule39_nondegenerate.result rule39_nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hW1 : env "g" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule39_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW2 : env "m" + 1 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rule39_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rule39_nondegenerate])
  have hgq := hc (.gt (.var "q") (.int 0)) (by simp [rule39_nondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule39_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rule39_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule39_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hkq] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule39_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hkq, hkn] at h
  rcases hkr : intValue? (env "r") with _ | rr
  · exfalso
    have h := hF.self_of_nhds
    simp [rule39_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hkq, hkn, hkr] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hkm
  have h_p : env "p" = (i : ℝ) := (intValue?_eq _ _).1 hkp
  have h_q : env "q" = (l : ℝ) := (intValue?_eq _ _).1 hkq
  have h_n : env "n" = (j : ℝ) := (intValue?_eq _ _).1 hkn
  have h_r : env "r" = (rr : ℝ) := (intValue?_eq _ _).1 hkr
  have hi : 0 < i := by
    simp only [Cond.Holds, Defined, eval, Interp.real, true_and] at hgp
    rw [h_p] at hgp; exact_mod_cast hgp
  have hl : 0 < l := by
    simp only [Cond.Holds, Defined, eval, Interp.real, true_and] at hgq
    rw [h_q] at hgq; exact_mod_cast hgq
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : intValue? (env "p" + -1 * 1) = some (i - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2' : intValue? (env "p" + -1) = some (i - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e3 : intValue? (env "q" + -1 * 1) = some (l - 1) := (intValue?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have e3' : intValue? (env "q" + -1) = some (l - 1) := (intValue?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule39_nondegenerate.body →
      ((k < 0 → ¬env "g" = 0 ∧ ¬w = 0) ∧
        ((j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j) ∧ (i < 0 → ¬(env "a" + env "b" * Real.log (env "c" * w ^ j)) = 0)) ∧
      ((rr < 0 → ¬w = 0) ∧ 0 < env "f" * w ^ rr) ∧ (l < 0 → ¬(env "d" + env "e" * Real.log (env "f" * w ^ rr)) = 0) := by
    intro w h
    simpa [rule39_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hkq, hkn, hkr] using h
  have hW1' := hW1
  simp only [ne_eq, mul_eq_zero, not_or] at hW1'
  refine ⟨fun i' hi' => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule39_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkp, hkq, hkn, hkr, e2, e2', e3, e3']
      first
        | exact ⟨⟨h1, h2, h3⟩, h4, fun h => absurd h (by omega)⟩
        | exact ⟨⟨h1, h2, fun h => absurd h (by omega)⟩, h4, h5⟩
        | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [rule39_nondegenerate, Defined, eval, Interp.real, recEnv, hkp, hkq, hkn, hkr, e1, hm1]
    first
      | exact ⟨⟨⟨fun h => h1 (by omega), h2, h3⟩, h4, h5⟩, hW1'⟩
      | exact ⟨⟨⟨⟨fun h => h1 (by omega), h2, h3⟩, h4, h5⟩, hW1'⟩, hW2⟩
      | (trace_state; sorry)
  · simp only [rule39_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨⟨hk0, ⟨-, hc0⟩, -⟩, ⟨-, hf0⟩, -⟩ := hD t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ i * (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ (l - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkp, hkn, hkr, e3, e3']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (i - 1) * (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ l) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, hkq, hkn, hkr, e2, e2']
    have hEF : eval Interp.real (Function.update env "x" t) rule39_nondegenerate.body = (env "g" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ i * (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ l := by
      simp [rule39_nondegenerate, eval, Interp.real, hkm, hkp, hkq, hkn, hkr]
    set u1 := (env "g" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "m" + 1)⁻¹ with hu2_def
    have hU1 : env "g" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval Interp.real (recEnv env (rule39_nondegenerate.integrals.map (·.1)) Φ "x" w) rule39_nondegenerate.result) =
        fun w => (env "g" * w) ^ (k + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) ^ i * (env "d" + env "e" * Real.log (env "f" * w ^ rr)) ^ l * u1 + -1 * env "e" * env "q" * env "r" * u2 * Φ "I1" w +
          -1 * env "b" * env "n" * env "p" * u2 * Φ "I2" w := by
      funext w
      simp [rule39_nondegenerate, eval, Interp.real, recEnv, hkp, hkq, hkn, hkr, e1, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hz : (env "g" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hz0 : (env "g" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hd2 : HasDerivAt (fun w => (env "d" + env "e" * Real.log (env "f" * w ^ rr))) (env "e" * ((rr : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t rr hf0).const_mul _).const_add _
    have hGd : HasDerivAt (fun w => (env "g" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "g" * t) ^ (k + 1 - 1) * (env "g" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "g"))
    have hAd := (hasDerivAt_zpow i _ (Or.inr hi.le)).comp t hd1
    have hBd := (hasDerivAt_zpow l _ (Or.inr hl.le)).comp t hd2
    refine ((((hGd.mul hAd).mul hBd).mul_const u1).add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    have hAi : (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ i = (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (i - 1) * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      rw [← zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have hBl : (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ l = (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ (l - 1) * (env "d" + env "e" * Real.log (env "f" * t ^ rr)) := by
      rw [← zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [zpow_succ_of _ _ hz0, hAi, hBl]
    have htX1 := Toolkit.mul_div_of_log_monomial _ t j hc0
    have htX2 := Toolkit.mul_div_of_log_monomial _ t rr hf0
    generalize (env "g" * t) ^ k = P
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (i - 1) = Ya
    generalize (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ (l - 1) = Yb
    generalize Real.log (env "c" * t ^ j) = L1 at htX1 ⊢
    generalize Real.log (env "f" * t ^ rr) = L2 at htX2 ⊢
    generalize (j : ℝ) / t = X1 at htX1 ⊢
    generalize (rr : ℝ) / t = X2 at htX2 ⊢
    clear_value u1 u2
    simp only [h_m, h_p, h_q, h_n, h_r] at hU1 hU2 ⊢
    push_cast
    linear_combination
      (P * Ya * (env "a" + env "b" * L1) * Yb * (env "d" + env "e" * L2) +
        (P * Ya * Yb * (env "d" + env "e" * L2) * env "b" * (i : ℝ) * (j : ℝ) +
          P * Ya * (env "a" + env "b" * L1) * Yb * env "e" * (l : ℝ) * (rr : ℝ)) * u2) * hU1 -
      ((P * Ya * Yb * (env "d" + env "e" * L2) * env "b" * (i : ℝ) * (j : ℝ) +
          P * Ya * (env "a" + env "b" * L1) * Yb * env "e" * (l : ℝ) * (rr : ℝ)) * env "g" * u1) * hU2 +
      (P * Ya * Yb * (env "d" + env "e" * L2) * env "b" * (i : ℝ) * env "g" * u1) * htX1 +
      (P * Ya * (env "a" + env "b" * L1) * Yb * env "e" * (l : ℝ) * env "g" * u1) * htX2

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.5 #23: rewriting as the same integral. -/
theorem rubi315r23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule32.conditions
      rule32.body rule32.result
      rule32.integrals := by
  intro env hcs t hF
  simp [rule32, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule32_fractional_real : rule32.HoldsF .real :=
  rubi315r23_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule32_fractional_complex : rule32.HoldsF .complex :=
  rubi315r23_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.1.5 #25: rewriting as the same integral. -/
theorem rubi315r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions
      rule35.body rule35.result
      rule35.integrals := by
  intro env _ t hF
  simp [rule35, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule35_fractional_real : rule35.HoldsF .real :=
  rubi315r25_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule35_fractional_complex : rule35.HoldsF .complex :=
  rubi315r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.1.5 #29: rewriting as the same integral. -/
theorem rubi315r29_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule40.conditions
      rule40.body rule40.result
      rule40.integrals := by
  intro env _ t hF
  simp [rule40, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule40_fractional_real : rule40.HoldsF .real :=
  rubi315r29_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule40_fractional_complex : rule40.HoldsF .complex :=
  rubi315r29_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.1.5 #30: rewriting as the same integral. -/
theorem rubi315r30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions
      rule44.body rule44.result
      rule44.integrals := by
  intro env _ t hF
  simp [rule44, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule44_fractional_real : rule44.HoldsF .real :=
  rubi315r30_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule44_fractional_complex : rule44.HoldsF .complex :=
  rubi315r30_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.5 #13: splitting into two integrals. -/
theorem rubi315r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions
      rule15_nondegenerate.body rule15_nondegenerate.result
      rule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule15_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ := hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ P.powDefined x (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * ln1 = z3 at *
  generalize hz6 : d + e * t = z6 at *
  field_simp
  subst hz3 hz6
  grind

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real :=
  rubi315r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

/-- 3.1.5 #28: splitting into two integrals. -/
theorem rubi315r28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule39_nondegenerate.conditions
      rule39_nondegenerate.body rule39_nondegenerate.result
      rule39_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule39_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, hbf⟩, hbg⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := lc.ln_ne _ hbf.self_of_nhds
  have hbg0 := K.ne_zero _ _ hbg.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * I.ln (f * P.pow x r)) (q + (-1)) :=
    hbg.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => g * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.ln (c * P.pow v n)) hbd.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d + e * I.ln (f * P.pow v r)) hbg.self_of_nhds
    (((chain (f := fun v => f * P.pow v r) (lc.ln _ hbf.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbe.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * I.ln (f * P.pow t r)) (q + (-1)) = P.pow (d + e * I.ln (f * P.pow t r))
    q / (d + e * I.ln (f * P.pow t r)) ^ 1 := by
    rw [K.pow_shift hbg0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbg0)).symm
  have hp2 : P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = P.pow (a + b * I.ln (c * P.pow t n))
    p / (a + b * I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (g * t) (m + 1) = P.pow (g * t) m * (g * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbg hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (d + e * I.ln (f * P.pow t r)) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = W2 at *
  generalize P.pow (d + e * I.ln (f * P.pow t r)) q = W3 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W4 at *
  generalize P.pow (g * t) (m + 1) = W5 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize I.ln (f * P.pow t r) = ln2 at *
  generalize P.pow (g * t) m = W6 at *
  generalize P.pow t n = W7 at *
  generalize P.pow t r = W8 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hz7 : d + e * ln2 = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4 hz7
  grind

theorem rule39_nondegenerate_fractional_real : rule39_nondegenerate.HoldsF .real :=
  rubi315r28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

/-- 3.1.5 #33: raising `p` by 1. -/
theorem rubi315r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule47_nondegenerate.conditions
      rule47_nondegenerate.body rule47_nondegenerate.result
      rule47_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule47_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, hbe⟩, hbf⟩, hbg⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := K.ne_of_closed_neg_one hbg.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbf.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬e + f * P.pow x (m) = 0 ∨ P.powDefined (e + f * P.pow x m) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg] with x hba hbb hbc hbd hbe hbf hbg
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbf0 := K.ne_zero _ _ hbf
    have hbg0 := K.ne_of_closed_neg_one hbg
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((chain (f := fun v => d * P.pow (e + f * P.pow v m) r) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => e + f * P.pow v m) hbb.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.ln (c * P.pow v n)) hd2.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_shift hbf0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbg hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize I.ln (d * P.pow (e + f * P.pow t m) r) = ln1 at *
  generalize P.pow (e + f * P.pow t m) r = W3 at *
  generalize I.ln (c * P.pow t n) = ln2 at *
  generalize P.pow t (m + (-1)) = W4 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz2 : e + f * W5 = z2 at *
  generalize hz6 : a + b * ln2 = z6 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz6
  grind

theorem rule47_nondegenerate_fractional_real : rule47_nondegenerate.HoldsF .real :=
  rubi315r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

/-- 3.1.5 #27: rewriting as another integral. -/
theorem rubi315r27Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivSubstHoldsF I P "x" Toolkit.rubi315r27Nondeg.conditions
      Toolkit.rubi315r27Nondeg.body Toolkit.rubi315r27Nondeg.result
      Toolkit.rubi315r27Nondeg.integrals Toolkit.rubi315r27Nondeg.substs := by
  intro env hcs t hF
  simp [Toolkit.rubi315r27Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, hbe⟩, hbf⟩, hbg⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := K.ne_of_closed_neg_one hbg.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.ln (c * P.pow t n)), P.powDefined (a + b * x) p :=
    (((hasDerivAt_id' (I.ln (c * P.pow t n))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (I.ln (c * P.pow t n)), P.powDefined (d + e * x) q :=
    (((hasDerivAt_id' (I.ln (c * P.pow t n))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbf.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => I.ln (c * P.pow v n)) h1
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _).congr_deriv ?_
  clear hu1 hu2 hba hbb hbc hbd hbe hbf hbg h1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * I.ln (c * P.pow t n)) q = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * ln1 = z3 at *
  generalize hz6 : d + e * ln1 = z6 at *
  field_simp
  subst hz3 hz6
  grind

theorem rule37_nondegenerate_fractional_real : rule37_nondegenerate.HoldsF .real := by
  show Toolkit.rubi315r27Nondeg.HoldsF .real
  exact rubi315r27Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.5 #1: rewriting as another integral. -/
theorem rubi315r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule1_nondegenerate.conditions
      rule1_nondegenerate.body rule1_nondegenerate.result
      rule1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne hbe.self_of_nhds (K.ne_of_closed_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).fun_mul
    (chain (f := fun v => a + b * I.ln (c * P.pow (d + e * v) n))
    (ic.root _ hbe.self_of_nhds hbfu0) (((chain (f := fun v => c * P.pow (d + e * v) n)
    (lc.ln _ hbb.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1
  generalize I.root (a + b * I.ln (c * P.pow (d + e * t) n)) 2 = z1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (d + e * t) n = W1 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rule1_nondegenerate_fractional_real : rule1_nondegenerate.HoldsF .real :=
  rubi315r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real LogCalc.real

end

end OSR.Rubi.S3_1_5
