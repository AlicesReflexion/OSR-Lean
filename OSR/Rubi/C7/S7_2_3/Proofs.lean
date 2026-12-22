module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.FractionalPower.ComplexArccosh
public import OSR.Handoff.FinalInverseLocal
public import OSR.Handoff.FinalInverseSupport
public import OSR.Handoff.Next2ArcoshDomain
public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.NextInvSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C7.S7_2.Lemmas
public import OSR.Rubi.C7.S7_2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.FinalInverseScale
public import OSR.Toolkit.IntegrationRec243
public import OSR.Toolkit.LocalSimp.FinalInverseScale
public import OSR.Toolkit.LocalSimp.Lp37InverseCosh
public import OSR.Toolkit.LocalSimp.RealSourcesC
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section4_7StatedCounterexamplesMore
public import OSR.Toolkit.Section7_2_3StatedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2_3

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_2_3_r18 with non-degeneracy conditions (numerically checked) -/
def rule20_nondegenerate : CRule where
  id := "integration.rubi_7_2_3_r18_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.int (-1))))) (.app2 .mul (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p")) (.pow (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "d1", "e1", "d2", "e2", "n", "p"]
  conditions := [.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1")),
    .eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2")),
    .int (.app2 .mul (.int 2) (.var "p")),
    .gt (.app2 .mul (.int 2) (.var "p")) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "c")) (.int 0)]
  priority := 19640
  description := "RUBI 7.2.3 #18"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n:18" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n.m#18"

end

section
attribute [local simp] _root_.OSR.Toolkit.finalInverseScale_readTwo _root_.OSR.Toolkit.finalInverseScale_readPlus _root_.OSR.Toolkit.finalInverseScale_readMinusOne _root_.OSR.Toolkit.finalInverseScale_readMinus _root_.OSR.Toolkit.finalInverseScale_readDouble _root_.OSR.Toolkit.finalInverseScale_readCast
open OSR.Next2 OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

set_option maxHeartbeats 1400000 in
theorem rule20_nondegenerate_real : rule20_nondegenerate.Holds .real := by
  apply FinalInverse.localScaleSubst rule20_nondegenerate.body (rule20_nondegenerate.integrals[0]!).2 (rule20_nondegenerate.substs[0]!).2 (FinalInverse.scale rule20_nondegenerate.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rule20_nondegenerate, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rule20_nondegenerate, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ (show rule20_nondegenerate.conditions[0]! ∈ _ by simp [rule20_nondegenerate])
  ruleSimp [rule20_nondegenerate,Cond.Holds,Defined,eval,Interp.real,ep, en] at g0
  have g1 := hcs _ (show rule20_nondegenerate.conditions[1]! ∈ _ by simp [rule20_nondegenerate])
  ruleSimp [rule20_nondegenerate,Cond.Holds,Defined,eval,Interp.real,ep, en] at g1
  have g3 := hcs _ (show rule20_nondegenerate.conditions[3]! ∈ _ by simp [rule20_nondegenerate])
  ruleSimp [rule20_nondegenerate,Cond.Holds,Defined,eval,Interp.real,ep, en] at g3
  have g4 := hcs _ (show rule20_nondegenerate.conditions[4]! ∈ _ by simp [rule20_nondegenerate])
  ruleSimp [rule20_nondegenerate,Cond.Holds,Defined,eval,Interp.real,ep, en] at g4
  have hw := hF.self_of_nhds
  ruleSimp [rule20_nondegenerate, FinalInverse.scale, Defined, eval, Interp.real, ep, en] at hw
  repeat' casesm* _ ∧ _
  have vint : kn<0 → (env "a"+env "b"*Real.arcosh (env "c"*t)) ≠0 := by assumption
  have hb : env "b" ≠0 := by assumption
  have hc : env "c"≠0 := by assumption
  have pint : 0 ≤ kp := by omega
  have phase := FinalInverse.recover (env "a") (env "b") (Real.arcosh (env "c"*t)) hb
  have ct := arcosh_interior (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rule20_nondegenerate, FinalInverse.scale, Defined, eval, Interp.real, ep, en] at hw
    tauto)
  have openW : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (lt_mem_nhds ct)
  have ps : 0 < 1+env "c"*t := by linarith
  have ns : 0 < -1+env "c"*t := by linarith
  have r0 := mul_ne_zero (Real.sqrt_pos.2 ps).ne' (Real.sqrt_pos.2 ns).ne'
  have r2 : (Real.sqrt (1+env "c"*t)*Real.sqrt (-1+env "c"*t))^2 = ((1+env "c"*t)*(-1+env "c"*t)) := by rw [mul_pow, Real.sq_sqrt ps.le, Real.sq_sqrt ns.le]
  have hbase := Real.cosh_arcosh ct.le
  have hroot := Real.sinh_arcosh ct.le
  rw [show (env "c"*t)^2-1=((1+env "c"*t)*(-1+env "c"*t)) by ring, Real.sqrt_mul ps.le] at hroot
  have f1 (w:ℝ) : env "d1"+env "e1"*w=env "d1"*(1+env "c"*w) := by rw [g0]; ring
  have f2 (w:ℝ) : env "d2"+env "e2"*w=(-env "d2")*(-1+env "c"*w) := by rw [g1]; ring
  refine ⟨(env "b"*env "c")⁻¹*((env "d1")^kp*(-env "d2")^kp),(env "b"*env "c")*(Real.sqrt (1+env "c"*t)*Real.sqrt (-1+env "c"*t))⁻¹,?_,?_,?_,?_⟩
  · filter_upwards [hF,openW] with w hw ow
    ruleSimp [rule20_nondegenerate, FinalInverse.scale, Defined, eval, Interp.real, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have w1 : 0 < 1+env "c"*w := by linarith only [ow]
    have w2 : 0 < -1+env "c"*w := by linarith only [ow]
    have n1 := w1.ne'
    have n2 := w2.ne'
    have ne1 := zpow_ne_zero kp n1
    have ne2 := zpow_ne_zero kp n2
    simp only [f1,f2,mul_zpow]
    ruleSimp [ne1,ne2,n1,n2]
    basicGuard
  · have vnear : ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arcosh (env "c"*t)), kn<0 → u≠0 := by
      by_cases hz : kn<0
      · exact (eventually_ne_nhds (vint hz)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hz h)
    change ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arcosh (env "c"*t)), Defined Interp.real (Function.update env "x" u) (rule20_nondegenerate.integrals[0]!).2
    filter_upwards [vnear] with u hu
    ruleSimp [rule20_nondegenerate, FinalInverse.scale, Defined, eval, Interp.real, ep, en, hb]
    basicGuard
  · change HasDerivAt (fun w => env "a"+env "b"*Real.arcosh (env "c"*w)) ((env "b"*env "c")*(Real.sqrt (1+env "c"*t)*Real.sqrt (-1+env "c"*t))⁻¹) t
    exact arcosh_affine ct
  · ruleSimp [rule20_nondegenerate, FinalInverse.scale, Defined, eval, Interp.real, ep, en,phase,hroot,hbase]
    rw [Toolkit.doublePower _ _ r0, r2, f1, f2]
    simp only [mul_zpow]
    finishField

end

section
attribute [local simp] _root_.OSR.Toolkit.lp37InverseCosh_readTwo _root_.OSR.Toolkit.lp37InverseCosh_readMinusOne
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "unpack" : tactic => `(tactic| first | tauto | grind)
local syntax "simplifyOnly" simpArgs : tactic
macro_rules
  | `(tactic| simplifyOnly [$xs,*]) => `(tactic| simp only [$xs,*])

theorem rule16_source_real : rule16_source.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule16_source.conditions rule16_source.body rule16_source.result rule16_source.integrals rule16_source.substs
  intro env guards t source
  have gi := guards _ (show rule16_source.conditions[1]! ∈ rule16_source.conditions by simp [rule16_source])
  have gp := guards _ (show rule16_source.conditions[2]! ∈ rule16_source.conditions by simp [rule16_source])
  normalise [rule16_source, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨k, hk⟩ := gi
  have kp : 0 < k := by
    rw [(intValue?_eq _ _).1 hk] at gp
    exact_mod_cast gp
  have kn : ¬ k < 0 := by omega
  have ge := guards _ (show rule16_source.conditions[0]! ∈ rule16_source.conditions by simp [rule16_source])
  normalise [rule16_source, Cond.Holds, Defined, eval, Interp.real] at ge
  have domain : ∀ᶠ v in 𝓝 t, 1 ≤ env "c" * v := by
    filter_upwards [source] with v hv
    normalise [rule16_source, Defined, eval, Interp.real, hk, kn] at hv
    unpack
  have interior := S7_2.strictInterior domain
  have c0 : env "c" ≠ 0 := by intro hz; norm_num [hz] at interior
  have t0 : t ≠ 0 := by intro hz; norm_num [hz] at interior
  have cut : 0 < (env "c"*t)^2-1 := by nlinarith [sq_nonneg (env "c"*t-1)]
  have root0 := (Real.sqrt_pos.2 cut).ne'
  have sq := Real.sq_sqrt cut.le
  have ch := Real.cosh_arcosh interior.le
  have sh := Real.sinh_arcosh interior.le
  have nearSinh : ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), Real.sinh u ≠ 0 :=
    Real.continuous_sinh.continuousAt.eventually_ne (by rw [sh]; exact root0)
  have dn : env "d" + env "e" * t^2 ≠ 0 := by
    have ht := source.self_of_nhds
    normalise [rule16_source, Defined, eval, Interp.real, hk, kn] at ht
    unpack
  have d0 : env "d" ≠ 0 := by
    intro hz
    have he : env "e" = 0 := by simpa [hz] using ge
    simp [hz, he] at dn
  have e0 : env "e" ≠ 0 := by
    intro hz
    simp [hz, c0, d0] at ge
  have hg := (Real.hasDerivAt_arcosh interior).comp t ((hasDerivAt_id t).const_mul (env "c"))
  constructor
  · intro i hi
    simp only [rule16_source, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [domain] with v hv
      normalise [rule16_source, Defined, eval, Interp.real, hv]
    · change ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), _
      filter_upwards [nearSinh] with u hu
      have u0 : u ≠ 0 := by intro hz; simp [hz] at hu
      normalise [rule16_source, Defined, eval, Interp.real, hk, kn, hu, u0, (Real.cosh_pos u).ne']
  · intro Φ hΦ
    have h := hΦ _ (show rule16_source.integrals[0]! ∈ rule16_source.integrals by simp [rule16_source])
    normalise [rule16_source, substAt, eval, Interp.real, hk] at h
    constructor
    · apply Filter.Eventually.of_forall
      intro v
      normalise [rule16_source, substAt, substEnv, Defined, eval, Interp.real, c0, d0, e0]
    · have hcomp := h.comp t hg
      normalise [rule16_source, substEnv, substAt, eval, Interp.real, hk]
      apply (hcomp.const_mul ((env "d")⁻¹*(env "c")⁻¹)).neg.congr_deriv
      simplifyOnly [Function.comp_apply,id_eq,one_mul,mul_one,Fn.csch,Fn.coth,Real.tanh_eq_sinh_div_cosh, sh, ch, one_div, inv_div, div_eq_mul_inv, inv_inv]
      generalize hZ : (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = Z
      generalize hR : Real.sqrt ((env "c"*t)^2-1) = R at sq root0 ⊢
      field_simp [c0, t0, d0, e0, dn, root0, mul_ne_zero c0 t0]
      grobner

end

section
attribute [local simp] _root_.OSR.Toolkit.realSourcesC_sin_one_pos _root_.OSR.Toolkit.realSourcesC_intAtP9 _root_.OSR.Toolkit.realSourcesC_intAtP8 _root_.OSR.Toolkit.realSourcesC_intAtP7 _root_.OSR.Toolkit.realSourcesC_intAtP6 _root_.OSR.Toolkit.realSourcesC_intAtP5 _root_.OSR.Toolkit.realSourcesC_intAtP4 _root_.OSR.Toolkit.realSourcesC_intAtP3 _root_.OSR.Toolkit.realSourcesC_intAtP2 _root_.OSR.Toolkit.realSourcesC_intAtP1 _root_.OSR.Toolkit.realSourcesC_intAtP0 _root_.OSR.Toolkit.realSourcesC_intAtN8 _root_.OSR.Toolkit.realSourcesC_intAtN7 _root_.OSR.Toolkit.realSourcesC_intAtN6 _root_.OSR.Toolkit.realSourcesC_intAtN5 _root_.OSR.Toolkit.realSourcesC_intAtN4 _root_.OSR.Toolkit.realSourcesC_intAtN3 _root_.OSR.Toolkit.realSourcesC_intAtN2 _root_.OSR.Toolkit.realSourcesC_intAtN1 _root_.OSR.Toolkit.realSourcesC_cos_one_pos
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.realSourcesC_sin_one_pos,_root_.OSR.Toolkit.realSourcesC_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

noncomputable def env_rubi_7_2_3_r3 (s : String) : ℝ := if s = "a" then 2 else if s = "c" then 2 else if s = "d1" then 1 else if s = "d2" then -1 else if s = "e1" then 2 else if s = "e2" then 2 else 0

/-- counterexample: over ℝ, at x=1 with a=2, b=0, c=2, d1=1, d2=-1, e1=2, e2=2, other parameters 0. The source conditions hold and the integrand is defined near x=1. The result is undefined (Lean theorem OSR.SourceChecks.rubi_7_2_3_r3_refuted_real). -/
theorem rule4_source_counterexample_real : ¬ rule4_source.Holds .real := by
  apply not_antiderivHoldsUnder env_rubi_7_2_3_r3 1
  · source_norm rule4_source env_rubi_7_2_3_r3
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source rule4_source env_rubi_7_2_3_r3
  · source_norm rule4_source env_rubi_7_2_3_r3

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_2_3_r4 with non-degeneracy conditions (numerically checked) -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_7_2_3_r4_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 16808
  description := "RUBI 7.2.3 #4"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n:4" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n.m#4"

/-- integration.rubi_7_2_3_r5 with non-degeneracy conditions (numerically checked) -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_7_2_3_r5_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.int 2)) (.int (-1))))) (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))
  independent := ["a", "b", "c", "d1", "e1", "d2", "e2", "n"]
  conditions := [.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1")),
    .eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2")),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12316
  description := "RUBI 7.2.3 #5"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n:5" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule1_real : rule1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule1.conditions rule1.body rule1.result rule1.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule1, Defined, eval, Interp.real, hk_p] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule1, Defined, eval, Interp.real, hk_p, hk_n] at h
  have heq : env "d2" * env "e1" + env "d1" * env "e2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int 0)) (by simp [rule1])
    simpa [Cond.Holds, Defined, eval] using h
  have hprod : ∀ w : ℝ, (env "d1" + env "e1" * w) * (env "d2" + env "e2" * w) = env "d1" * env "d2" + env "e1" * env "e2" * w ^ 2 := by
    intro w; linear_combination w * heq
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule1, Defined, eval, Interp.real, i2, hk_p, hk_n] at hw ⊢
    have hp := hprod w
    have key : ∀ k : ℤ, (k < 0 → ¬env "d1" + env "e1" * w = 0) → (k < 0 → ¬env "d2" + env "e2" * w = 0) →
        (k < 0 → ¬env "d1" * env "d2" + env "e1" * env "e2" * w ^ 2 = 0) := by
      intro k h1 h2 hk h0; rw [← hp] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact h1 hk h
      · exact h2 hk h
    have := key kp
    tauto
  · exact Eventually.of_forall fun w => by simp [rule1, Defined, eval, recEnv]
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule1.integrals.map (·.1)) Φ "x" w) rule1.result) = Φ "I1" := by
      funext w; simp [rule1, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rule1, eval, Interp.real, i2, hk_p, hk_n]
    first
      | exact Or.inl trivial
      | (left; rw [mul_assoc ((env "f" * t) ^ km), ← mul_zpow, hprod t])
      | (left; rw [← mul_zpow, hprod t])
      | (left; congr 1; linear_combination (-t) * heq)
      | (left; congr 1; linear_combination t * heq)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 1, d1 = 4, d2 = -1/2, e1 = 4, e2 = 1/2, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 2, but the result is not defined at x = 2 (Lean theorem rubi723r5_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule6_counterexample_real : ¬ rule6.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule6.conditions rule6.body rule6.result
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
  refine not_antiderivHoldsUnder (fun s => if s = "c" then (1 : ℝ) else if s = "d1" then (4 : ℝ) else if s = "d2" then ((-1 : ℝ) / 2) else if s = "e1" then (4 : ℝ) else if s = "e2" then ((1 : ℝ) / 2) else if s = "n" then (1 : ℝ) else 0) (2 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule6, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (2 : ℝ) - 1/16 < 2 by norm_num) (show (2 : ℝ) < 2 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule6, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num)) ?_
  · simp [rule6, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule6, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

/-- counterexample: at a = 1/2, c = -2, n = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = -1, but the result is not defined at x = -1 (Lean theorem rubi723r15_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule17_counterexample_real : ¬ rule17.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule17.conditions rule17.body rule17.result rule17.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then ((1 : ℝ) / 2) else if s = "c" then (-2 : ℝ) else if s = "n" then (-2 : ℝ) else 0) (-1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule17, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) - 1/16 < -1 by norm_num) (show (-1 : ℝ) < -1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule17, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule17.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then ((1 : ℝ) / 2) else if s = "c" then (-2 : ℝ) else if s = "n" then (-2 : ℝ) else 0) "x" (-1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule17, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule17, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule17, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 1, d = -2, e = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 2, but the result is not defined at x = 2 (Lean theorem rubi723r4_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule5_counterexample_real : ¬ rule5.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule5.conditions rule5.body rule5.result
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
  refine not_antiderivHoldsUnder (fun s => if s = "c" then (1 : ℝ) else if s = "d" then (-2 : ℝ) else if s = "e" then (2 : ℝ) else 0) (2 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule5, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (2 : ℝ) - 1/16 < 2 by norm_num) (show (2 : ℝ) < 2 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule5, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ?_
  · simp [rule5, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule5, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

/-- counterexample: at a = -3, c = 1, d = -1, e = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 2, but the result is not defined at x = 2 (Lean theorem rubi723r2_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule3_counterexample_real : ¬ rule3.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule3.conditions rule3.body rule3.result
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
  refine not_antiderivHoldsUnder (fun s => if s = "a" then (-3 : ℝ) else if s = "c" then (1 : ℝ) else if s = "d" then (-1 : ℝ) else if s = "e" then (1 : ℝ) else 0) (2 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (2 : ℝ) - 1/16 < 2 by norm_num) (show (2 : ℝ) < 2 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ?_
  · simp [rule3, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = -3, c = -2, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = -1, but the integrand of the first integral in the result is not defined where it is evaluated for x = -1 (Lean theorem rubi723r18_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule20_counterexample_real : ¬ rule20.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule20.conditions rule20.body rule20.result rule20.integrals rule20.substs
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
  refine not_antiderivSubstHolds_integrand (fun s => if s = "a" then (-3 : ℝ) else if s = "c" then (-2 : ℝ) else if s = "p" then (1 : ℝ) else 0) (-1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule20, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) - 1/16 < -1 by norm_num) (show (-1 : ℝ) < -1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule20, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule20, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rule20, Defined, eval, Interp.real, substAt, List.lookup, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

/-- A bound `1 ≤ c w` holding near `t` holds strictly at `t`. -/
theorem one_lt_of_eventually_mul {c t : ℝ} (h : ∀ᶠ w in 𝓝 t, 1 ≤ c * w) :
    1 < c * t := by
  have hc : c ≠ 0 := by
    intro h0
    have := h.self_of_nhds
    rw [h0, zero_mul] at this
    linarith
  have := Toolkit.integrationRec243_one_lt_of_eventually_lin (c := 0) (d := c) hc (by simpa using h)
  simpa using this

/-- `arcosh (c x)` has derivative `c / (sqrt(1 + c x) sqrt(-1 + c x))` where `1 < c x`. -/
theorem hasDerivAt_arcosh_mul {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.arcosh (c * w))
      (c * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have hA := (Real.hasDerivAt_arcosh (x := c * t) h).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [show (c * t) ^ 2 - 1 = (1 + c * t) * (-1 + c * t) by ring,
    Real.sqrt_mul (by linarith)]
  ring

theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
    rule5_nondegenerate.result
  intro env hc t hF
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule5_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, iv2R] using h
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  have hW : env "b" * env "c" * (env "n" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n")
      (.int 1))) (.int 0)) (by simp [rule5_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, hcz⟩, hn1⟩ := hW'
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkn] at h
  have hn : env "n" = (k : ℝ) := (intValue?_eq _ _).1 hkn
  have en1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hk1' : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule5_nondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arcosh (env "c" * w) ≠ 0) ∧ 1 ≤ env "c" * w ∧
        0 < env "d" + env "e" * w ^ 2 := by
    intro w h
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkn, S7_2.integrationRec243_ivm1R, iv2R] at h
    refine ⟨h.1.2, h.1.1, ?_⟩
    have hs : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs))
  obtain ⟨hA0, -, hT0⟩ := hD t hF.self_of_nhds
  have hct := one_lt_of_eventually_mul (hF.mono fun w hw => (hD w hw).2.1)
  have hnear1 : ∀ᶠ w in 𝓝 t, 1 < env "c" * w :=
    ((continuous_const.mul continuous_id).continuousAt (x := t)).eventually (Ioi_mem_nhds hct)
  have hfac : ∀ w, env "d" + env "e" * w ^ 2 =
      -env "d" * ((1 + env "c" * w) * (-1 + env "c" * w)) := by
    intro w; rw [he']; ring
  have hdneg : 0 < -env "d" := by
    have hp : 0 < (1 + env "c" * t) * (-1 + env "c" * t) := by
      apply mul_pos <;> linarith
    rw [hfac] at hT0
    exact pos_of_mul_pos_left hT0 hp.le
  have hsd : Real.sqrt (-env "d") ≠ 0 := (Real.sqrt_pos.mpr hdneg).ne'
  have hsq : ∀ w, 1 < env "c" * w → Real.sqrt (env "d" + env "e" * w ^ 2) =
      Real.sqrt (-env "d") * (Real.sqrt (1 + env "c" * w) * Real.sqrt (-1 + env "c" * w)) := by
    intro w hw
    rw [hfac, Real.sqrt_mul hdneg.le, Real.sqrt_mul (by linarith)]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF, hnear1] with w hw hw1
    obtain ⟨hAw, -, hTw⟩ := hD w hw
    have hS1 : 0 < 1 + env "c" * w := by linarith
    have hS2 : 0 < -1 + env "c" * w := by linarith
    simp [rule5_nondegenerate, Defined, eval, Interp.real, en1, S7_2.integrationRec243_ivm1R, iv2R, hb, hcz, hn1, hS1.le,
      hS2.le, hTw.le, hTw.ne', hw1.le]
    exact fun h => hAw (hk1' h)
  · have hev : (fun w => eval Interp.real (Function.update env "x" w) rule5_nondegenerate.result)
        =ᶠ[𝓝 t]
        fun w => (env "b" * env "c" * (env "n" + 1))⁻¹ * (Real.sqrt (-env "d"))⁻¹ *
          (env "a" + env "b" * Real.arcosh (env "c" * w)) ^ (k + 1) := by
      filter_upwards [hnear1] with w hw1
      have n1 : Real.sqrt (1 + env "c" * w) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have n2 : Real.sqrt (-1 + env "c" * w) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      simp [rule5_nondegenerate, eval, Interp.real, en1, S7_2.integrationRec243_ivm1R, iv2R, hsq w hw1,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      field_simp
    have hA := ((hasDerivAt_arcosh_mul hct).const_mul (env "b")).const_add (env "a")
    have hor : env "a" + env "b" * Real.arcosh (env "c" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases hk : k < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hor).comp t hA
    refine ((hP.const_mul _).congr_of_eventuallyEq hev).congr_deriv ?_
    have hEF : eval Interp.real (Function.update env "x" t) rule5_nondegenerate.body =
        (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k *
          (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rule5_nondegenerate, eval, Interp.real, hkn, S7_2.integrationRec243_ivm1R, iv2R]
    rw [hEF, hsq t hct, show k + 1 - 1 = k by ring]
    have hkr : ((k + 1 : ℤ) : ℝ) = env "n" + 1 := by rw [hn]; push_cast; ring
    rw [hkr]
    have n1 : Real.sqrt (1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have n2 : Real.sqrt (-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    generalize (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = R
    field_simp

theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
    rule6_nondegenerate.result
  intro env hc t hF
  have he1 : env "e1" = env "c" * env "d1" := by
    have h := hc (.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1"))) (by simp [rule6_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have he2 : env "e2" = -env "c" * env "d2" := by
    have h := hc (.eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2")))
      (by simp [rule6_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW : env "b" * env "c" * (env "n" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n")
      (.int 1))) (.int 0)) (by simp [rule6_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, hcz⟩, hn1⟩ := hW'
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkn] at h
  have hn : env "n" = (k : ℝ) := (intValue?_eq _ _).1 hkn
  have en1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hk1' : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule6_nondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arcosh (env "c" * w) ≠ 0) ∧ 1 ≤ env "c" * w ∧
        0 < env "d1" + env "e1" * w ∧ 0 < env "d2" + env "e2" * w := by
    intro w h
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkn, S7_2.integrationRec243_ivm1R, iv2R] at h
    have hs1 : Real.sqrt (env "d1" + env "e1" * w) ≠ 0 := by tauto
    have hs2 : Real.sqrt (env "d2" + env "e2" * w) ≠ 0 := by tauto
    refine ⟨by tauto, by tauto, ?_, ?_⟩
    · exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs1))
    · exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs2))
  obtain ⟨hA0, -, hT1, hT2⟩ := hD t hF.self_of_nhds
  have hct := one_lt_of_eventually_mul (hF.mono fun w hw => (hD w hw).2.1)
  have hnear1 : ∀ᶠ w in 𝓝 t, 1 < env "c" * w :=
    ((continuous_const.mul continuous_id).continuousAt (x := t)).eventually (Ioi_mem_nhds hct)
  have hf1 : ∀ w, env "d1" + env "e1" * w = env "d1" * (1 + env "c" * w) := by
    intro w; rw [he1]; ring
  have hf2 : ∀ w, env "d2" + env "e2" * w = -env "d2" * (-1 + env "c" * w) := by
    intro w; rw [he2]; ring
  have hd1 : 0 < env "d1" := by
    rw [hf1] at hT1; exact pos_of_mul_pos_left hT1 (by linarith)
  have hd2 : 0 < -env "d2" := by
    rw [hf2] at hT2; exact pos_of_mul_pos_left hT2 (by linarith)
  have hs1 : Real.sqrt (env "d1") ≠ 0 := (Real.sqrt_pos.mpr hd1).ne'
  have hs2 : Real.sqrt (-env "d2") ≠ 0 := (Real.sqrt_pos.mpr hd2).ne'
  have hq1 : ∀ w, Real.sqrt (env "d1" + env "e1" * w) =
      Real.sqrt (env "d1") * Real.sqrt (1 + env "c" * w) := by
    intro w; rw [hf1, Real.sqrt_mul hd1.le]
  have hq2 : ∀ w, Real.sqrt (env "d2" + env "e2" * w) =
      Real.sqrt (-env "d2") * Real.sqrt (-1 + env "c" * w) := by
    intro w; rw [hf2, Real.sqrt_mul hd2.le]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF, hnear1] with w hw hw1
    obtain ⟨hAw, -, hTw1, hTw2⟩ := hD w hw
    have hS1 : 0 < 1 + env "c" * w := by linarith
    have hS2 : 0 < -1 + env "c" * w := by linarith
    simp [rule6_nondegenerate, Defined, eval, Interp.real, en1, S7_2.integrationRec243_ivm1R, iv2R, hb, hcz, hn1, hS1.le,
      hS2.le, hTw1.le, hTw2.le, hTw1.ne', hTw2.ne']
    exact ⟨hw1.le, fun h => hAw (hk1' h)⟩
  · have hev : (fun w => eval Interp.real (Function.update env "x" w) rule6_nondegenerate.result)
        =ᶠ[𝓝 t]
        fun w => (env "b" * env "c" * (env "n" + 1))⁻¹ * (Real.sqrt (env "d1"))⁻¹ *
          (Real.sqrt (-env "d2"))⁻¹ *
          (env "a" + env "b" * Real.arcosh (env "c" * w)) ^ (k + 1) := by
      filter_upwards [hnear1] with w hw1
      have n1 : Real.sqrt (1 + env "c" * w) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have n2 : Real.sqrt (-1 + env "c" * w) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      simp [rule6_nondegenerate, eval, Interp.real, en1, S7_2.integrationRec243_ivm1R, hq1 w, hq2 w,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      field_simp
    have hA := ((hasDerivAt_arcosh_mul hct).const_mul (env "b")).const_add (env "a")
    have hor : env "a" + env "b" * Real.arcosh (env "c" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases hk : k < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hor).comp t hA
    refine ((hP.const_mul _).congr_of_eventuallyEq hev).congr_deriv ?_
    have hEF : eval Interp.real (Function.update env "x" t) rule6_nondegenerate.body =
        (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k *
          (Real.sqrt (env "d1" + env "e1" * t) * Real.sqrt (env "d2" + env "e2" * t))⁻¹ := by
      simp [rule6_nondegenerate, eval, Interp.real, hkn, S7_2.integrationRec243_ivm1R]
    rw [hEF, hq1 t, hq2 t, show k + 1 - 1 = k by ring]
    have hkr : ((k + 1 : ℤ) : ℝ) = env "n" + 1 := by rw [hn]; push_cast; ring
    rw [hkr]
    have n1 : Real.sqrt (1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have n2 : Real.sqrt (-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    generalize (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = R
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

/-- 7.2.3 #16 fails over `ℝ` at `b = 0`, `c = 4`, `d2 = -3 / 4`, `e1 = 4`, `e2 = 3`, `n = -7 / 2`,
`p = -5 / 2`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rule18_fractional_counterexample_real : ¬rule18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined rule18 h
    (by simp [rule18, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" ∨ s = "e1" then 4 else if s = "d2" then -3 / 4 else
      if s = "e2" then 3 else if s = "n" then -7 / 2 else if s = "p" then -5 / 2 else 1)
    (by real_defined [rule18, Toolkit.section4_7StatedCounterexamplesMore_halves, Toolkit.section4_7StatedCounterexamplesMore_rats, Toolkit.thirds, Toolkit.defs_more, Toolkit.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule18, h0, h0.ne', pow_pos h0 2, Toolkit.section4_7StatedCounterexamplesMore_halves, Toolkit.section4_7StatedCounterexamplesMore_rats, Toolkit.thirds,
        Toolkit.defs_more, Toolkit.more_vals, S7_2.pow_four v]
      have hn := S7_2.near_facts h1 h2
      real_near hn)
  real_defined [rule18, substAtF, List.lookup, Toolkit.root_one, Toolkit.section4_7StatedCounterexamplesMore_halves, Toolkit.section4_7StatedCounterexamplesMore_rats,
    Toolkit.thirds, Toolkit.defs_more, Toolkit.more_vals] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.3 #1: rewriting as another integral. -/
theorem rubi723r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule1.conditions
      rule1.body rule1.result
      rule1.integrals := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1⟩ := hcs
  have hbcn := chc.mul_near ic hbc
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbcn.1.mono fun _ h => h.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbcn.2.mono fun _ h => Or.inl h.1
  have hbcr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbcn.1.mono fun _ h => h.2
  have hbcs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  have hbcr62 := ic.root_sq _ hbcr6.self_of_nhds
  have hbcs6u0 := ic.radicand_ne hbcr6.self_of_nhds (K.ne_of_closed_neg_one hbcs6.self_of_nhds)
  have hbcs60 := K.ne_of_closed_neg_one hbcs6.self_of_nhds
  have hqe (x : 𝕜) : d1 * d2 + e1 * e2 * x ^ 2 = (d1 + e1 * x) * (d2 + e2 * x) := by
    linear_combination -x * he1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, p = k := hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk
  have hqd : ∀ᶠ x in 𝓝 t, P.powDefined (d1 * d2 + e1 * e2 * x ^ 2) p :=
    (hba.and hbb).mono fun x ⟨h1, h2⟩ => by
      rw [hqe]
      exact K.defined_toInt (mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)) hi1
  have hqp : P.pow (d1 * d2 + e1 * e2 * t ^ 2) p = P.pow (d1 + e1 * t) p * P.pow (d2 + e2 * t) p :=
    by
    rw [hqe, hk, K.pow_int, K.pow_int, K.pow_int, mul_zpow]
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd
  rw [hqp]

theorem rule1_fractional_real : rule1.HoldsF .real :=
  rubi723r1_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  rubi723r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex

/-- 7.2.3 #4: closed form. -/
theorem rubi723r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivHoldsUnderF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body rule5_nondegenerate.result := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hban := chc.mul_near ic hba
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hban.1.mono fun _ h => h.1
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hban.1.mono fun _ h => h.2
  have hbas6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbdu0 := ic.radicand_ne hbc.self_of_nhds (K.ne_of_closed_neg_one hbd.self_of_nhds)
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne hbar4.self_of_nhds (K.ne_of_closed_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_of_closed_neg_one hbas4.self_of_nhds
  have hbar62 := ic.root_sq _ hbar6.self_of_nhds
  have hbas6u0 := ic.radicand_ne hbar6.self_of_nhds (K.ne_of_closed_neg_one hbas6.self_of_nhds)
  have hbas60 := K.ne_of_closed_neg_one hbas6.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => 1 + c * v) (ic.root _ hbar6.self_of_nhds hbas6u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => -1 + c * v) (ic.root _ hbar4.self_of_nhds hbas4u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    ((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbdu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbd0)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hba.self_of_nhds hbas4u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n * (a + b * I.fn Op1.arccosh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbar4 hbas4 hbar6 hbas6 hd1 hp1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.fn Op1.arccosh (c * t) = z2 at *
  generalize I.root (-1 + c * t) 2 = z3 at *
  generalize I.root (1 + c * t) 2 = z4 at *
  generalize hz2 : a + b * z2 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi723r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  rubi723r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex

/-- 7.2.3 #5: closed form. -/
theorem rubi723r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivHoldsUnderF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body rule6_nondegenerate.result := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, he2, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  subst he2
  have hban := chc.mul_near ic hba
  have hbar7 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hban.1.mono fun _ h => h.1
  have hbas7 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar9 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hban.1.mono fun _ h => h.2
  have hbas9 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨hbea0, hbeb0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbar72 := ic.root_sq _ hbar7.self_of_nhds
  have hbas7u0 := ic.radicand_ne hbar7.self_of_nhds (K.ne_of_closed_neg_one hbas7.self_of_nhds)
  have hbas70 := K.ne_of_closed_neg_one hbas7.self_of_nhds
  have hbar92 := ic.root_sq _ hbar9.self_of_nhds
  have hbas9u0 := ic.radicand_ne hbar9.self_of_nhds (K.ne_of_closed_neg_one hbas9.self_of_nhds)
  have hbas90 := K.ne_of_closed_neg_one hbas9.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (d1 + (c * d1) * x) 2 = 0 ∨ P.powDefined
    (I.root (d1 + c * d1 * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar7, hbas7, hbar9, hbas9] with x hba hbb hbc hbd hbe
      hbar7 hbas7 hbar9 hbas9
    have hbb0 := K.ne_zero _ _ hbb
    have hbe0 := hbe.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbas70 := K.ne_of_closed_neg_one hbas7
    have hbas90 := K.ne_of_closed_neg_one hbas9
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬I.root (d2 + (-(c * d2)) * x) 2 = 0 ∨ P.powDefined
    (I.root (d2 + (-(c * d2)) * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar7, hbas7, hbar9, hbas9] with x hba hbb hbc hbd hbe
      hbar7 hbas7 hbar9 hbas9
    have hbb0 := K.ne_zero _ _ hbb
    have hbe0 := hbe.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbas70 := K.ne_of_closed_neg_one hbas7
    have hbas90 := K.ne_of_closed_neg_one hbas9
    exact Or.inl (by grind)
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => 1 + c * v) (ic.root _ hbar9.self_of_nhds hbas9u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    ((chain (f := fun v => d1 + c * d1 * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_inv hbea0)).const_mul _).fun_mul
    ((chain (f := fun v => -1 + c * v) (ic.root _ hbar7.self_of_nhds hbas7u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    ((chain (f := fun v => d2 + (-(c * d2)) * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_inv hbeb0))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hba.self_of_nhds hbas7u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n * (a + b * I.fn Op1.arccosh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbar7 hbas7 hbar9 hbas9 hd1 hp1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize I.root (d2 + (-(c * d2)) * t) 2 = z1 at *
  generalize I.root (d1 + c * d1 * t) 2 = z2 at *
  generalize I.fn Op1.arccosh (c * t) = z3 at *
  generalize I.root (-1 + c * t) 2 = z4 at *
  generalize I.root (1 + c * t) 2 = z5 at *
  generalize hz2 : a + b * z3 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi723r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi723r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.3 #19: rewriting as another integral. -/
theorem rubi723r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule23.conditions
      rule23.body rule23.result
      rule23.integrals := by
  intro env hcs t hF
  simp [rule23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, -, -⟩ := hcs
  have hbbn := chc.mul_near ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 h1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W1 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rule23_fractional_real : rule23.HoldsF .real :=
  rubi723r19_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

theorem rule23_fractional_complex : rule23.HoldsF .complex :=
  rubi723r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.3 #20: rewriting as the same integral. -/
theorem rubi723r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule24.conditions
      rule24.body rule24.result
      rule24.integrals := by
  intro env _ t hF
  simp [rule24, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule24_fractional_real : rule24.HoldsF .real :=
  rubi723r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule24_fractional_complex : rule24.HoldsF .complex :=
  rubi723r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.3 #21: rewriting as the same integral. -/
theorem rubi723r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule25.conditions
      rule25.body rule25.result
      rule25.integrals := by
  intro env _ t hF
  simp [rule25, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule25_fractional_real : rule25.HoldsF .real :=
  rubi723r21_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule25_fractional_complex : rule25.HoldsF .complex :=
  rubi723r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl

theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl

theorem atd_r (u : ℝ) : Interp.real.fn .arccosh u = Real.arcosh u := rfl

theorem lt_r (u : ℝ) : Interp.real.fnDefined .arccosh u ↔ 1 ≤ u := Iff.rfl

theorem root_r (u : ℝ) : Interp.real.root u 2 = Real.sqrt u := rfl

theorem rootDef_r (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue?_eq]

theorem one_lt_of_ev {c t : ℝ} (h : ∀ᶠ w in 𝓝 t, 1 ≤ c * w) : 1 < c * t := by
  by_contra hn
  have hn := not_lt.1 hn
  have hc : c ≠ 0 := by
    intro h0
    have := h.self_of_nhds
    rw [h0, zero_mul] at this
    linarith
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have h1 := hb (y := t + ε / 2) (by
      rw [Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
    nlinarith
  · have h1 := hb (y := t - ε / 2) (by
      rw [Real.dist_eq, show t - ε / 2 - t = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith)
    nlinarith

/-- `arcosh (c x)` has derivative `c / (√(1 + c x) √(-1 + c x))` where `1 < c x`. -/
theorem arcosh_d {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.arcosh (c * w))
      (c * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have hA := (Real.hasDerivAt_arcosh (x := c * t) h).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [show (c * t) ^ 2 - 1 = (1 + c * t) * (-1 + c * t) by ring,
    Real.sqrt_mul (by linarith)]
  ring

/-- `√(1 + c x) √(-1 + c x)` has derivative `c² x / (√(1 + c x) √(-1 + c x))` where `1 < c x`. -/
theorem s_d {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.sqrt (1 + c * w) * Real.sqrt (-1 + c * w))
      (c ^ 2 * t * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have l1 : HasDerivAt (fun w => 1 + c * w) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add 1
  have l2 : HasDerivAt (fun w => -1 + c * w) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add (-1)
  have u0 : Real.sqrt (1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  have w0 : Real.sqrt (-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  refine ((l1.sqrt (by linarith)).mul (l2.sqrt (by linarith))).congr_deriv ?_
  have hu := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + c * t by linarith)
  have hw := Real.sq_sqrt (show (0 : ℝ) ≤ -1 + c * t by linarith)
  field_simp
  linear_combination c * hu + c * hw

/-- `d + e x²` with `e = -c² d` splits as `(-d) (1 + c x) (-1 + c x)` under a power. -/
theorem qsplit {d c p x : ℝ} (hx : 1 < c * x) (h : d < 0 ∨ ∃ k : ℤ, p = k) :
    (d + -(c ^ 2 * d) * x ^ 2) ^ p = (-d) ^ p * ((1 + c * x) ^ p * (-1 + c * x) ^ p) := by
  rw [show d + -(c ^ 2 * d) * x ^ 2 = -d * ((1 + c * x) * (-1 + c * x)) by ring]
  rcases h with h | ⟨k, rfl⟩
  · rw [Real.mul_rpow (by linarith) (mul_nonneg (by linarith) (by linarith)),
      Real.mul_rpow (by linarith) (by linarith)]
  · simp only [Real.rpow_intCast, mul_zpow]

theorem half_pow {u p : ℝ} (hu : 0 < u) : u ^ (p + -2⁻¹) = u ^ p * (√u)⁻¹ := by
  rw [Real.rpow_add hu, Real.sqrt_eq_rpow, Real.rpow_neg hu.le]
  norm_num

theorem lsplit {d c p x s : ℝ} (hx : 0 < s + c * x) (h : 0 < d ∨ ∃ k : ℤ, p = k) :
    (d * (s + c * x)) ^ p = d ^ p * (s + c * x) ^ p := by
  rcases h with h | ⟨k, rfl⟩
  · rw [Real.mul_rpow h.le hx.le]
  · simp only [Real.rpow_intCast, mul_zpow]

theorem half_pow' {u p : ℝ} (hu : 0 < u) : u ^ (p + 2⁻¹) = u ^ p * √u := by
  rw [Real.rpow_add hu, Real.sqrt_eq_rpow]
  norm_num

/-- A base raised to `3/2` (not an integer) is defined only when it is positive. -/
theorem pos_of_three_halves {u : ℝ}
    (h : (∃ n, Interp.real.toInt? (3 * 2⁻¹) = some n ∧ (n < 0 → ¬u = 0)) ∨
      0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (3 * 2⁻¹ : ℝ) = ↑k) : 0 < u := by
  rcases h with ⟨m, hm, -⟩ | h | ⟨-, k, hk⟩
  · exact absurd ((Interp.real.toInt?_eq _ _).1 hm) (Toolkit.section7_2_3StatedArccosh_not_int_three_halves m)
  · exact h
  · exact absurd hk (Toolkit.section7_2_3StatedArccosh_not_int_three_halves k)

/-- 7.2.3 #6, recurrence for `√(d + e x²)` with `c² d + e = 0`, by parts: `√(d + e x²) / (√(1 + c x)
√(-1 + c x))` is the constant `√(-d)`. -/
theorem rule8_fractional_real : rule8.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule8.conditions
    rule8.body rule8.result
      rule8.integrals
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨hR, hC, hA⟩ := hF
  obtain ⟨hce, hn⟩ := hcs
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have he : e = -(c ^ 2 * d) := by linarith
  subst he
  have hd : d ≤ 0 := by
    have h0 := hR.self_of_nhds
    by_contra h
    have h := not_le.1 h
    have h1 : 0 < (c * t) ^ 2 - 1 := by nlinarith
    nlinarith [mul_pos h h1]
  have key : ∀ x, 1 < c * x →
      √(d + -(c ^ 2 * d) * x ^ 2) = √(-d) * (√(1 + c * x) * √(-1 + c * x)) := by
    intro x hx
    rw [show d + -(c ^ 2 * d) * x ^ 2 = -d * ((1 + c * x) * (-1 + c * x)) by ring,
      Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith)]
  have sne : ∀ x, 1 < c * x → √(1 + c * x) * √(-1 + c * x) ≠ 0 := fun x hx =>
    mul_ne_zero (Real.sqrt_ne_zero'.2 (by linarith)) (Real.sqrt_ne_zero'.2 (by linarith))
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have r1 : ∀ᶠ x in 𝓝 t, 0 ≤ 1 + c * x := hC'.mono fun x hx => by linarith
  have r2 : ∀ᶠ x in 𝓝 t, 0 ≤ -1 + c * x := hC'.mono fun x hx => by linarith
  have hs : ∀ᶠ x in 𝓝 t, ¬√(1 + c * x) = 0 ∧ ¬√(-1 + c * x) = 0 ∨
      0 < √(1 + c * x) * √(-1 + c * x) ∨ √(1 + c * x) * √(-1 + c * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k :=
    hC'.mono fun x hx => Or.inl ⟨Real.sqrt_ne_zero'.2 (by linarith),
      Real.sqrt_ne_zero'.2 (by linarith)⟩
  refine ⟨⟨⟨hC, hA1⟩, ⟨hC, hA⟩, ⟨r1, r2⟩, hs⟩, fun Φ i1 i2 =>
    ⟨⟨⟨hR, hC, hA⟩, hR, ⟨r1, r2⟩, hs⟩, ?_⟩⟩
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dA := ((arcosh_d ht).const_mul b).const_add a
  have dP := dA.rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dP
  have main := ((((hasDerivAt_id t).mul (s_d ht)).mul dP).const_mul (√(-d) * 2⁻¹)).sub
    ((i1.const_mul (b * c * n * 2⁻¹ * √(-d))).add (i2.const_mul (2⁻¹ * √(-d))))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : √(1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp only [key x hx, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id]
    generalize √(1 + c * x) = u at u0 ⊢
    generalize √(-1 + c * x) = w at w0 ⊢
    field_simp
    ring
  · rw [key t ht]
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have hu := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + c * t by linarith)
    have hw := Real.sq_sqrt (show (0 : ℝ) ≤ -1 + c * t by linarith)
    simp only [Pi.mul_apply, id]
    field_simp
    linear_combination (-(√(-d) * (a + b * Real.arcosh (c * t)) ^ n * √(-1 + c * t) ^ 2)) * hu +
      (-(√(-d) * (a + b * Real.arcosh (c * t)) ^ n * (1 + c * t))) * hw

/-- 7.2.3 #7, recurrence for `√(d1 + e1 x) √(d2 + e2 x)` with `e1 = c d1`, `e2 = -c d2`: the ratio
of square roots is the constant `√d1 √(-d2)`. -/
theorem rule9_fractional_real : rule9.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule9.conditions
    rule9.body rule9.result
      rule9.integrals
  intro env hcs t hF
  simp [rule9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2,
    env "e1" = e1, env "e2" = e2, env "n" = n at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨hR1, hR2⟩, hC, hA⟩ := hF
  obtain ⟨he1, he2, hn⟩ := hcs
  subst he1 he2
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have hd1 : 0 ≤ d1 := by
    have h0 := hR1.self_of_nhds
    by_contra h
    have h := not_le.1 h
    nlinarith
  have hd2 : d2 ≤ 0 := by
    have h0 := hR2.self_of_nhds
    by_contra h
    have h := not_le.1 h
    nlinarith
  have key1 : ∀ x, 1 < c * x → √(d1 + c * d1 * x) = √d1 * √(1 + c * x) := by
    intro x hx
    rw [show d1 + c * d1 * x = d1 * (1 + c * x) by ring, Real.sqrt_mul hd1]
  have key2 : ∀ x, 1 < c * x → √(d2 + -(c * d2) * x) = √(-d2) * √(-1 + c * x) := by
    intro x hx
    rw [show d2 + -(c * d2) * x = -d2 * (-1 + c * x) by ring, Real.sqrt_mul (by linarith)]
  have sne : ∀ x, 1 < c * x → √(1 + c * x) * √(-1 + c * x) ≠ 0 := fun x hx =>
    mul_ne_zero (Real.sqrt_ne_zero'.2 (by linarith)) (Real.sqrt_ne_zero'.2 (by linarith))
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have r1 : ∀ᶠ x in 𝓝 t, 0 ≤ 1 + c * x := hC'.mono fun x hx => by linarith
  have r2 : ∀ᶠ x in 𝓝 t, 0 ≤ -1 + c * x := hC'.mono fun x hx => by linarith
  have hs : ∀ᶠ x in 𝓝 t, ¬√(1 + c * x) = 0 ∧ ¬√(-1 + c * x) = 0 ∨
      0 < √(1 + c * x) * √(-1 + c * x) ∨ √(1 + c * x) * √(-1 + c * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k :=
    hC'.mono fun x hx => Or.inl ⟨Real.sqrt_ne_zero'.2 (by linarith),
      Real.sqrt_ne_zero'.2 (by linarith)⟩
  have hs1 : ∀ᶠ x in 𝓝 t, ¬√(1 + c * x) = 0 ∨ 0 < √(1 + c * x) ∨
      √(1 + c * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k :=
    hC'.mono fun x hx => Or.inl (Real.sqrt_ne_zero'.2 (by linarith))
  have hs2 : ∀ᶠ x in 𝓝 t, ¬√(-1 + c * x) = 0 ∨ 0 < √(-1 + c * x) ∨
      √(-1 + c * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k :=
    hC'.mono fun x hx => Or.inl (Real.sqrt_ne_zero'.2 (by linarith))
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals assumption
  · repeat' apply And.intro
    all_goals assumption
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dA := ((arcosh_d ht).const_mul b).const_add a
  have dP := dA.rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dP
  have main := ((((hasDerivAt_id t).mul (s_d ht)).mul dP).const_mul (√d1 * √(-d2) * 2⁻¹)).sub
    ((i1.const_mul (b * c * n * 2⁻¹ * (√d1 * √(-d2)))).add (i2.const_mul (2⁻¹ * (√d1 * √(-d2)))))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : √(1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp only [key1 x hx, key2 x hx, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id]
    generalize √(1 + c * x) = u at u0 ⊢
    generalize √(-1 + c * x) = w at w0 ⊢
    field_simp
    ring
  · rw [key1 t ht, key2 t ht]
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have hu := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + c * t by linarith)
    have hw := Real.sq_sqrt (show (0 : ℝ) ≤ -1 + c * t by linarith)
    simp only [Pi.mul_apply, id]
    field_simp
    linear_combination (-(√d1 * √(-d2) * (a + b * Real.arcosh (c * t)) ^ n * √(-1 + c *
      t) ^ 2)) * hu +
      (-(√d1 * √(-d2) * (a + b * Real.arcosh (c * t)) ^ n * (1 + c * t))) * hw

/-- 7.2.3 #8, recurrence for `(d + e x²)^p` with `p > 0`: `(d + e x²)^p = (-d)^p (1 + c x)^p (-1 + c
x)^p`. -/
theorem rule10_fractional_real : rule10.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule10.conditions
    rule10.body rule10.result
      rule10.integrals
  intro env hcs t hF
  simp [rule10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨hQ, hC, hA⟩ := hF
  obtain ⟨hce, hn, hp⟩ := hcs
  change 0 < n at hn
  change 0 < p at hp
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have he : e = -(c ^ 2 * d) := by linarith
  subst he
  have hdk : d < 0 ∨ ∃ k : ℤ, p = k := by
    rcases hQ.self_of_nhds with h | h
    · left
      by_contra h'
      have h' := not_lt.1 h'
      nlinarith [mul_nonneg h' (show (0 : ℝ) ≤ (c * t) ^ 2 - 1 by nlinarith)]
    · exact Or.inr h.2
  have hQ0 : d + -(c ^ 2 * d) * t ^ 2 ≠ 0 := by
    rcases hQ.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hQ0
  have hK : (-d) ^ p ≠ 0 := by
    rcases hdk with h | ⟨k, rfl⟩
    · exact (Real.rpow_pos_of_pos (by linarith) _).ne'
    · rw [Real.rpow_intCast]
      exact zpow_ne_zero _ (neg_ne_zero.2 hd0)
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hQ1 : ∀ᶠ x in 𝓝 t, 0 < d + -(c ^ 2 * d) * x ^ 2 ∨
      d + -(c ^ 2 * d) * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, p + -1 = ↑k :=
    hQ.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hUq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + c * x ∨ 1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hWq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < -1 + c * x ∨ -1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hUW : ∀ᶠ x in 𝓝 t, ¬(1 + c * x) ^ p = 0 ∧ ¬(-1 + c * x) ^ p = 0 ∨
      0 < (1 + c * x) ^ p * (-1 + c * x) ^ p ∨
        (1 + c * x) ^ p * (-1 + c * x) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl ⟨(Real.rpow_pos_of_pos (by linarith) p).ne',
      (Real.rpow_pos_of_pos (by linarith) p).ne'⟩
  have h2p : ¬2 * p + 1 = 0 ∨ 0 < 2 * p + 1 ∨ 2 * p + 1 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    Or.inl (by linarith)
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  have hU0 : 0 < 1 + c * t := by linarith
  have hW0 : 0 < -1 + c * t := by linarith
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ : HasDerivAt (fun x => d + -(c ^ 2 * d) * x ^ 2) (-(c ^ 2 * d) * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-(c ^ 2 * d))).const_add d).congr_deriv ?_
    push_cast
    ring
  have dQp := dQ.rpow_const (p := p) (Or.inl hQ0)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dQp dP
  have main := (((((hasDerivAt_id t).mul dQp).mul dP).const_mul (2 * p + 1)⁻¹).add
    (i1.const_mul (2 * d * p * (2 * p + 1)⁻¹))).sub
      (i2.const_mul (b * c * n * (2 * p + 1)⁻¹ * (-d) ^ p))
  have h2p0 : 2 * p + 1 ≠ 0 := by linarith
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id]
    rw [qsplit hx hdk]
    generalize (1 + c * x) ^ p = u at u0 ⊢
    generalize (-1 + c * x) ^ p = w at w0 ⊢
    field_simp
    ring
  · have eQ : (d + -(c ^ 2 * d) * t ^ 2) ^ (p + -1) =
        (d + -(c ^ 2 * d) * t ^ 2) ^ p / (d + -(c ^ 2 * d) * t ^ 2) := by
      rw [← sub_eq_add_neg, Real.rpow_sub_one hQ0]
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have U0 : (1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hU0 p).ne'
    have W0 : (-1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hW0 p).ne'
    simp only [Pi.mul_apply, id]
    have hq : 1 - c ^ 2 * t ^ 2 ≠ 0 := (show 1 - c ^ 2 * t ^ 2 < 0 by nlinarith).ne
    rw [eQ, half_pow hU0, half_pow hW0, qsplit ht hdk]
    field_simp
    linear_combination (2 * p * ((a + b * Real.arcosh (c * t)) ^ n * √(1 + c * t) *
      √(-1 + c * t))) * inv_mul_cancel₀ hq

/-- 7.2.3 #9, recurrence for `(d1 + e1 x)^p (d2 + e2 x)^p` with `p > 0`: each factor splits off
`d1^p` and `(-d2)^p`. -/
theorem rule11_fractional_real : rule11.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule11.conditions
    rule11.body rule11.result
      rule11.integrals
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨⟨hQ1, hQ2⟩, hC, hA⟩ := hF
  obtain ⟨he1, he2, hn, hp⟩ := hcs
  change 0 < n at hn
  change 0 < p at hp
  subst he1 he2
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have f1 : ∀ x, d1 + c * d1 * x = d1 * (1 + c * x) := fun x => by ring
  have f2 : ∀ x, d2 + -(c * d2) * x = -d2 * (-1 + c * x) := fun x => by ring
  have k1 : 0 < d1 ∨ ∃ k : ℤ, p = k := by
    rcases hQ1.self_of_nhds with h | h
    · left
      rw [f1] at h
      exact pos_of_mul_pos_left h (by linarith)
    · exact Or.inr h.2
  have k2 : 0 < -d2 ∨ ∃ k : ℤ, p = k := by
    rcases hQ2.self_of_nhds with h | h
    · left
      rw [f2] at h
      exact pos_of_mul_pos_left h (by linarith)
    · exact Or.inr h.2
  have q1 : d1 + c * d1 * t ≠ 0 := by
    rcases hQ1.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have q2 : d2 + -(c * d2) * t ≠ 0 := by
    rcases hQ2.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have l1 : ∀ x, 1 < c * x → (d1 + c * d1 * x) ^ p = d1 ^ p * (1 + c * x) ^ p := fun x hx => by
    rw [f1, lsplit (by linarith) k1]
  have l2 : ∀ x, 1 < c * x → (d2 + -(c * d2) * x) ^ p = (-d2) ^ p * (-1 + c * x) ^ p :=
    fun x hx => by rw [f2, lsplit (by linarith) k2]
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hQ1' : ∀ᶠ x in 𝓝 t, 0 < d1 + c * d1 * x ∨ d1 + c * d1 * x ≠ 0 ∧ ∃ k : ℤ, p + -1 = ↑k :=
    hQ1.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hQ2' : ∀ᶠ x in 𝓝 t, 0 < d2 + -(c * d2) * x ∨
      d2 + -(c * d2) * x ≠ 0 ∧ ∃ k : ℤ, p + -1 = ↑k :=
    hQ2.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hUq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + c * x ∨ 1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hWq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < -1 + c * x ∨ -1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hU1 : ∀ᶠ x in 𝓝 t, ¬(1 + c * x) ^ p = 0 ∨ 0 < (1 + c * x) ^ p ∨
      (1 + c * x) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl (Real.rpow_pos_of_pos (by linarith) p).ne'
  have hW1 : ∀ᶠ x in 𝓝 t, ¬(-1 + c * x) ^ p = 0 ∨ 0 < (-1 + c * x) ^ p ∨
      (-1 + c * x) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl (Real.rpow_pos_of_pos (by linarith) p).ne'
  have h2p : ¬2 * p + 1 = 0 ∨ 0 < 2 * p + 1 ∨ 2 * p + 1 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    Or.inl (by linarith)
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  have hU0 : 0 < 1 + c * t := by linarith
  have hW0 : 0 < -1 + c * t := by linarith
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ1 : HasDerivAt (fun x => d1 + c * d1 * x) (c * d1) t := by
    simpa using ((hasDerivAt_id t).const_mul (c * d1)).const_add d1
  have dQ2 : HasDerivAt (fun x => d2 + -(c * d2) * x) (-(c * d2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(c * d2))).const_add d2
  have dP1 := dQ1.rpow_const (p := p) (Or.inl q1)
  have dP2 := dQ2.rpow_const (p := p) (Or.inl q2)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dP1 dP2 dP
  have main := ((((((hasDerivAt_id t).mul dP1).mul dP2).mul dP).const_mul (2 * p + 1)⁻¹).add
    (i1.const_mul (2 * d1 * d2 * p * (2 * p + 1)⁻¹))).sub
      (i2.const_mul (b * c * n * (2 * p + 1)⁻¹ * (d1 ^ p * (-d2) ^ p)))
  have h2p0 : 2 * p + 1 ≠ 0 := by linarith
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id]
    rw [l1 x hx, l2 x hx]
    generalize (1 + c * x) ^ p = u at u0 ⊢
    generalize (-1 + c * x) ^ p = w at w0 ⊢
    field_simp
    ring
  · have hd1 : d1 ≠ 0 := by
      rintro rfl
      simp at q1
    have hd2 : -d2 ≠ 0 := by
      intro h
      rw [neg_eq_zero] at h
      subst h
      simp at q2
    have e1 : (d1 + c * d1 * t) ^ (p + -1) = d1 ^ p * (1 + c * t) ^ p / (d1 * (1 + c * t)) := by
      rw [← sub_eq_add_neg, Real.rpow_sub_one q1, l1 t ht, f1]
    have e2 : (d2 + -(c * d2) * t) ^ (p + -1) =
        (-d2) ^ p * (-1 + c * t) ^ p / (-d2 * (-1 + c * t)) := by
      rw [← sub_eq_add_neg, Real.rpow_sub_one q2, l2 t ht, f2]
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have U0 : (1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hU0 p).ne'
    have W0 : (-1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hW0 p).ne'
    have U1 : 1 + c * t ≠ 0 := hU0.ne'
    have W1 : -1 + c * t ≠ 0 := hW0.ne'
    simp only [Pi.mul_apply, id]
    have hd2' : d2 ≠ 0 := fun h => hd2 (by rw [h, neg_zero])
    rw [e1, e2, half_pow hU0, half_pow hW0, l1 t ht, l2 t ht]
    field_simp
    ring

/-- 7.2.3 #12, recurrence for `(d + e x²)^p` with `p < -1`, `p ≠ -3/2`: the same splitting as #8. -/
theorem rule14_fractional_real : rule14.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule14.conditions
    rule14.body rule14.result
      rule14.integrals
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨hQ, hC, hA⟩ := hF
  obtain ⟨hce, hn, hp, hp3⟩ := hcs
  change 0 < n at hn
  change p < -1 at hp
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have he : e = -(c ^ 2 * d) := by linarith
  subst he
  have hdk : d < 0 ∨ ∃ k : ℤ, p = k := by
    rcases hQ.self_of_nhds with h | h
    · left
      by_contra h'
      have h' := not_lt.1 h'
      nlinarith [mul_nonneg h' (show (0 : ℝ) ≤ (c * t) ^ 2 - 1 by nlinarith)]
    · exact Or.inr h.2
  have hQ0 : d + -(c ^ 2 * d) * t ^ 2 ≠ 0 := by
    rcases hQ.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hQ0
  have hK : (-d) ^ p ≠ 0 := by
    rcases hdk with h | ⟨k, rfl⟩
    · exact (Real.rpow_pos_of_pos (by linarith) _).ne'
    · rw [Real.rpow_intCast]
      exact zpow_ne_zero _ (neg_ne_zero.2 hd0)
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hQ1 : ∀ᶠ x in 𝓝 t, 0 < d + -(c ^ 2 * d) * x ^ 2 ∨
      d + -(c ^ 2 * d) * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, p + 1 = ↑k :=
    hQ.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + 1, by push_cast; linarith⟩⟩
  have hp1 : p + 1 ≠ 0 := by linarith
  have hUq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + c * x ∨ 1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hWq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < -1 + c * x ∨ -1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hUW : ∀ᶠ x in 𝓝 t, ¬(1 + c * x) ^ p = 0 ∧ ¬(-1 + c * x) ^ p = 0 ∨
      0 < (1 + c * x) ^ p * (-1 + c * x) ^ p ∨
        (1 + c * x) ^ p * (-1 + c * x) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl ⟨(Real.rpow_pos_of_pos (by linarith) p).ne',
      (Real.rpow_pos_of_pos (by linarith) p).ne'⟩
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _ | (left; simp [hd0, hp1])
  have hU0 : 0 < 1 + c * t := by linarith
  have hW0 : 0 < -1 + c * t := by linarith
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ : HasDerivAt (fun x => d + -(c ^ 2 * d) * x ^ 2) (-(c ^ 2 * d) * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-(c ^ 2 * d))).const_add d).congr_deriv ?_
    push_cast
    ring
  have dQp := dQ.rpow_const (p := p + 1) (Or.inl hQ0)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dQp dP
  have main := (((((hasDerivAt_id t).mul dQp).mul dP).const_mul (-(2 * d * (p + 1))⁻¹)).add
    (i1.const_mul ((2 * p + 3) * (2 * d * (p + 1))⁻¹))).sub
      (i2.const_mul (b * c * n * (2 * (p + 1))⁻¹ * (-d) ^ p))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id]
    rw [qsplit hx hdk]
    generalize (1 + c * x) ^ p = u at u0 ⊢
    generalize (-1 + c * x) ^ p = w at w0 ⊢
    field_simp
    ring
  · have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have U0 : (1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hU0 p).ne'
    have W0 : (-1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hW0 p).ne'
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have hq : 1 - c ^ 2 * t ^ 2 ≠ 0 := (show 1 - c ^ 2 * t ^ 2 < 0 by nlinarith).ne
    simp only [Pi.mul_apply, id]
    rw [Real.rpow_add_one hQ0, half_pow' hU0, half_pow' hW0, qsplit ht hdk]
    field_simp
    ring_nf
    linear_combination (-(c * t * b * n * (a + b * Real.arcosh (c * t)) ^ (-1 + n) *
      √(-1 + c * t) ^ 2)) * hu +
      (-(c * t * b * n * (a + b * Real.arcosh (c * t)) ^ (-1 + n) * (1 + c * t))) * hw

/-- 7.2.3 #13, recurrence for `(d1 + e1 x)^p (d2 + e2 x)^p` with `p < -1`, `p ≠ -3/2`: the same
splitting as #9. -/
theorem rule15_fractional_real : rule15.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule15.conditions
    rule15.body rule15.result
      rule15.integrals
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨⟨hQ1, hQ2⟩, hC, hA⟩ := hF
  obtain ⟨he1, he2, hn, hp, hp3⟩ := hcs
  change 0 < n at hn
  change p < -1 at hp
  subst he1 he2
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have f1 : ∀ x, d1 + c * d1 * x = d1 * (1 + c * x) := fun x => by ring
  have f2 : ∀ x, d2 + -(c * d2) * x = -d2 * (-1 + c * x) := fun x => by ring
  have k1 : 0 < d1 ∨ ∃ k : ℤ, p = k := by
    rcases hQ1.self_of_nhds with h | h
    · left
      rw [f1] at h
      exact pos_of_mul_pos_left h (by linarith)
    · exact Or.inr h.2
  have k2 : 0 < -d2 ∨ ∃ k : ℤ, p = k := by
    rcases hQ2.self_of_nhds with h | h
    · left
      rw [f2] at h
      exact pos_of_mul_pos_left h (by linarith)
    · exact Or.inr h.2
  have q1 : d1 + c * d1 * t ≠ 0 := by
    rcases hQ1.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have q2 : d2 + -(c * d2) * t ≠ 0 := by
    rcases hQ2.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have l1 : ∀ x, 1 < c * x → (d1 + c * d1 * x) ^ p = d1 ^ p * (1 + c * x) ^ p := fun x hx => by
    rw [f1, lsplit (by linarith) k1]
  have l2 : ∀ x, 1 < c * x → (d2 + -(c * d2) * x) ^ p = (-d2) ^ p * (-1 + c * x) ^ p :=
    fun x hx => by rw [f2, lsplit (by linarith) k2]
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hQ1' : ∀ᶠ x in 𝓝 t, 0 < d1 + c * d1 * x ∨ d1 + c * d1 * x ≠ 0 ∧ ∃ k : ℤ, p + 1 = ↑k :=
    hQ1.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + 1, by push_cast; linarith⟩⟩
  have hQ2' : ∀ᶠ x in 𝓝 t, 0 < d2 + -(c * d2) * x ∨
      d2 + -(c * d2) * x ≠ 0 ∧ ∃ k : ℤ, p + 1 = ↑k :=
    hQ2.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + 1, by push_cast; linarith⟩⟩
  have hUq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + c * x ∨ 1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hWq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < -1 + c * x ∨ -1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hU1 : ∀ᶠ x in 𝓝 t, ¬(1 + c * x) ^ p = 0 ∨ 0 < (1 + c * x) ^ p ∨
      (1 + c * x) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl (Real.rpow_pos_of_pos (by linarith) p).ne'
  have hW1 : ∀ᶠ x in 𝓝 t, ¬(-1 + c * x) ^ p = 0 ∨ 0 < (-1 + c * x) ^ p ∨
      (-1 + c * x) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl (Real.rpow_pos_of_pos (by linarith) p).ne'
  have hp1 : p + 1 ≠ 0 := by linarith
  have hd1 : d1 ≠ 0 := by
    rintro rfl
    simp at q1
  have hd2' : d2 ≠ 0 := by
    rintro rfl
    simp at q2
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _ | (left; simp [hd1, hd2', hp1])
  have hU0 : 0 < 1 + c * t := by linarith
  have hW0 : 0 < -1 + c * t := by linarith
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ1 : HasDerivAt (fun x => d1 + c * d1 * x) (c * d1) t := by
    simpa using ((hasDerivAt_id t).const_mul (c * d1)).const_add d1
  have dQ2 : HasDerivAt (fun x => d2 + -(c * d2) * x) (-(c * d2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(c * d2))).const_add d2
  have dP1 := dQ1.rpow_const (p := p + 1) (Or.inl q1)
  have dP2 := dQ2.rpow_const (p := p + 1) (Or.inl q2)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dP1 dP2 dP
  have main := ((((((hasDerivAt_id t).mul dP1).mul dP2).mul dP).const_mul
    (-(2 * d1 * d2 * (p + 1))⁻¹)).add (i1.const_mul ((2 * p + 3) * (2 * d1 * d2 * (p + 1))⁻¹))).sub
      (i2.const_mul (b * c * n * (2 * (p + 1))⁻¹ * (d1 ^ p * (-d2) ^ p)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id]
    rw [l1 x hx, l2 x hx]
    generalize (1 + c * x) ^ p = u at u0 ⊢
    generalize (-1 + c * x) ^ p = w at w0 ⊢
    field_simp
    ring
  · have hd2 : -d2 ≠ 0 := neg_ne_zero.2 hd2'
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have U0 : (1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hU0 p).ne'
    have W0 : (-1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hW0 p).ne'
    have U1 : 1 + c * t ≠ 0 := hU0.ne'
    have W1 : -1 + c * t ≠ 0 := hW0.ne'
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    simp only [Pi.mul_apply, id]
    rw [Real.rpow_add_one q1, Real.rpow_add_one q2, half_pow' hU0, half_pow' hW0, l1 t ht, l2 t ht,
      f1, f2]
    field_simp
    ring_nf
    linear_combination (-(d1 ^ p * (-d2) ^ p * c * t * b * n * (a + b * Real.arcosh (c *
      t)) ^ (-1 + n) *
      √(-1 + c * t) ^ 2)) * hu +
      (-(d1 ^ p * (-d2) ^ p * c * t * b * n * (a + b * Real.arcosh (c * t)) ^ (-1 + n) *
        (1 + c * t))) * hw

/-- 7.2.3 #10, recurrence for `(d + e x²)^(-3/2)`: the base is positive, so `d < 0`. -/
theorem rule12_fractional_real : rule12.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule12.conditions
    rule12.body rule12.result
      rule12.integrals
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨hC, hA⟩, hQd, -⟩ := hF
  obtain ⟨hce, hn⟩ := hcs
  change 0 < n at hn
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have he : e = -(c ^ 2 * d) := by linarith
  subst he
  have hQp : ∀ᶠ x in 𝓝 t, 0 < d + -(c ^ 2 * d) * x ^ 2 := hQd.mono fun x h => pos_of_three_halves h
  have hd : d < 0 := by
    have h0 := hQp.self_of_nhds
    by_contra h
    have h := not_lt.1 h
    nlinarith [mul_nonneg h (show (0 : ℝ) ≤ (c * t) ^ 2 - 1 by nlinarith)]
  have key : ∀ x, 1 < c * x →
      √(d + -(c ^ 2 * d) * x ^ 2) = √(-d) * (√(1 + c * x) * √(-1 + c * x)) := by
    intro x hx
    rw [show d + -(c ^ 2 * d) * x ^ 2 = -d * ((1 + c * x) * (-1 + c * x)) by ring,
      Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith)]
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hq1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ 0 < 1 + -(c ^ 2 * x ^ 2) ∨
      1 + -(c ^ 2 * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl (show 1 + -(c ^ 2 * x ^ 2) < 0 by nlinarith).ne
  have hR : ∀ᶠ x in 𝓝 t, 0 ≤ d + -(c ^ 2 * d) * x ^ 2 := hQp.mono fun x h => h.le
  have hdQ : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬√(d + -(c ^ 2 * d) * x ^ 2) = 0 ∨
      0 < d * √(d + -(c ^ 2 * d) * x ^ 2) ∨
        d * √(d + -(c ^ 2 * d) * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQp.mono fun x h => Or.inl ⟨hd.ne, (Real.sqrt_pos.2 h).ne'⟩
  have hd' : ¬d = 0 ∨ 0 < d ∨ d ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k := Or.inl hd.ne
  have r1 : ∀ᶠ x in 𝓝 t, 0 ≤ 1 + c * x := hC'.mono fun x hx => by linarith
  have r2 : ∀ᶠ x in 𝓝 t, 0 ≤ -1 + c * x := hC'.mono fun x hx => by linarith
  have hsq : ∀ᶠ x in 𝓝 t, ¬√(d + -(c ^ 2 * d) * x ^ 2) = 0 ∨ 0 < √(d + -(c ^ 2 * d) * x ^ 2) ∨
      √(d + -(c ^ 2 * d) * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQp.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'
  refine ⟨?_, fun Φ i1 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals assumption
  · repeat' apply And.intro
    all_goals assumption
  have hQt := hQp.self_of_nhds
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ : HasDerivAt (fun x => d + -(c ^ 2 * d) * x ^ 2) (-(c ^ 2 * d) * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-(c ^ 2 * d))).const_add d).congr_deriv ?_
    push_cast
    ring
  have hs0 : d * √(d + -(c ^ 2 * d) * t ^ 2) ≠ 0 := mul_ne_zero hd.ne (Real.sqrt_pos.2 hQt).ne'
  have dS := ((dQ.sqrt hQt.ne').const_mul d).inv hs0
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dP
  have main := (((hasDerivAt_id t).mul dP).mul dS).add (i1.const_mul (b * c * n * d⁻¹ * (√(-d))⁻¹))
  have hk : √(-d) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : √(1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.inv_apply, id]
    rw [key x hx]
    generalize √(1 + c * x) = u at u0 ⊢
    generalize √(-1 + c * x) = w at w0 ⊢
    field_simp
  · have e32 : (d + -(c ^ 2 * d) * t ^ 2) ^ (3 * 2⁻¹ : ℝ) =
        (d + -(c ^ 2 * d) * t ^ 2) * √(d + -(c ^ 2 * d) * t ^ 2) := by
      rw [show (3 : ℝ) * 2⁻¹ = 1 + 1 / 2 by norm_num, Real.rpow_add hQt, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hU0 : 0 < 1 + c * t := by linarith
    have hW0 : 0 < -1 + c * t := by linarith
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have hq : 1 + -(c ^ 2 * t ^ 2) ≠ 0 := (show 1 + -(c ^ 2 * t ^ 2) < 0 by nlinarith).ne
    have hq' : 1 - c ^ 2 * t ^ 2 ≠ 0 := (show 1 - c ^ 2 * t ^ 2 < 0 by nlinarith).ne
    have hd0 : d ≠ 0 := hd.ne
    have hk2 := Real.sq_sqrt (show (0 : ℝ) ≤ -d by linarith)
    simp only [Pi.mul_apply, Pi.inv_apply, id]
    rw [e32, key t ht]
    have hs : √(1 + c * t) ^ 2 * √(-1 + c * t) ^ 2 = c ^ 2 * t ^ 2 - 1 := by
      rw [hu, hw]
      ring
    field_simp
    ring_nf
    linear_combination (c * t * b * n * (a + b * Real.arcosh (c * t)) ^ (-1 + n) * √(1 + c * t) *
      √(-1 + c * t) * √(-d) ^ 2 - c ^ 2 * t ^ 2 * (a + b * Real.arcosh (c * t)) ^ n *
        √(-d) ^ 2) * hs -
      c ^ 2 * t ^ 2 * (a + b * Real.arcosh (c * t)) ^ n * (c ^ 2 * t ^ 2 - 1) * hk2

/-- 7.2.3 #11, recurrence for `(d1 + e1 x)^(-3/2) (d2 + e2 x)^(-3/2)`: both bases are positive. -/
theorem rule13_fractional_real : rule13.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule13.conditions
    rule13.body rule13.result
      rule13.integrals
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨hC, hA⟩, ⟨hQd1, hQd2⟩, -⟩ := hF
  obtain ⟨he1, he2, hn⟩ := hcs
  change 0 < n at hn
  subst he1 he2
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have hQ1 : ∀ᶠ x in 𝓝 t, 0 < d1 + c * d1 * x := hQd1.mono fun x h => pos_of_three_halves h
  have hQ2 : ∀ᶠ x in 𝓝 t, 0 < d2 + -(c * d2) * x := hQd2.mono fun x h => pos_of_three_halves h
  have hd1 : 0 < d1 := by
    have h0 := hQ1.self_of_nhds
    rw [show d1 + c * d1 * t = d1 * (1 + c * t) by ring] at h0
    exact pos_of_mul_pos_left h0 (by linarith)
  have hd2 : 0 < -d2 := by
    have h0 := hQ2.self_of_nhds
    rw [show d2 + -(c * d2) * t = -d2 * (-1 + c * t) by ring] at h0
    exact pos_of_mul_pos_left h0 (by linarith)
  have key1 : ∀ x, 1 < c * x → √(d1 + c * d1 * x) = √d1 * √(1 + c * x) := by
    intro x hx
    rw [show d1 + c * d1 * x = d1 * (1 + c * x) by ring, Real.sqrt_mul hd1.le]
  have key2 : ∀ x, 1 < c * x → √(d2 + -(c * d2) * x) = √(-d2) * √(-1 + c * x) := by
    intro x hx
    rw [show d2 + -(c * d2) * x = -d2 * (-1 + c * x) by ring, Real.sqrt_mul hd2.le]
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hq1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ 0 < 1 + -(c ^ 2 * x ^ 2) ∨
      1 + -(c ^ 2 * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl (show 1 + -(c ^ 2 * x ^ 2) < 0 by nlinarith).ne
  have hR1 : ∀ᶠ x in 𝓝 t, 0 ≤ d1 + c * d1 * x := hQ1.mono fun x h => h.le
  have hR2 : ∀ᶠ x in 𝓝 t, 0 ≤ d2 + -(c * d2) * x := hQ2.mono fun x h => h.le
  have hd2' : d2 ≠ 0 := by linarith
  have hdQ : ∀ᶠ x in 𝓝 t,
      ((¬d1 = 0 ∧ ¬d2 = 0) ∧ ¬√(d1 + c * d1 * x) = 0) ∧ ¬√(d2 + -(c * d2) * x) = 0 ∨
        0 < d1 * d2 * √(d1 + c * d1 * x) * √(d2 + -(c * d2) * x) ∨
          d1 * d2 * √(d1 + c * d1 * x) * √(d2 + -(c * d2) * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    (hQ1.and hQ2).mono fun x h => Or.inl ⟨⟨⟨hd1.ne', hd2'⟩, (Real.sqrt_pos.2 h.1).ne'⟩,
      (Real.sqrt_pos.2 h.2).ne'⟩
  have hd' : ¬d1 = 0 ∧ ¬d2 = 0 ∨ 0 < d1 * d2 ∨ d1 * d2 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    Or.inl ⟨hd1.ne', hd2'⟩
  have r1 : ∀ᶠ x in 𝓝 t, 0 ≤ 1 + c * x := hC'.mono fun x hx => by linarith
  have r2 : ∀ᶠ x in 𝓝 t, 0 ≤ -1 + c * x := hC'.mono fun x hx => by linarith
  have hs1 : ∀ᶠ x in 𝓝 t, ¬√(d1 + c * d1 * x) = 0 ∨ 0 < √(d1 + c * d1 * x) ∨
      √(d1 + c * d1 * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQ1.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'
  have hs2 : ∀ᶠ x in 𝓝 t, ¬√(d2 + -(c * d2) * x) = 0 ∨ 0 < √(d2 + -(c * d2) * x) ∨
      √(d2 + -(c * d2) * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQ2.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'
  refine ⟨?_, fun Φ i1 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals assumption
  · repeat' apply And.intro
    all_goals assumption
  have q1 := hQ1.self_of_nhds
  have q2 := hQ2.self_of_nhds
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ1 : HasDerivAt (fun x => d1 + c * d1 * x) (c * d1) t := by
    simpa using ((hasDerivAt_id t).const_mul (c * d1)).const_add d1
  have dQ2 : HasDerivAt (fun x => d2 + -(c * d2) * x) (-(c * d2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(c * d2))).const_add d2
  have hs0 : d1 * d2 * √(d1 + c * d1 * t) * √(d2 + -(c * d2) * t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hd1.ne' hd2') (Real.sqrt_pos.2 q1).ne')
      (Real.sqrt_pos.2 q2).ne'
  have dS := ((((dQ1.sqrt q1.ne').const_mul (d1 * d2)).mul (dQ2.sqrt q2.ne'))).inv
    (by simpa [mul_assoc] using hs0)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dP
  have main := (((hasDerivAt_id t).mul dP).mul dS).add
    (i1.const_mul (b * c * n * (d1 * d2)⁻¹ * ((√d1)⁻¹ * (√(-d2))⁻¹)))
  have k1 : √d1 ≠ 0 := Real.sqrt_ne_zero'.2 hd1
  have k2 : √(-d2) ≠ 0 := Real.sqrt_ne_zero'.2 hd2
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : √(1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.inv_apply, id]
    rw [key1 x hx, key2 x hx]
    generalize √(1 + c * x) = u at u0 ⊢
    generalize √(-1 + c * x) = w at w0 ⊢
    field_simp
  · have e32 : ∀ u : ℝ, 0 < u → u ^ (3 * 2⁻¹ : ℝ) = u * √u := fun u hu => by
      rw [show (3 : ℝ) * 2⁻¹ = 1 + 1 / 2 by norm_num, Real.rpow_add hu, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hU0 : 0 < 1 + c * t := by linarith
    have hW0 : 0 < -1 + c * t := by linarith
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have hq : 1 + -(c ^ 2 * t ^ 2) ≠ 0 := (show 1 + -(c ^ 2 * t ^ 2) < 0 by nlinarith).ne
    have hk1 := Real.sq_sqrt hd1.le
    have hk2 := Real.sq_sqrt hd2.le
    have U1 : 1 + c * t ≠ 0 := hU0.ne'
    have W1 : -1 + c * t ≠ 0 := hW0.ne'
    simp only [Pi.mul_apply, Pi.inv_apply, id]
    rw [e32 _ q1, e32 _ q2, key1 t ht, key2 t ht,
      show d1 + c * d1 * t = d1 * (1 + c * t) by ring,
      show d2 + -(c * d2) * t = -d2 * (-1 + c * t) by ring]
    have hu3 : √(1 + c * t) ^ 3 = (1 + c * t) * √(1 + c * t) := by rw [pow_succ, hu]
    have hw3 : √(-1 + c * t) ^ 3 = (-1 + c * t) * √(-1 + c * t) := by rw [pow_succ, hw]
    field_simp
    ring_nf
    simp only [hu3, hw3, hu, hw, hk1, hk2]
    ring_nf

end

end OSR.Rubi.S7_2_3
