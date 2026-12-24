module

public import OSR.Toolkit.WeakerConditions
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
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C7.S7_2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicCosine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.RealRule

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_two_mul_add_one _root_.OSR.Toolkit.intValue_real_intCast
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
  have ct := Toolkit.one_lt_mul_of_eventually_one_le (c:=env "c") (t:=t) (by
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
    rw [Toolkit.real_zpow_two_mul_add_one _ _ r0, r2, f1, f2]
    simp only [mul_zpow]
    finishField

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "unpack" : tactic => `(tactic| first | tauto | grind)
local syntax "simplifyOnly" simpArgs : tactic
macro_rules
  | `(tactic| simplifyOnly [$xs,*]) => `(tactic| simp only [$xs,*])

end

section
attribute [local simp] _root_.OSR.Toolkit.real_sin_one_pos _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.real_cos_one_pos
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.real_sin_one_pos,_root_.OSR.Toolkit.real_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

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

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- A bound `1 ≤ c w` holding near `t` holds strictly at `t`. -/
theorem one_lt_of_eventually_mul {c t : ℝ} (h : ∀ᶠ w in 𝓝 t, 1 ≤ c * w) :
    1 < c * t := by
  have hc : c ≠ 0 := by
    intro h0
    have := h.self_of_nhds
    rw [h0, zero_mul] at this
    linarith
  have := Toolkit.one_lt_linear_of_eventually_one_le (c := 0) (d := c) hc (by simpa using h)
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
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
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
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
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
    simp [rule5_nondegenerate, Defined, eval, Interp.real, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hcz, hn1, hS1.le,
      hS2.le, hTw.le, hTw.ne', hw1.le]
    exact fun h => hAw (hk1' h)
  · have hev : (fun w => eval Interp.real (Function.update env "x" w) rule5_nondegenerate.result)
        =ᶠ[𝓝 t]
        fun w => (env "b" * env "c" * (env "n" + 1))⁻¹ * (Real.sqrt (-env "d"))⁻¹ *
          (env "a" + env "b" * Real.arcosh (env "c" * w)) ^ (k + 1) := by
      filter_upwards [hnear1] with w hw1
      have n1 : Real.sqrt (1 + env "c" * w) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have n2 : Real.sqrt (-1 + env "c" * w) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      simp [rule5_nondegenerate, eval, Interp.real, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hsq w hw1,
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
      simp [rule5_nondegenerate, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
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
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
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
    simp [rule6_nondegenerate, Defined, eval, Interp.real, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hcz, hn1, hS1.le,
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
      simp [rule6_nondegenerate, eval, Interp.real, en1, Toolkit.intValue_real_neg_one, hq1 w, hq2 w,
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
      simp [rule6_nondegenerate, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one]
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

/-- A base raised to `3/2` (not an integer) is defined only when it is positive. -/
theorem pos_of_three_halves {u : ℝ}
    (h : (∃ n, Interp.real.toInt? (3 * 2⁻¹) = some n ∧ (n < 0 → ¬u = 0)) ∨
      0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (3 * 2⁻¹ : ℝ) = ↑k) : 0 < u := by
  rcases h with ⟨m, hm, -⟩ | h | ⟨-, k, hk⟩
  · exact absurd ((Interp.real.toInt?_eq _ _).1 hm) (Toolkit.three_halves_ne_intCast m)
  · exact h
  · exact absurd hk (Toolkit.three_halves_ne_intCast k)

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

end

end OSR.Rubi.S7_2_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_2_3.rule5_fractional_real : OSR.Rubi.S7_2_3.rule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_2_3.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_2_3.rule5, OSR.Rubi.S7_2_3.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_2_3.rule5])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S7_2_3.rule5])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_2_3.rule5])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_2_3.rule5])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S7_2_3.rule5])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_2_3.rule5_nondegenerate_fractional_real

theorem OSR.Rubi.S7_2_3.rule5_real : OSR.Rubi.S7_2_3.rule5.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_2_3.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_2_3.rule5, OSR.Rubi.S7_2_3.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_2_3.rule5])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S7_2_3.rule5])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_2_3.rule5])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_2_3.rule5])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S7_2_3.rule5])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_2_3.rule5_nondegenerate_real

theorem OSR.Rubi.S7_2_3.rule6_fractional_real : OSR.Rubi.S7_2_3.rule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_2_3.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_2_3.rule6, OSR.Rubi.S7_2_3.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1"))) (by simp [OSR.Rubi.S7_2_3.rule6])
      have h1 := h (.eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2"))) (by simp [OSR.Rubi.S7_2_3.rule6])
      have h2 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S7_2_3.rule6])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_2_3.rule6])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_2_3.rule6])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S7_2_3.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_2_3.rule6_nondegenerate_fractional_real

theorem OSR.Rubi.S7_2_3.rule6_real : OSR.Rubi.S7_2_3.rule6.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_2_3.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_2_3.rule6, OSR.Rubi.S7_2_3.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1"))) (by simp [OSR.Rubi.S7_2_3.rule6])
      have h1 := h (.eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2"))) (by simp [OSR.Rubi.S7_2_3.rule6])
      have h2 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S7_2_3.rule6])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_2_3.rule6])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_2_3.rule6])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S7_2_3.rule6])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_2_3.rule6_nondegenerate_real
