module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C5.S5_1.Lemmas
public import OSR.Rubi.C5.S5_1_3.Stated
public import OSR.Rubi.C7.S7_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseSine
public import OSR.Toolkit.InverseTrigonometric
public import OSR.Toolkit.Statements
public import OSRTest.Calculus
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.WeightedPower

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_3

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_1_3_r13 with non-degeneracy conditions (numerically checked) -/
def rule17_nondegenerate : CRule where
  id := "integration.rubi_5_1_3_r13_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:13"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .sec (.var "x"))))]
  substs := [("I1", (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.var "c") (.var "d")) (.int 0)]
  priority := 19340
  description := "RUBI 5.1.3 #13"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:13" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#13"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

set_option maxHeartbeats 1000000 in
theorem rule17_nondegenerate_real : rule17_nondegenerate.Holds .real := by
  apply antiderivSubst_chain_open Calc.real rule17_nondegenerate.body (rule17_nondegenerate.integrals[0]!).2 (rule17_nondegenerate.substs[0]!).2 (FinalInverse.scale rule17_nondegenerate.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rule17_nondegenerate, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, en] at g3
  have bound := Toolkit.mem_open_interval_of_eventually_closed (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rule17_nondegenerate, FinalInverse.scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hw
    clear * - hw
    tauto)
  have rad := radicandPositive bound
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have co := Real.cos_arcsin (env "c"*t)
  rw [normalRoot] at co
  have si := Real.sin_arcsin bound.1.le bound.2.le
  have hh := hF.self_of_nhds
  ruleSimp [rule17_nondegenerate, FinalInverse.scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hd : env "d"≠0 := by intro hz; simp [hz] at he; tauto
  have hc : env "c"≠0 := by intro hz; simp [hz] at he; tauto
  have fac : env "d"+env "e"*t^2 = env "d"*(1+ -((env "c")^2*t^2)) := by rw [he]; ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rule17_nondegenerate, FinalInverse.scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, normalRoot, co, si, Real.tan_eq_sin_div_cos]
  case refine_6 =>
    rw [fac]
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at r0 r2 ⊢
    rw [← r2]
    finishField
  all_goals basicGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_1_3_r14 with non-degeneracy conditions (numerically checked) -/
def rule18_nondegenerate : CRule where
  id := "integration.rubi_5_1_3_r14_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .csc (.var "x"))))]
  substs := [("I1", (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.var "c") (.var "d")) (.int 0)]
  priority := 19087
  description := "RUBI 5.1.3 #14"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:14" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#14"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

set_option maxHeartbeats 1000000 in
theorem rule18_nondegenerate_real : rule18_nondegenerate.Holds .real := by
  apply antiderivSubst_chain_open Calc.real rule18_nondegenerate.body (rule18_nondegenerate.integrals[0]!).2 (rule18_nondegenerate.substs[0]!).2 (FinalInverse.scale rule18_nondegenerate.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rule18_nondegenerate, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  ruleSimp [Cond.Holds, Defined, eval, Interp.real, en] at g3
  have bound := Toolkit.mem_open_interval_of_eventually_closed (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rule18_nondegenerate, FinalInverse.scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hw
    clear * - hw
    tauto)
  have rad := radicandPositive bound
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have co := Real.sin_arccos (env "c"*t)
  rw [normalRoot] at co
  have si := Real.cos_arccos bound.1.le bound.2.le
  have hh := hF.self_of_nhds
  ruleSimp [rule18_nondegenerate, FinalInverse.scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hd : env "d"≠0 := by intro hz; simp [hz] at he; tauto
  have hc : env "c"≠0 := by intro hz; simp [hz] at he; tauto
  have fac : env "d"+env "e"*t^2 = env "d"*(1+ -((env "c")^2*t^2)) := by rw [he]; ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rule18_nondegenerate, FinalInverse.scale, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, en, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, normalRoot, co, si, Real.tan_eq_sin_div_cos]
  case refine_6 =>
    rw [fac]
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at r0 r2 ⊢
    rw [← r2]
    finishField
  all_goals basicGuard

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem asinRootParts_witness :
    (∀ g∈rule9.conditions,g.Holds .real (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false false) "x" u) rule9.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false false) "x" 0) rule9.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rule9,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rule9,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rule9,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]

theorem acosRootParts_witness :
    (∀ g∈rule10.conditions,g.Holds .real (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false false) "x" u) rule10.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false false) "x" 0) rule10.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rule10,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rule10,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rule10,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness];positivity

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem asinLowerPower_no_residual (env:String→ℝ) (t w:ℝ)
    (F:Defined Interp.real (Function.update env "x" t) rule11.body)
    (H:Defined Interp.real (Function.update env "x" w) rule11.integrals[1]!.2) : False := by
  norm_num [rule11,Defined,eval,Interp.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+-(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.intHalfShift ha (Or.inr hb)

theorem asinLowerPower_witness :
    (∀ g∈rule11.conditions,g.Holds .real (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false false) "x" u) rule11.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false false) "x" 0) rule11.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rule11,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rule11,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rule11,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule11_counterexample_real : ¬ rule11.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" rule11.conditions rule11.body rule11.result rule11.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false false) 0 asinLowerPower_witness.1 asinLowerPower_witness.2.1
  exact ⟨rule11.integrals[1]!, by simp [rule11],asinLowerPower_no_residual _ 0 0 asinLowerPower_witness.2.1.self_of_nhds⟩

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem acosLowerPower_no_residual (env:String→ℝ) (t w:ℝ)
    (F:Defined Interp.real (Function.update env "x" t) rule12.body)
    (H:Defined Interp.real (Function.update env "x" w) rule12.integrals[1]!.2) : False := by
  norm_num [rule12,Defined,eval,Interp.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+-(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.intHalfShift ha (Or.inr hb)

theorem acosLowerPower_witness :
    (∀ g∈rule12.conditions,g.Holds .real (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false false) "x" u) rule12.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false false) "x" 0) rule12.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rule12,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rule12,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rule12,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness];positivity

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule12_counterexample_real : ¬ rule12.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" rule12.conditions rule12.body rule12.result rule12.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false false) 0 acosLowerPower_witness.1 acosLowerPower_witness.2.1
  exact ⟨rule12.integrals[1]!, by simp [rule12],acosLowerPower_no_residual _ 0 0 acosLowerPower_witness.2.1.self_of_nhds⟩

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem asinRaisePower_no_residual (env:String→ℝ) (t w:ℝ)
    (F:Defined Interp.real (Function.update env "x" t) rule15.body)
    (H:Defined Interp.real (Function.update env "x" w) rule15.integrals[1]!.2) : False := by
  norm_num [rule15,Defined,eval,Interp.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.intHalfShift ha (Or.inl hb)

theorem asinRaisePower_witness :
    (∀ g∈rule15.conditions,g.Holds .real (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false true)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false true) "x" u) rule15.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false true) "x" 0) rule15.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rule15,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rule15,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rule15,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule15_counterexample_real : ¬ rule15.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" rule15.conditions rule15.body rule15.result rule15.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false true) 0 asinRaisePower_witness.1 asinRaisePower_witness.2.1
  exact ⟨rule15.integrals[1]!, by simp [rule15],asinRaisePower_no_residual _ 0 0 asinRaisePower_witness.2.1.self_of_nhds⟩

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem acosRaisePower_no_residual (env:String→ℝ) (t w:ℝ)
    (F:Defined Interp.real (Function.update env "x" t) rule16.body)
    (H:Defined Interp.real (Function.update env "x" w) rule16.integrals[1]!.2) : False := by
  norm_num [rule16,Defined,eval,Interp.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.intHalfShift ha (Or.inl hb)

theorem acosRaisePower_witness :
    (∀ g∈rule16.conditions,g.Holds .real (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false true)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false true) "x" u) rule16.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false true) "x" 0) rule16.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rule16,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rule16,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rule16,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness];positivity

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule16_counterexample_real : ¬ rule16.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" rule16.conditions rule16.body rule16.result rule16.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness false true) 0 acosRaisePower_witness.1 acosRaisePower_witness.2.1
  exact ⟨rule16.integrals[1]!, by simp [rule16],acosRaisePower_no_residual _ 0 0 acosRaisePower_witness.2.1.self_of_nhds⟩

theorem asinhRootParts_witness :
    (∀ g∈S7_1_3.rule5.conditions,g.Holds .real (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness true false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness true false) "x" u) S7_1_3.rule5.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness true false) "x" 0) S7_1_3.rule5.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [S7_1_3.rule5,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [S7_1_3.rule5,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg];positivity
  · norm_num [S7_1_3.rule5,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule9_real : rule9.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule9.conditions rule9.body rule9.result rule9.integrals
  intro env gs t source
  have g0:=gs _ (show rule9.conditions[0]! ∈ rule9.conditions by simp [rule9])
  have g1:=gs _ (show rule9.conditions[1]! ∈ rule9.conditions by simp [rule9])
  norm_num [rule9,Defined,eval,Interp.real,Cond.Holds] at g0 g1
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [rule9,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*(-(env "c")^2) := by linarith
  have bounds := S5_1.angleInterior (env "c") t (by
    filter_upwards [source] with z hz
    norm_num [rule9,Defined,eval,Interp.real,hn] at hz
    tauto)
  have pos : 0<1+(-(env "c")^2)*t^2 := by nlinarith [mul_pos (by linarith[bounds.1]:0<1+env "c"*t) (by linarith[bounds.2]:0<1-env "c"*t)]
  have hs:=source.self_of_nhds
  norm_num [rule9,Defined,eval,Interp.real,hn] at hs
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+(-(env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := Toolkit.lp51HyperRootKernel_scaleRoot _ _ _ hd E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+(-(env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arcsin (env "c"*z))^j
  have rt : R t≠0 := (Real.sqrt_pos.mpr pos).ne'
  have cont:Continuous (fun z:ℝ=>1+(-(env "c")^2)*z^2) := by fun_prop
  have reg : ∀ᶠ z in 𝓝 t,0<1+(-(env "c")^2)*z^2 := (continuousAt_const (y:=0)).eventually_lt cont.continuousAt pos
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have aD : HasDerivAt (fun y:ℝ=>env "a"+env "b"*Real.arcsin (env "c"*y)) (((env "b"*env "c"))/R t) t := by
    apply ((((Real.hasDerivAt_arcsin bounds.1.ne' bounds.2.ne).comp t line).const_mul (env "b")).const_add (env "a")).congr_deriv
    dsimp [R]
    simp only [mul_pow,neg_mul,sub_eq_add_neg,div_eq_mul_inv]
    ring
  have pD : HasDerivAt P (((env "b"*env "c"))*env "n"*(env "a"+env "b"*Real.arcsin (env "c"*t))^(j-1)/R t) t := by
    apply ((hasDerivAt_zpow j (env "a"+env "b"*Real.arcsin (env "c"*t)) (Or.inr (by omega))).comp t aD).congr_deriv
    rw [en]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [rule9,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega
    simp only [neg_mul] at good rpos
    rcases hl with rfl | rfl <;> norm_num [rule9,Defined,eval,Interp.real,hn,hj,jn,j1,good.le,good.ne',rpos.ne'] at hz ⊢ <;> grind
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    simp only [neg_mul] at good rpos
    norm_num [rule9,Defined,eval,Interp.real,hn,recEnv,jn,good.le,good.ne',rpos.ne'] at hz ⊢ ; grind
  · have sr:=slopes _ (show rule9.integrals[0]!∈rule9.integrals by simp [rule9])
    have ss:=slopes _ (show rule9.integrals[1]!∈rule9.integrals by simp [rule9])
    norm_num [rule9,Defined,eval,Interp.real,hn,hj,recEnv] at sr ss ⊢
    have result := Toolkit.rootPartsKernel R P (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) (-(env "c")^2) ((env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arcsin (env "c"*t))^(j-1)) t rt (Real.sq_sqrt pos.le) (Toolkit.lp51HyperRootKernel_radicalSlope _ t pos) pD
      (by simpa only [sub_eq_add_neg] using sr)
      (by simpa only [P,R,neg_mul,div_eq_mul_inv] using ss)
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [R,P]
    rw [rq z]
    simp only [neg_mul,sub_eq_add_neg] at hz nz ⊢
    generalize Real.sqrt (1 + -((env "c")^2*z^2))=S at nz ⊢
    field_simp [nz]

theorem rule10_real : rule10.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule10.conditions rule10.body rule10.result rule10.integrals
  intro env gs t source
  have g0:=gs _ (show rule10.conditions[0]! ∈ rule10.conditions by simp [rule10])
  have g1:=gs _ (show rule10.conditions[1]! ∈ rule10.conditions by simp [rule10])
  norm_num [rule10,Defined,eval,Interp.real,Cond.Holds] at g0 g1
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [rule10,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*(-(env "c")^2) := by linarith
  have bounds := S5_1.angleInterior (env "c") t (by
    filter_upwards [source] with z hz
    norm_num [rule10,Defined,eval,Interp.real,hn] at hz
    tauto)
  have pos : 0<1+(-(env "c")^2)*t^2 := by nlinarith [mul_pos (by linarith[bounds.1]:0<1+env "c"*t) (by linarith[bounds.2]:0<1-env "c"*t)]
  have hs:=source.self_of_nhds
  norm_num [rule10,Defined,eval,Interp.real,hn] at hs
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+(-(env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := Toolkit.lp51HyperRootKernel_scaleRoot _ _ _ hd E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+(-(env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arccos (env "c"*z))^j
  have rt : R t≠0 := (Real.sqrt_pos.mpr pos).ne'
  have cont:Continuous (fun z:ℝ=>1+(-(env "c")^2)*z^2) := by fun_prop
  have reg : ∀ᶠ z in 𝓝 t,0<1+(-(env "c")^2)*z^2 := (continuousAt_const (y:=0)).eventually_lt cont.continuousAt pos
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have aD : HasDerivAt (fun y:ℝ=>env "a"+env "b"*Real.arccos (env "c"*y)) ((-(env "b"*env "c"))/R t) t := by
    apply ((((Real.hasDerivAt_arccos bounds.1.ne' bounds.2.ne).comp t line).const_mul (env "b")).const_add (env "a")).congr_deriv
    dsimp [R]
    simp only [mul_pow,neg_mul,sub_eq_add_neg,div_eq_mul_inv]
    ring
  have pD : HasDerivAt P ((-(env "b"*env "c"))*env "n"*(env "a"+env "b"*Real.arccos (env "c"*t))^(j-1)/R t) t := by
    apply ((hasDerivAt_zpow j (env "a"+env "b"*Real.arccos (env "c"*t)) (Or.inr (by omega))).comp t aD).congr_deriv
    rw [en]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [rule10,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega
    simp only [neg_mul] at good rpos
    rcases hl with rfl | rfl <;> norm_num [rule10,Defined,eval,Interp.real,hn,hj,jn,j1,good.le,good.ne',rpos.ne'] at hz ⊢ <;> grind
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    simp only [neg_mul] at good rpos
    norm_num [rule10,Defined,eval,Interp.real,hn,recEnv,jn,good.le,good.ne',rpos.ne'] at hz ⊢ ; grind
  · have sr:=slopes _ (show rule10.integrals[0]!∈rule10.integrals by simp [rule10])
    have ss:=slopes _ (show rule10.integrals[1]!∈rule10.integrals by simp [rule10])
    norm_num [rule10,Defined,eval,Interp.real,hn,hj,recEnv] at sr ss ⊢
    have result := Toolkit.rootPartsKernel R P (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) (-(env "c")^2) (-(env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arccos (env "c"*t))^(j-1)) t rt (Real.sq_sqrt pos.le) (Toolkit.lp51HyperRootKernel_radicalSlope _ t pos) pD
      (by simpa only [sub_eq_add_neg] using sr)
      (by simpa only [P,R,neg_mul,div_eq_mul_inv] using ss)
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [R,P]
    rw [rq z]
    simp only [neg_mul,sub_eq_add_neg] at hz nz ⊢
    generalize Real.sqrt (1 + -((env "c")^2*z^2))=S at nz ⊢
    field_simp [nz]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

theorem nextInv513R3_readNegPred : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_1_3_r3 with non-degeneracy conditions (numerically checked) -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_5_1_3_r3_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12339
  description := "RUBI 5.1.3 #3"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:3" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#3"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
attribute [local simp] _root_.OSR.Rubi.S5_1_3.nextInv513R3_readNegPred

set_option maxHeartbeats 1400000 in
theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  refine antideriv_open Calc.real rule5_nondegenerate.body rule5_nondegenerate.result ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rule5_nondegenerate, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, en] at g2
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rule5_nondegenerate, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, NextInv.normalRoot, Real.sqrt_eq_zero', en] at hw
    clear * - hw
    tauto)
  have hrad := NextInv.radicandPositive hh
  have hsr := Real.sqrt_pos.2 hrad
  have hsr0 := hsr.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have hDom := hF.self_of_nhds
  invSimp [rule5_nondegenerate, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, NextInv.normalRoot, Real.sqrt_eq_zero', en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hR : 0 < (env "d"+env "e"*t^2) := by grind -ring
  have hR0 := (Real.sqrt_pos.2 hR).ne'
  have hRsq := Real.sq_sqrt hR.le
  have hB : kn<0 → (env "a"+env "b"*Real.arcsin (env "c"*t)) ≠0 := by assumption
  refine ⟨?_,?_,?_⟩
  all_goals invSimp [rule5_nondegenerate, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, NextInv.normalRoot, Real.sqrt_eq_zero', en]
  case refine_3 =>
    rw [Toolkit.real_zpow_add_one_of hB]
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))^kn=U
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))=V
    generalize (Real.sqrt (env "d"+env "e"*t^2))=D at hR0 hRsq ⊢
    generalize (Real.sqrt (1+ -((env "c")^2*t^2)))=R at hsr0 hsq ⊢
    field_simp [*]
    have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
    rw [heq] at hRsq ⊢
    ring_nf
    simp only [hRsq, hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

theorem nextInv513R4_readNegPred : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_1_3_r4 with non-degeneracy conditions (numerically checked) -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_5_1_3_r4_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12329
  description := "RUBI 5.1.3 #4"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:4" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#4"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
attribute [local simp] _root_.OSR.Rubi.S5_1_3.nextInv513R4_readNegPred

set_option maxHeartbeats 1400000 in
theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  refine antideriv_open Calc.real rule6_nondegenerate.body rule6_nondegenerate.result ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rule6_nondegenerate, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, en] at g2
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rule6_nondegenerate, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, NextInv.normalRoot, Real.sqrt_eq_zero', en] at hw
    clear * - hw
    tauto)
  have hrad := NextInv.radicandPositive hh
  have hsr := Real.sqrt_pos.2 hrad
  have hsr0 := hsr.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have hDom := hF.self_of_nhds
  invSimp [rule6_nondegenerate, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, NextInv.normalRoot, Real.sqrt_eq_zero', en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hR : 0 < (env "d"+env "e"*t^2) := by grind -ring
  have hR0 := (Real.sqrt_pos.2 hR).ne'
  have hRsq := Real.sq_sqrt hR.le
  have hB : kn<0 → (env "a"+env "b"*Real.arccos (env "c"*t)) ≠0 := by assumption
  refine ⟨?_,?_,?_⟩
  all_goals invSimp [rule6_nondegenerate, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, NextInv.normalRoot, Real.sqrt_eq_zero', en]
  case refine_3 =>
    rw [Toolkit.real_zpow_add_one_of hB]
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^kn=U
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))=V
    generalize (Real.sqrt (env "d"+env "e"*t^2))=D at hR0 hRsq ⊢
    generalize (Real.sqrt (1+ -((env "c")^2*t^2)))=R at hsr0 hsq ⊢
    field_simp [*]
    have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
    rw [heq] at hRsq ⊢
    ring_nf
    simp only [hRsq, hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.3 #9: lowering `n` by 1. -/
theorem rubi513r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule13.conditions
      rule13.body rule13.result
      rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hban := ic.arcsin_mul_near (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hba (fun x => by ring)
  have hbar5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbar52 := ic.root_sq _ hbar5.self_of_nhds
  have hbas5u0 := ic.radicand_ne hbar5.self_of_nhds (K.ne_of_closed_neg_one hbas5.self_of_nhds)
  have hbas50 := K.ne_of_closed_neg_one hbas5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsin (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_of_closed_neg_one hbas5
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_of_closed_neg_one hbas5
    exact Or.inl (by grind)
  have hdi3 : ∀ᶠ x in 𝓝 t, ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_of_closed_neg_one hbas5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arcsin (c * v)) hbb.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsin_at (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas50 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbd0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind))).fun_add (((((chain (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbar5.self_of_nhds hbas5u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_mul ((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbc.self_of_nhds hbd0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv (by grind))).const_mul _).fun_mul h1).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arcsin (c * t)) n / (a + b * I.fn Op1.arcsin (c * t)) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbar5 hbas5 hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsin (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn Op1.arcsin (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z3 = z2 at *
  have hbe_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbe0
  field_simp
  subst hz2
  grind

theorem rule13_fractional_real : rule13.HoldsF .real :=
  rubi513r9_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real OrdCalc.real

theorem rule13_fractional_complex : rule13.HoldsF .complex :=
  rubi513r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex OrdCalc.complex

/-- 5.1.3 #10: lowering `n` by 1. -/
theorem rubi513r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule14.conditions
      rule14.body rule14.result
      rule14.integrals := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hban := ic.arcsin_mul_near (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hba.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbar5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbar52 := ic.root_sq _ hbar5.self_of_nhds
  have hbas5u0 := ic.radicand_ne hbar5.self_of_nhds (K.ne_of_closed_neg_one hbas5.self_of_nhds)
  have hbas50 := K.ne_of_closed_neg_one hbas5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccos (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_of_closed_neg_one hbas5
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_of_closed_neg_one hbas5
    exact Or.inl (by grind)
  have hdi3 : ∀ᶠ x in 𝓝 t, ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_of_closed_neg_one hbas5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arccos (c * v)) hbb.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arccos_at (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas50 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbd0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind))).fun_add ((((chain (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbar5.self_of_nhds hbas5u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_mul ((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbc.self_of_nhds hbd0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv (by grind))).const_mul _).fun_mul h1)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arccos (c * t)) n / (a + b * I.fn Op1.arccos (c * t)) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbar5 hbas5 hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn Op1.arccos (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z3 = z2 at *
  have hbe_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbe0
  field_simp
  subst hz2
  grind

theorem rule14_fractional_real : rule14.HoldsF .real :=
  rubi513r10_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real OrdCalc.real

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  rubi513r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.3 #3: closed form. -/
theorem rubi513r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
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
  have hban := ic.arcsin_mul_near (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hba (fun x => by ring)
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbdu0 := ic.radicand_ne hbc.self_of_nhds (K.ne_of_closed_neg_one hbd.self_of_nhds)
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne hbar4.self_of_nhds (K.ne_of_closed_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_of_closed_neg_one hbas4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsin (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((((chain (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbar4.self_of_nhds hbas4u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_mul
    ((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbdu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbd0)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsin (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsin_at (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas40 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsin (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arcsin (c * t)) n * (a + b * I.fn Op1.arcsin (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbar4 hbas4 hd1 hp1
  generalize P.pow (a + b * I.fn Op1.arcsin (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsin (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn Op1.arcsin (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz2 : a + b * z3 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi513r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  rubi513r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 5.1.3 #4: closed form. -/
theorem rubi513r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivHoldsUnderF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body rule6_nondegenerate.result := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hban := ic.arcsin_mul_near (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hba.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbdu0 := ic.radicand_ne hbc.self_of_nhds (K.ne_of_closed_neg_one hbd.self_of_nhds)
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne hbar4.self_of_nhds (K.ne_of_closed_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_of_closed_neg_one hbas4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccos (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((((chain (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbar4.self_of_nhds hbas4u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_mul
    ((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbdu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbd0)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccos (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arccos_at (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas40 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).fun_neg).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccos (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arccos (c * t)) n * (a + b * I.fn Op1.arccos (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbar4 hbas4 hd1 hp1
  generalize P.pow (a + b * I.fn Op1.arccos (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn Op1.arccos (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz2 : a + b * z3 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi513r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi513r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 5.1.3 #9: splitting into two integrals. -/
theorem asinRootParts_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule9.conditions
      rule9.body rule9.result
      rule9.integrals := by
  intro env hcs t hF
  simp [rule9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.arcsin_mul_near (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsin (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_of_closed_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hba2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((hasDerivAt_id' t).fun_mul (chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsin (c * v))
    hbc.self_of_nhds (((chain (f := fun v => c * v) (ic.arcsin_at (r := 1 + (-(c ^ 2 * t ^ 2)))
    hbb.self_of_nhds hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (((((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((chain (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbbr3.self_of_nhds hbbs3u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_inv hbbs30)).const_mul _).fun_mul h1).fun_neg)).fun_add
    ((((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hba.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((chain (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_inv
    hbbs30)).const_mul _).fun_mul h2)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arcsin (c * t)) n / (a + b * I.fn Op1.arcsin (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbr3 hbbs3 hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsin (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn Op1.arcsin (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z3 = z3 at *
  field_simp
  subst hz3
  grind

theorem rule9_fractional_real : rule9.HoldsF .real :=
  asinRootParts_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  asinRootParts_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 5.1.3 #10: splitting into two integrals. -/
theorem acosRootParts_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule10.conditions
      rule10.body rule10.result
      rule10.integrals := by
  intro env hcs t hF
  simp [rule10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.arcsin_mul_near (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccos (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_of_closed_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hba2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((hasDerivAt_id' t).fun_mul (chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccos (c * v))
    hbc.self_of_nhds (((chain (f := fun v => c * v) (ic.arccos_at (r := 1 + (-(c ^ 2 * t ^ 2)))
    hbb.self_of_nhds hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((chain (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbbr3.self_of_nhds hbbs3u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_inv hbbs30)).const_mul _).fun_mul h1)).fun_add
    ((((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hba.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((chain (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_inv
    hbbs30)).const_mul _).fun_mul h2)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arccos (c * t)) n / (a + b * I.fn Op1.arccos (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbr3 hbbs3 hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn Op1.arccos (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z3 = z3 at *
  field_simp
  subst hz3
  grind

theorem rule10_fractional_real : rule10.HoldsF .real :=
  acosRootParts_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule10_fractional_complex : rule10.HoldsF .complex :=
  acosRootParts_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.3 #19: rewriting as another integral. -/
theorem rubi513r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule27.conditions
      rule27.body rule27.result
      rule27.integrals := by
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, -, -⟩ := hcs
  have hbbn := ic.arcsin_mul_near (r := fun x => 1 + (-(c * x) ^ 2)) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn Op1.arcsin (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.fn Op1.arcsin (c * t) = z2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rule27_fractional_real : rule27.HoldsF .real :=
  rubi513r19_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule27_fractional_complex : rule27.HoldsF .complex :=
  rubi513r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.3 #20: rewriting as another integral. -/
theorem rubi513r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule28.conditions
      rule28.body rule28.result
      rule28.integrals := by
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, -, -⟩ := hcs
  have hbbn := ic.arcsin_mul_near (r := fun x => 1 + (-(c * x) ^ 2))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn Op1.arccos (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.fn Op1.arccos (c * t) = z2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rule28_fractional_real : rule28.HoldsF .real :=
  rubi513r20_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule28_fractional_complex : rule28.HoldsF .complex :=
  rubi513r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.3 #21: rewriting as the same integral. -/
theorem rubi513r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule29.conditions
      rule29.body rule29.result
      rule29.integrals := by
  intro env _ t hF
  simp [rule29, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule29_fractional_real : rule29.HoldsF .real :=
  rubi513r21_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule29_fractional_complex : rule29.HoldsF .complex :=
  rubi513r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule23_fractional_real : CRule.HoldsF rule23 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hb : env "b" ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 6)
      rfl))
    have hc : env "c" ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i := 7)
      rfl))
    have hd : env "d" ≠ 0 := value_ne_zero (e := .var "d") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have hq : env "c" ^ 2 * env "d" + env "e" = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    refine ⟨(env "b" * env "c")⁻¹ * env "d" ^ env "p", fun v => env "a" + env "b" * Real.arcsin (env
      "c" * v), fun v hF => ?_⟩
    dsimp only [rule23] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨k₁, -, k₂⟩ := hF₀
    have w₁ := RealRule.above hc (hF.mono fun w h => h.2.1.1)
    have w₂ := RealRule.below hc (hF.mono fun w h => h.2.1.2)
    have hu : 0 < 1 - (env "c" * v) ^ 2 := by nlinarith
    have e : 1 + -1 * env "c" ^ 2 * v ^ 2 = 1 - (env "c" * v) ^ 2 := by ring
    have e₁ : env "d" + env "e" * v ^ 2 = env "d" * (1 - (env "c" * v) ^ 2) := by
      rw [show env "e" = -(env "c" ^ 2 * env "d") by linarith]
      ring
    have e₂ : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * Real.arcsin (env "c" * v)) * (env
      "b")⁻¹ = Real.arcsin (env "c" * v) := by
      field_simp
      ring
    rw [e₁] at k₁
    have hp : (∃ k : ℤ, env "p" = k) ∨ 0 < env "d" :=
      k₁.symm.imp (fun h => h.2) fun h => (mul_pos_iff_of_pos_right hu).1 h
    rw [e₁, e₂, RealRule.mul_base hp hu, Real.cos_arcsin, RealRule.sqrt_rpow hu]
    have s := Real.sqrt_pos.2 hu
    have q := Real.rpow_pos_of_pos hu (env "p")
    have r := RealRule.rpow_ne hp hd
    refine ⟨⟨w₁.le, w₂.le⟩, fun E hE hx => ?_, ⟨k₂, ⟨hb, hb⟩, .inl s⟩, _,
      (((Real.hasStrictDerivAt_arcsin w₁.ne' w₂.ne).comp v ((hasStrictDerivAt_id v).const_mul
        (env "c"))).const_mul (env "b")).const_add (env "a"), ?_, ?_⟩
    · rw [hx, hE "b" (by decide) (by decide), hE "c" (by decide) (by decide), hE "d" (by decide) (by
      decide), hE "e" (by decide) (by decide), hE "p" (by decide) (by decide), e, e₁,
      RealRule.mul_base hp hu]
      exact ⟨⟨mul_ne_zero hb hc, k₁, .inl hu, q.ne'⟩, by
        generalize (1 - (env "c" * v) ^ 2) ^ env "p" = Q at q ⊢
        field_simp⟩
    · simp [hb, hc, s.ne']
    · generalize (1 - (env "c" * v) ^ 2) ^ env "p" = Q at q ⊢
      generalize √(1 - (env "c" * v) ^ 2) = S at s ⊢
      generalize (env "a" + env "b" * Real.arcsin (env "c" * v)) ^ env "n" = T
      field_simp

theorem rule24_fractional_real : CRule.HoldsF rule24 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hb : env "b" ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 6)
      rfl))
    have hc : env "c" ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i := 7)
      rfl))
    have hd : env "d" ≠ 0 := value_ne_zero (e := .var "d") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have hq : env "c" ^ 2 * env "d" + env "e" = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    refine ⟨-(env "b" * env "c")⁻¹ * env "d" ^ env "p", fun v => env "a" + env "b" * Real.arccos
      (env "c" * v), fun v hF => ?_⟩
    dsimp only [rule24] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨k₁, -, k₂⟩ := hF₀
    have w₁ := RealRule.above hc (hF.mono fun w h => h.2.1.1)
    have w₂ := RealRule.below hc (hF.mono fun w h => h.2.1.2)
    have hu : 0 < 1 - (env "c" * v) ^ 2 := by nlinarith
    have e : 1 + -1 * env "c" ^ 2 * v ^ 2 = 1 - (env "c" * v) ^ 2 := by ring
    have e₁ : env "d" + env "e" * v ^ 2 = env "d" * (1 - (env "c" * v) ^ 2) := by
      rw [show env "e" = -(env "c" ^ 2 * env "d") by linarith]
      ring
    have e₂ : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * Real.arccos (env "c" * v)) * (env
      "b")⁻¹ = Real.arccos (env "c" * v) := by
      field_simp
      ring
    rw [e₁] at k₁
    have hp : (∃ k : ℤ, env "p" = k) ∨ 0 < env "d" :=
      k₁.symm.imp (fun h => h.2) fun h => (mul_pos_iff_of_pos_right hu).1 h
    rw [e₁, e₂, RealRule.mul_base hp hu, Real.sin_arccos, RealRule.sqrt_rpow hu]
    have s := Real.sqrt_pos.2 hu
    have q := Real.rpow_pos_of_pos hu (env "p")
    have r := RealRule.rpow_ne hp hd
    refine ⟨⟨w₁.le, w₂.le⟩, fun E hE hx => ?_, ⟨k₂, ⟨hb, hb⟩, .inl s⟩, _,
      (((Real.hasStrictDerivAt_arccos w₁.ne' w₂.ne).comp v ((hasStrictDerivAt_id v).const_mul
        (env "c"))).const_mul (env "b")).const_add (env "a"), ?_, ?_⟩
    · rw [hx, hE "b" (by decide) (by decide), hE "c" (by decide) (by decide), hE "d" (by decide) (by
      decide), hE "e" (by decide) (by decide), hE "p" (by decide) (by decide), e, e₁,
      RealRule.mul_base hp hu]
      exact ⟨⟨mul_ne_zero hb hc, k₁, .inl hu, q.ne'⟩, by
        generalize (1 - (env "c" * v) ^ 2) ^ env "p" = Q at q ⊢
        field_simp⟩
    · simp [hb, hc, s.ne']
    · generalize (1 - (env "c" * v) ^ 2) ^ env "p" = Q at q ⊢
      generalize √(1 - (env "c" * v) ^ 2) = S at s ⊢
      generalize (env "a" + env "b" * Real.arccos (env "c" * v)) ^ env "n" = T
      field_simp

end

end OSR.Rubi.S5_1_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S5_1_3.rule17_real : OSR.Rubi.S5_1_3.rule17.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_1_3.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.var "d")) (.int 0))]
    (by simp [OSR.Rubi.S5_1_3.rule17, OSR.Rubi.S5_1_3.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule17])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule17])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule17])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_1_3.rule17_nondegenerate_real

theorem OSR.Rubi.S5_1_3.rule18_real : OSR.Rubi.S5_1_3.rule18.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_1_3.rule18_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.var "d")) (.int 0))]
    (by simp [OSR.Rubi.S5_1_3.rule18, OSR.Rubi.S5_1_3.rule18_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule18])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule18])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule18])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_1_3.rule18_nondegenerate_real

theorem OSR.Rubi.S5_1_3.rule5_fractional_complex : OSR.Rubi.S5_1_3.rule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S5_1_3.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S5_1_3.rule5, OSR.Rubi.S5_1_3.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule5])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S5_1_3.rule5])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule5])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule5])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule5])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S5_1_3.rule5_nondegenerate_fractional_complex

theorem OSR.Rubi.S5_1_3.rule5_fractional_real : OSR.Rubi.S5_1_3.rule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S5_1_3.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S5_1_3.rule5, OSR.Rubi.S5_1_3.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule5])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S5_1_3.rule5])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule5])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule5])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule5])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_1_3.rule5_nondegenerate_fractional_real

theorem OSR.Rubi.S5_1_3.rule5_real : OSR.Rubi.S5_1_3.rule5.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_1_3.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S5_1_3.rule5, OSR.Rubi.S5_1_3.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule5])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S5_1_3.rule5])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule5])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule5])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule5])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_1_3.rule5_nondegenerate_real

theorem OSR.Rubi.S5_1_3.rule6_fractional_complex : OSR.Rubi.S5_1_3.rule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S5_1_3.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S5_1_3.rule6, OSR.Rubi.S5_1_3.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule6])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S5_1_3.rule6])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule6])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule6])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S5_1_3.rule6_nondegenerate_fractional_complex

theorem OSR.Rubi.S5_1_3.rule6_fractional_real : OSR.Rubi.S5_1_3.rule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S5_1_3.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S5_1_3.rule6, OSR.Rubi.S5_1_3.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule6])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S5_1_3.rule6])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule6])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule6])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_1_3.rule6_nondegenerate_fractional_real

theorem OSR.Rubi.S5_1_3.rule6_real : OSR.Rubi.S5_1_3.rule6.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_1_3.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S5_1_3.rule6, OSR.Rubi.S5_1_3.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule6])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S5_1_3.rule6])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule6])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule6])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S5_1_3.rule6])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_1_3.rule6_nondegenerate_real

namespace OSR.Rubi.S5_1_3
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule11_fractional_real : rule11.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule11.conditions
    rule11.body rule11.result rule11.integrals
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arcsin_eq] at *
  obtain ⟨hq, -, hp1, hd, -, -, -⟩ := hcs
  obtain ⟨hW, hS, hUn⟩ := hF
  change 0 < p at hp1
  have hI : ∀ᶠ x in 𝓝 t, -1 < c * x ∧ c * x < 1 :=
    hS.eventually_nhds.mono fun x h => arcsin_mem_of_near h
  have hr : ∀ᶠ x in 𝓝 t, 0 < 1 + -1 * c ^ 2 * x ^ 2 :=
    hI.mono fun x hx => by nlinarith [hx.1, hx.2]
  have hU : HasDerivAt (fun x => a + b * Real.arcsin (c * x))
      (1 * b * c * (√(1 + -1 * c ^ 2 * t ^ 2))⁻¹) t := by
    refine (((hasDerivAt_arcsin_mul hI.self_of_nhds).const_mul b).const_add a).congr_deriv ?_
    rw [show 1 + -(c ^ 2 * t ^ 2) = 1 + -1 * c ^ 2 * t ^ 2 by ring]
    ring
  have he : e = -1 * c ^ 2 * d := by linear_combination hq
  have eW : ∀ x : ℝ, d + e * x ^ 2 = d * (1 + -1 * c ^ 2 * x ^ 2) := fun x => by rw [he]; ring
  have hp : 0 < d ∨ ∃ k : ℤ, p = k := hW.self_of_nhds.imp
    (fun h => (mul_pos_iff_of_pos_right hr.self_of_nhds).1 (eW t ▸ h)) fun h => h.2
  have hU0 : a + b * Real.arcsin (c * t) ≠ 0 := hUn.self_of_nhds.elim (fun h => h.ne') (·.1)
  have main := fun Φ₁ Φ₂ => weighted_power_down (Φ₁ := Φ₁) (Φ₂ := Φ₂) (σ := -1) (s := 1)
    (b := b) (n := n) he hr hd hp (fun h => by linarith) hU hU0
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first
      | exact hS
      | exact hW
      | exact hUn
      | exact hW.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hW.mono fun x h => powDefined_shift 1 h (by push_cast; ring1)
      | exact hUn.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hr.mono fun x h => .inl (by linarith)
      | exact hr.mono fun x h => .inl (Real.rpow_pos_of_pos (by linarith) _).ne'
      | exact Or.inl fun h => by linarith
      | exact Or.inl ⟨hd, fun h => by linarith⟩
      | (tauto)
  · repeat' apply And.intro
    all_goals first
      | exact hS
      | exact hW
      | exact hUn
      | exact hW.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hW.mono fun x h => powDefined_shift 1 h (by push_cast; ring1)
      | exact hUn.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hr.mono fun x h => .inl (by linarith)
      | exact hr.mono fun x h => .inl (Real.rpow_pos_of_pos (by linarith) _).ne'
      | exact Or.inl fun h => by linarith
      | exact Or.inl ⟨hd, fun h => by linarith⟩
      | (tauto)
  · refine (main (Φ "I1") (Φ "I2") ?_ ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · convert i1 using 1
      all_goals ring_nf
    · convert i2 using 1
      all_goals ring_nf
    · ring_nf

end
end OSR.Rubi.S5_1_3

namespace OSR.Rubi.S5_1_3
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule12_fractional_real : rule12.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule12.conditions
    rule12.body rule12.result rule12.integrals
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arccos_eq] at *
  obtain ⟨hq, -, hp1, hd, -, -, -⟩ := hcs
  obtain ⟨hW, hS, hUn⟩ := hF
  change 0 < p at hp1
  have hI : ∀ᶠ x in 𝓝 t, -1 < c * x ∧ c * x < 1 :=
    hS.eventually_nhds.mono fun x h => arcsin_mem_of_near h
  have hr : ∀ᶠ x in 𝓝 t, 0 < 1 + -1 * c ^ 2 * x ^ 2 :=
    hI.mono fun x hx => by nlinarith [hx.1, hx.2]
  have hU : HasDerivAt (fun x => a + b * Real.arccos (c * x))
      (-1 * b * c * (√(1 + -1 * c ^ 2 * t ^ 2))⁻¹) t := by
    refine (((hasDerivAt_arccos_mul hI.self_of_nhds).const_mul b).const_add a).congr_deriv ?_
    rw [show 1 + -(c ^ 2 * t ^ 2) = 1 + -1 * c ^ 2 * t ^ 2 by ring]
    ring
  have he : e = -1 * c ^ 2 * d := by linear_combination hq
  have eW : ∀ x : ℝ, d + e * x ^ 2 = d * (1 + -1 * c ^ 2 * x ^ 2) := fun x => by rw [he]; ring
  have hp : 0 < d ∨ ∃ k : ℤ, p = k := hW.self_of_nhds.imp
    (fun h => (mul_pos_iff_of_pos_right hr.self_of_nhds).1 (eW t ▸ h)) fun h => h.2
  have hU0 : a + b * Real.arccos (c * t) ≠ 0 := hUn.self_of_nhds.elim (fun h => h.ne') (·.1)
  have main := fun Φ₁ Φ₂ => weighted_power_down (Φ₁ := Φ₁) (Φ₂ := Φ₂) (σ := -1) (s := -1)
    (b := b) (n := n) he hr hd hp (fun h => by linarith) hU hU0
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first
      | exact hS
      | exact hW
      | exact hUn
      | exact hW.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hW.mono fun x h => powDefined_shift 1 h (by push_cast; ring1)
      | exact hUn.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hr.mono fun x h => .inl (by linarith)
      | exact hr.mono fun x h => .inl (Real.rpow_pos_of_pos (by linarith) _).ne'
      | exact Or.inl fun h => by linarith
      | exact Or.inl ⟨hd, fun h => by linarith⟩
      | (tauto)
  · repeat' apply And.intro
    all_goals first
      | exact hS
      | exact hW
      | exact hUn
      | exact hW.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hW.mono fun x h => powDefined_shift 1 h (by push_cast; ring1)
      | exact hUn.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hr.mono fun x h => .inl (by linarith)
      | exact hr.mono fun x h => .inl (Real.rpow_pos_of_pos (by linarith) _).ne'
      | exact Or.inl fun h => by linarith
      | exact Or.inl ⟨hd, fun h => by linarith⟩
      | (tauto)
  · refine (main (Φ "I1") (Φ "I2") ?_ ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · convert i1 using 1
      all_goals ring_nf
    · convert i2 using 1
      all_goals ring_nf
    · ring_nf

end
end OSR.Rubi.S5_1_3

namespace OSR.Rubi.S5_1_3
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule15_fractional_real : rule15.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule15.conditions
    rule15.body rule15.result rule15.integrals
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arcsin_eq] at *
  obtain ⟨hq, -, hp1, -, hd, -, -, -⟩ := hcs
  obtain ⟨hW, hS, hUn⟩ := hF
  change p < -1 at hp1
  have hI : ∀ᶠ x in 𝓝 t, -1 < c * x ∧ c * x < 1 :=
    hS.eventually_nhds.mono fun x h => arcsin_mem_of_near h
  have hr : ∀ᶠ x in 𝓝 t, 0 < 1 + -1 * c ^ 2 * x ^ 2 :=
    hI.mono fun x hx => by nlinarith [hx.1, hx.2]
  have hU : HasDerivAt (fun x => a + b * Real.arcsin (c * x))
      (1 * b * c * (√(1 + -1 * c ^ 2 * t ^ 2))⁻¹) t := by
    refine (((hasDerivAt_arcsin_mul hI.self_of_nhds).const_mul b).const_add a).congr_deriv ?_
    rw [show 1 + -(c ^ 2 * t ^ 2) = 1 + -1 * c ^ 2 * t ^ 2 by ring]
    ring
  have he : e = -1 * c ^ 2 * d := by linear_combination hq
  have eW : ∀ x : ℝ, d + e * x ^ 2 = d * (1 + -1 * c ^ 2 * x ^ 2) := fun x => by rw [he]; ring
  have hp : 0 < d ∨ ∃ k : ℤ, p = k := hW.self_of_nhds.imp
    (fun h => (mul_pos_iff_of_pos_right hr.self_of_nhds).1 (eW t ▸ h)) fun h => h.2
  have hU0 : a + b * Real.arcsin (c * t) ≠ 0 := hUn.self_of_nhds.elim (fun h => h.ne') (·.1)
  have main := fun Φ₁ Φ₂ => weighted_power_up (Φ₁ := Φ₁) (Φ₂ := Φ₂) (σ := -1) (s := 1)
    (b := b) (n := n) he hr hd hp (fun h => by linarith) hU hU0
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first
      | exact hS
      | exact hW
      | exact hUn
      | exact hW.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hW.mono fun x h => powDefined_shift 1 h (by push_cast; ring1)
      | exact hUn.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hr.mono fun x h => .inl (by linarith)
      | exact hr.mono fun x h => .inl (Real.rpow_pos_of_pos (by linarith) _).ne'
      | exact Or.inl fun h => by linarith
      | exact Or.inl ⟨hd, fun h => by linarith⟩
      | (tauto)
  · repeat' apply And.intro
    all_goals first
      | exact hS
      | exact hW
      | exact hUn
      | exact hW.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hW.mono fun x h => powDefined_shift 1 h (by push_cast; ring1)
      | exact hUn.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hr.mono fun x h => .inl (by linarith)
      | exact hr.mono fun x h => .inl (Real.rpow_pos_of_pos (by linarith) _).ne'
      | exact Or.inl fun h => by linarith
      | exact Or.inl ⟨hd, fun h => by linarith⟩
      | (tauto)
  · refine (main (Φ "I1") (Φ "I2") ?_ ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · convert i1 using 1
      all_goals ring_nf
    · convert i2 using 1
      all_goals ring_nf
    · ring_nf

end
end OSR.Rubi.S5_1_3

namespace OSR.Rubi.S5_1_3
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule16_fractional_real : rule16.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule16.conditions
    rule16.body rule16.result rule16.integrals
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arccos_eq] at *
  obtain ⟨hq, -, hp1, -, hd, -, -, -⟩ := hcs
  obtain ⟨hW, hS, hUn⟩ := hF
  change p < -1 at hp1
  have hI : ∀ᶠ x in 𝓝 t, -1 < c * x ∧ c * x < 1 :=
    hS.eventually_nhds.mono fun x h => arcsin_mem_of_near h
  have hr : ∀ᶠ x in 𝓝 t, 0 < 1 + -1 * c ^ 2 * x ^ 2 :=
    hI.mono fun x hx => by nlinarith [hx.1, hx.2]
  have hU : HasDerivAt (fun x => a + b * Real.arccos (c * x))
      (-1 * b * c * (√(1 + -1 * c ^ 2 * t ^ 2))⁻¹) t := by
    refine (((hasDerivAt_arccos_mul hI.self_of_nhds).const_mul b).const_add a).congr_deriv ?_
    rw [show 1 + -(c ^ 2 * t ^ 2) = 1 + -1 * c ^ 2 * t ^ 2 by ring]
    ring
  have he : e = -1 * c ^ 2 * d := by linear_combination hq
  have eW : ∀ x : ℝ, d + e * x ^ 2 = d * (1 + -1 * c ^ 2 * x ^ 2) := fun x => by rw [he]; ring
  have hp : 0 < d ∨ ∃ k : ℤ, p = k := hW.self_of_nhds.imp
    (fun h => (mul_pos_iff_of_pos_right hr.self_of_nhds).1 (eW t ▸ h)) fun h => h.2
  have hU0 : a + b * Real.arccos (c * t) ≠ 0 := hUn.self_of_nhds.elim (fun h => h.ne') (·.1)
  have main := fun Φ₁ Φ₂ => weighted_power_up (Φ₁ := Φ₁) (Φ₂ := Φ₂) (σ := -1) (s := -1)
    (b := b) (n := n) he hr hd hp (fun h => by linarith) hU hU0
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first
      | exact hS
      | exact hW
      | exact hUn
      | exact hW.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hW.mono fun x h => powDefined_shift 1 h (by push_cast; ring1)
      | exact hUn.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hr.mono fun x h => .inl (by linarith)
      | exact hr.mono fun x h => .inl (Real.rpow_pos_of_pos (by linarith) _).ne'
      | exact Or.inl fun h => by linarith
      | exact Or.inl ⟨hd, fun h => by linarith⟩
      | (tauto)
  · repeat' apply And.intro
    all_goals first
      | exact hS
      | exact hW
      | exact hUn
      | exact hW.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hW.mono fun x h => powDefined_shift 1 h (by push_cast; ring1)
      | exact hUn.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hr.mono fun x h => .inl (by linarith)
      | exact hr.mono fun x h => .inl (Real.rpow_pos_of_pos (by linarith) _).ne'
      | exact Or.inl fun h => by linarith
      | exact Or.inl ⟨hd, fun h => by linarith⟩
      | (tauto)
  · refine (main (Φ "I1") (Φ "I2") ?_ ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · convert i1 using 1
      all_goals ring_nf
    · convert i2 using 1
      all_goals ring_nf
    · ring_nf

end
end OSR.Rubi.S5_1_3
