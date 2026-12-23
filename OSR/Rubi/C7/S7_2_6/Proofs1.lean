module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.ComplexArccosh
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7_2_6.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolicCosine
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2_6

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem coshFactor_holds (C : Calc I) : rule2_constant.HoldsIn I := by
  refine Toolkit.extract C rule2_constant.conditions Toolkit.Statements.linear (Toolkit.Statements.outer .arccosh "n" (Toolkit.Statements.linearParts_affine "c" "d"))
    (Toolkit.Statements.outer .arccosh "n" (.var "c")) (by decide) (by simp [Toolkit.Statements.linear, Toolkit.Statements.linearParts_affine, Defined, Ok, Expr.varList, imp_iff_not_or, or_comm]) ?_
  intro env hc t
  have hd := hc (.eq (.var "d") (.int 0)) (by simp [rule2_constant])
  norm_num [Cond.Holds, Defined, eval] at hd
  simp [Toolkit.Statements.outer, Toolkit.Statements.linearParts_affine, Defined, eval, hd]

theorem rule2_constant_real : rule2_constant.Holds .real :=
  coshFactor_holds Calc.real

theorem rule2_constant_complex : rule2_constant.Holds .complex :=
  coshFactor_holds Calc.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_2_6_r17 with non-degeneracy conditions (numerically checked) -/
def rule17_nondegenerate : CRule where
  id := "integration.rubi_7_2_6_r17_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .arccosh (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.var "n")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "p") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .tanh (.var "x"))))]
  substs := [("I1", (.app1 .arccosh (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))))]
  independent := ["a", "p", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19321
  description := "RUBI 7.2.6 #17"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:17" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#17"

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

set_option maxHeartbeats 280000 in
theorem rule17_nondegenerate_real : rule17_nondegenerate.Holds .real := by
  apply FinalInverse.localScaleSubst rule17_nondegenerate.body (rule17_nondegenerate.integrals[0]!).2 (rule17_nondegenerate.substs[0]!).2 (FinalInverse.scale rule17_nondegenerate.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rule17_nondegenerate, Defined,eval,Interp.real,hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rule17_nondegenerate, Defined,eval,Interp.real,hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g1 := hcs _ (show rule17_nondegenerate.conditions[1]! ∈ _ by simp [rule17_nondegenerate,rule17_nondegenerate])
  ruleSimp [rule17_nondegenerate,Cond.Holds,Defined,eval,Interp.real,ep,en] at g1
  have g2 := hcs _ (show rule17_nondegenerate.conditions[2]! ∈ _ by simp [rule17_nondegenerate,rule17_nondegenerate])
  ruleSimp [rule17_nondegenerate,Cond.Holds,Defined,eval,Interp.real,ep,en] at g2
  have np : (kp:ℝ) ≠ 0 := by exact_mod_cast g2
  have pn : 0<kn := by exact_mod_cast g1
  have dom := hF.self_of_nhds
  ruleSimp [rule17_nondegenerate, FinalInverse.scale,Defined,eval,Interp.real, ep,en] at dom
  have tz : t ≠0 := by tauto
  have az : env "a" ≠0 := by intro hz; simp [hz] at dom; linarith only [dom.1.1.2]
  have vv := mul_ne_zero az (zpow_ne_zero kp tz)
  have hu := (hasDerivAt_zpow kp t (Or.inl tz)).const_mul (env "a")
  have nn := mul_ne_zero az (mul_ne_zero np (zpow_ne_zero (kp-1) tz))
  have lo := Toolkit.strictLower hu nn (u:=1) (by
    filter_upwards [hF] with w hw
    ruleSimp [rule17_nondegenerate, FinalInverse.scale,Defined,eval,Interp.real, ep,en] at hw
    tauto)
  have pos : 0 < (env "a"*t^kp)^2-1 := by nlinarith only [mul_pos (sub_pos.mpr lo) (show 0<(env "a"*t^kp)+1 by linarith only [lo])]
  have hangle := (Real.hasDerivAt_arcosh lo).comp t hu
  have rn := (Real.sqrt_pos.2 pos).ne'
  have gf (w:ℝ) : eval Interp.real (Function.update env "x" w) (rule17_nondegenerate.substs[0]!).2 = Real.arcosh (env "a"*w^kp) := by
    ruleSimp [rule17_nondegenerate,eval,Interp.real,ep]
  refine ⟨((kp:ℝ)⁻¹),((Real.sqrt ((env "a"*t^kp)^2-1))⁻¹)*(env "a"*((kp:ℝ)*t^(kp-1))),?_,?_,?_,?_⟩
  · filter_upwards [hF] with w hw
    ruleSimp [rule17_nondegenerate, FinalInverse.scale,Defined,eval,Interp.real, ep,en] at hw ⊢
    tauto
  · rw [gf]
    apply Eventually.of_forall
    intro w
    ruleSimp [rule17_nondegenerate, FinalInverse.scale,Defined,eval,Interp.real, ep,en]
    omega
  · simp only [gf]
    exact hangle.congr_deriv (by ring)
  · ruleSimp [rule17_nondegenerate, FinalInverse.scale,Defined,eval,Interp.real, ep,en, Real.tanh_eq_sinh_div_cosh, Real.sinh_arcosh lo.le, Real.cosh_arcosh lo.le]
    generalize Real.arcosh (env "a"*t^kp)^kn=B
    generalize Real.sqrt ((env "a"*t^kp)^2-1)=R at rn ⊢
    rw [predPower (x:=t) (k:=kp) (fun _ => tz)]
    have nz := zpow_ne_zero (kp-1) tz
    field_simp [np,tz,az,nz,rn]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_2_6_r1 with non-degeneracy conditions (numerically checked) -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_7_2_6_r1_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.var "x")))) (.var "n")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19063
  description := "RUBI 7.2.6 #1"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:1" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#1"

/-- integration.rubi_7_2_6_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_7_2_6_r2_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19707
  description := "RUBI 7.2.6 #2"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:2" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#2"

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule1_nondegenerate.conditions
    rule1_nondegenerate.body rule1_nondegenerate.result rule1_nondegenerate.integrals
    rule1_nondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkp : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule1_nondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arcosh (env "c" + env "d" * w) ≠ 0) ∧
        1 ≤ env "c" + env "d" * w := by
    intro w h
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkp] at h
    tauto
  have h0 := (hD t hF.self_of_nhds).1
  have hu0 := Toolkit.one_lt_linear_of_eventually_one_le hne (hF.mono fun w hw => (hD w hw).2)
  have hcA : ContinuousAt (fun u : ℝ => env "a" + env "b" * Real.arcosh u)
      (env "c" + env "d" * t) :=
    continuousAt_const.add (continuousAt_const.mul (Real.hasDerivAt_arcosh hu0).continuousAt)
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      (k < 0 → env "a" + env "b" * Real.arcosh u ≠ 0) ∧ 1 ≤ u := by
    by_cases hk : k < 0
    · filter_upwards [hcA.tendsto.eventually (eventually_ne_nhds (h0 hk)),
        Ioi_mem_nhds hu0] with u hu hu1
      exact ⟨fun _ => hu, le_of_lt hu1⟩
    · filter_upwards [Ioi_mem_nhds hu0] with u hu1
      exact ⟨fun h => absurd h hk, le_of_lt hu1⟩
  have hsub : substAt Interp.real env rule1_nondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rule1_nondegenerate, substAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rule1_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, Interp.real, hkp, hu.2]
      exact hu.1
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule1_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hne]
    · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.arcosh (env "c" + env "d" * t)) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.real, hkp]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule1_nondegenerate.integrals.map (·.1))
            rule1_nondegenerate.substs Φ "x" w) rule1_nondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rule1_nondegenerate, substEnv, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rule1_nondegenerate, eval, Interp.real, hkp]
      field_simp

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule2_nondegenerate.conditions
    rule2_nondegenerate.body rule2_nondegenerate.result rule2_nondegenerate.integrals
    rule2_nondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hlin : ∀ w, (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
      env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
    intro w
    field_simp
    ring
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule2_nondegenerate.body →
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
        (k < 0 → env "a" + env "b" * Real.arcosh (env "c" + env "d" * w) ≠ 0) ∧
        1 ≤ env "c" + env "d" * w := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
    tauto
  obtain ⟨hm0, hA0, -⟩ := hD t hF.self_of_nhds
  have hu0 := Toolkit.one_lt_linear_of_eventually_one_le hne (hF.mono fun w hw => (hD w hw).2.2)
  have hcA : ContinuousAt (fun u : ℝ => env "a" + env "b" * Real.arcosh u)
      (env "c" + env "d" * t) :=
    continuousAt_const.add (continuousAt_const.mul (Real.hasDerivAt_arcosh hu0).continuousAt)
  have hnA : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      k < 0 → env "a" + env "b" * Real.arcosh u ≠ 0 := by
    by_cases hk : k < 0
    · filter_upwards [hcA.tendsto.eventually (eventually_ne_nhds (hA0 hk))] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  have hcf : ContinuousAt (fun u : ℝ => (env "d" * env "e" + -(env "c" * env "f")) *
      (env "d")⁻¹ + env "f" * u * (env "d")⁻¹) (env "c" + env "d" * t) := by
    fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      (m < 0 → (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
        env "f" * u * (env "d")⁻¹ ≠ 0) ∧ (k < 0 → env "a" + env "b" * Real.arcosh u ≠ 0) ∧
        1 ≤ u := by
    by_cases hmn : m < 0
    · have hv : (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
          env "f" * (env "c" + env "d" * t) * (env "d")⁻¹ ≠ 0 := by
        rw [hlin]; exact hm0 hmn
      filter_upwards [hcf.tendsto.eventually (eventually_ne_nhds hv), hnA,
        Ioi_mem_nhds hu0] with u h0 hu hu1
      exact ⟨fun _ => h0, hu, le_of_lt hu1⟩
    · filter_upwards [hnA, Ioi_mem_nhds hu0] with u hu hu1
      exact ⟨fun h => absurd h hmn, hu, le_of_lt hu1⟩
  have hsub : substAt Interp.real env rule2_nondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rule2_nondegenerate, substAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rule2_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, hu.2.2]
      tauto
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule2_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hne]
    · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "e" + env "f" * t) ^ m *
            (env "a" + env "b" * Real.arcosh (env "c" + env "d" * t)) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, hlin]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule2_nondegenerate.integrals.map (·.1))
            rule2_nondegenerate.substs Φ "x" w) rule2_nondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rule2_nondegenerate, substEnv, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rule2_nondegenerate, eval, Interp.real, hkm, hkp]
      field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.6 #1: rewriting as another integral. -/
theorem rubi726r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivSubstHoldsF I P "x" rule1_nondegenerate.conditions
      rule1_nondegenerate.body rule1_nondegenerate.result
      rule1_nondegenerate.integrals rule1_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule1_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hban := chc.near ic hba (Or.inr (by tauto))
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + (c + d * x)) 2 := hban.1.mono fun _ h => h.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + (c + d * x)) 2 = 0 ∨ P.powDefined
    (I.root (-1 + (c + d * x)) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c + d * x)) 2 := hban.1.mono fun _ h => h.2
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c + d * x)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c + d * x)) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne hbar2.self_of_nhds (K.ne_of_closed_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_of_closed_neg_one hbas2.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne hbar4.self_of_nhds (K.ne_of_closed_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_of_closed_neg_one hbas4.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arccosh x :=
    chc.nhds _ hba.self_of_nhds hbas2u0
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arccosh x) n :=
    (((chain (f := fun x => x) (chc.arccosh _ hba.self_of_nhds hbas2u0)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hba hbb hbar2 hbas2 hbar4 hbas4 h1
  generalize P.pow (a + b * I.fn Op1.arccosh (c + d * t)) n = W1 at *
  generalize I.fn Op1.arccosh (c + d * t) = z1 at *
  generalize I.root (-1 + (c + d * t)) 2 = z2 at *
  generalize I.root (1 + (c + d * t)) 2 = z3 at *
  generalize hz2 : a + b * z1 = z2 at *
  field_simp

theorem rule1_nondegenerate_fractional_real : rule1_nondegenerate.HoldsF .real :=
  rubi726r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

theorem rule1_nondegenerate_fractional_complex : rule1_nondegenerate.HoldsF .complex :=
  rubi726r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.6 #2: rewriting as another integral. -/
theorem rubi726r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivSubstHoldsF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body rule2_nondegenerate.result
      rule2_nondegenerate.integrals rule2_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn1 := hcs
  have hbbn := chc.near ic hbb (Or.inr (by tauto))
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + (c + d * x)) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + (c + d * x)) 2 = 0 ∨ P.powDefined
    (I.root (-1 + (c + d * x)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c + d * x)) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c + d * x)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c + d * x)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arccosh x :=
    chc.nhds _ hbb.self_of_nhds hbbs3u0
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arccosh x) n :=
    (((chain (f := fun x => x) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 h1
  generalize P.pow (a + b * I.fn Op1.arccosh (c + d * t)) n = W1 at *
  generalize I.fn Op1.arccosh (c + d * t) = z1 at *
  generalize I.root (-1 + (c + d * t)) 2 = z2 at *
  generalize I.root (1 + (c + d * t)) 2 = z3 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  rubi726r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  rubi726r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.6 #2: rewriting as another integral. -/
theorem coshFactor_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule2_constant.conditions
      rule2_constant.body rule2_constant.result
      rule2_constant.integrals := by
  intro env hcs t hF
  simp [rule2_constant, Toolkit.Statements.outer, Toolkit.Statements.linear, Toolkit.Statements.linearParts_affine,
    CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.fn Op1.arccosh c) n = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.fn Op1.arccosh c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rule2_constant_fractional_real : rule2_constant.HoldsF .real :=
  coshFactor_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule2_constant_fractional_complex : rule2_constant.HoldsF .complex :=
  coshFactor_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule3_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule3.x rule3.conditions rule3.body rule3.result
      rule3.integrals rule3.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic K hb (by simp [DefinedF]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalF, show rule3.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .linear_self)))
    (.var rfl) (by decide))

theorem rule3_fractional_real : CRule.HoldsF rule3 .real :=
  rule3_substF PowerCalc.real PowerAlg.real

theorem rule3_fractional_complex : CRule.HoldsF rule3 .complex :=
  rule3_substF PowerCalc.complex PowerAlg.complex

theorem rule4_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule4.x rule4.conditions rule4.body rule4.result
      rule4.integrals rule4.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear K hb) (.var rfl) (by decide)) (.pow
    (.quadratic K hb (by simp [DefinedF]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalF, show rule4.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .linear_self)))
    (.var rfl) (by decide))

theorem rule4_fractional_real : CRule.HoldsF rule4 .real :=
  rule4_substF PowerCalc.real PowerAlg.real

theorem rule4_fractional_complex : CRule.HoldsF rule4 .complex :=
  rule4_substF PowerCalc.complex PowerAlg.complex

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule19_fractional_real : CRule.HoldsF rule19 .real :=
  antiderivSubstHoldsF_sign (by decide) fun env H₀ => by
    have hb : env "b" ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 0)
      rfl))
    refine ⟨√(env "b") / env "b", fun v => √(1 + env "b" * v ^ 2), fun v hF => ?_⟩
    dsimp only [rule19] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨⟨⟨-, h₂⟩, k⟩, h₃, h₄⟩ := hF₀
    have hU : 0 < 1 + env "b" * v ^ 2 := lt_of_le_of_ne h₃ fun h => h₄ (by rw [← h, Real.sqrt_zero])
    have hUv := Real.sq_sqrt hU.le
    have hy := Real.sqrt_pos.2 hU
    have hy₁ : √(1 + env "b" * v ^ 2) ≠ 1 := fun h => by
      rw [h, (Real.arcosh_eq_zero_iff le_rfl).2 rfl] at k
      simp at k
    have h₅ := lt_of_le_of_ne h₂ hy₁.symm
    have h₆ : 0 < -1 + √(1 + env "b" * v ^ 2) := by linarith
    have h₇ : 0 < 1 + √(1 + env "b" * v ^ 2) := by linarith
    have hw : 0 < env "b" * v ^ 2 := by nlinarith
    have hv : v ≠ 0 := by
      rintro rfl
      norm_num at hw
    have hb' : 0 < env "b" := (mul_pos_iff_of_pos_right (by positivity)).1 hw
    have e : √(-1 + √(1 + env "b" * v ^ 2)) * √(1 + √(1 + env "b" * v ^ 2)) = √(env "b") * |v| := by
      rw [← Real.sqrt_mul h₆.le, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hb'.le]
      congr 1
      linear_combination hUv
    have s := Real.sqrt_pos.2 hb'
    have hv' := abs_ne_zero.2 hv
    have hd := (((hasStrictDerivAt_pow 2 v).const_mul (env "b")).const_add 1).sqrt hU.ne'
    rw [e]
    refine ⟨hv, hU.le, fun E hE hx => ?_, ⟨⟨h₂, k⟩, ⟨h₆.le, h₇.le⟩, mul_ne_zero s.ne' hv'⟩, _, hd,
      ?_,
      ?_⟩
    · rw [hx, hE "b" (by decide) (by decide), e]
      exact ⟨⟨⟨⟨hU.le, h₆.le⟩, hU.le, h₇.le⟩, mul_ne_zero hb hv⟩, by ring⟩
    · simp [hb, hv, hy.ne']
    · generalize Real.arcosh √(1 + env "b" * v ^ 2) ^ env "n" = T
      generalize √(1 + env "b" * v ^ 2) = Y at *
      generalize √(env "b") = S at *
      field_simp
      norm_num
      ring

end

end OSR.Rubi.S7_2_6

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_2_6.rule1_fractional_real : OSR.Rubi.S7_2_6.rule1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_2_6.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_2_6.rule1, OSR.Rubi.S7_2_6.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S7_2_6.rule1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_2_6.rule1_real : OSR.Rubi.S7_2_6.rule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_2_6.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_2_6.rule1, OSR.Rubi.S7_2_6.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S7_2_6.rule1_nondegenerate_real

theorem OSR.Rubi.S7_2_6.rule17_real : OSR.Rubi.S7_2_6.rule17.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_2_6.rule17_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_2_6.rule17, OSR.Rubi.S7_2_6.rule17_nondegenerate]) (by simp)
    OSR.Rubi.S7_2_6.rule17_nondegenerate_real

theorem OSR.Rubi.S7_2_6.rule2_fractional_real : OSR.Rubi.S7_2_6.rule2.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_2_6.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_2_6.rule2, OSR.Rubi.S7_2_6.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S7_2_6.rule2_nondegenerate_fractional_real

theorem OSR.Rubi.S7_2_6.rule2_real : OSR.Rubi.S7_2_6.rule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_2_6.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_2_6.rule2, OSR.Rubi.S7_2_6.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S7_2_6.rule2_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_2_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule18_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => H7 (by linear_combination h)
  have ha1 : (a * c⁻¹ + b * P.pow x n * c⁻¹)⁻¹ = c * (a + b * P.pow x n)⁻¹ := by field_simp
  simp only [ha1]
  have hn2 : a * c⁻¹ + b * P.pow x n * c⁻¹ ≠ 0 := by
    rw [show a * c⁻¹ + b * P.pow x n * c⁻¹ = ((P.pow x n
        * b + a)) / (c) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (H2)
  exact ⟨⟨⟨⟨⟨H2, H6, H2⟩, hn2⟩, H8⟩, H9⟩, trivial⟩

theorem rule18_fractional_real : rule18.HoldsF .real := rule18_linear Laws.real

theorem rule18_fractional_complex : rule18.HoldsF .complex := rule18_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule7.conditions (away rule7.body rule7.excluded) rule7.result
        rule7.integrals := by
  refine L.reduction_near (derivative% rule7) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule7, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H5, H6⟩, H4⟩ := hF
  simp only [show (-1 + c + d * x ^ 2 : 𝕜) = -1 + (c + d * x ^ 2) from by ring]
  simp only [show (1 + c + d * x ^ 2 : 𝕜) = 1 + (c + d * x ^ 2) from by ring]
  have hp1 := L.shift (v := a + b * I.fn .arccosh (c + d * x ^ 2)) (e := n + -1
      * 1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b * I.fn .arccosh (c + d
      * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + -1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b
      * I.fn .arccosh (c + d * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccosh (c + d * x ^ 2)) (e := n + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * ((a + b
      * I.fn .arccosh (c + d * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccosh (c + d * x ^ 2)) (e := n + -1
      * 2) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * ((a + b * I.fn .arccosh (c + d
      * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : -1 + (c + d * x ^ 2) ≠ 0 := arccosh_sq hc (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.1) H3 H4 (by ring)
  have hn2 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : -1 + (c + d * x ^ 2) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : d * x * I.root (-1 + (c + d * x ^ 2)) 2 * I.root (1 + (c + d * x ^ 2)) 2 ≠ 0 := by
    rw [show d * x * I.root (-1 + (c + d * x ^ 2)) 2 * I.root (1 + (c + d * x ^ 2)) 2 = d * x
        * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (hc.root _ H5).2.1) ((hc.root _ H5).2.2)))) ((L.root_ne
        (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H5).1) hn4))
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨H5, H6⟩, ⟨H5, hp1.1⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2) (by ring))
      (hc.root _ H5).1), (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H5).2.1)⟩,
      hn5⟩, fun _ => FnDeriv.arccosh hc H5 hn1 rfl, fun _ => FnDeriv.arccosh hc H5 hn1 rfl,
      fun _ => hn1, fun _ => (hc.root _ H5).2.2⟩, ?_⟩
  have hs1 := L.root_sq (-1 + (c + d
      * x ^ 2)) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H5).1))
  refine eq_of_relation ((4 * P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * b ^ 2 * n
      * (n - 1)) / (I.root (-1 + (c + d * x ^ 2)) 2 ^ 2 * (a + I.fn .arccosh (c + d * x ^ 2)
      * b) ^ 2)) hs1 ?_
  have hs2 := L.root_sq (1 + (c + d
      * x ^ 2)) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H5).2.1))
  refine eq_of_relation ((4 * P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * b ^ 2 * n
      * (n - 1) * (c + d * x ^ 2 - 1)) / (I.root (1 + (c + d * x ^ 2)) 2 ^ 2
      * I.root (-1 + (c + d * x ^ 2)) 2 ^ 2 * (a + I.fn .arccosh (c + d * x ^ 2) * b) ^ 2)) hs2 ?_
  refine eq_of_relation ((4 * P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * b * n * (-(a * c
      * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2) - a * d * x ^ 2
      * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 - I.fn .arccosh (c + d
      * x ^ 2) * b * c * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d
      * x ^ 2)) 2 - I.fn .arccosh (c + d * x ^ 2) * b * d * x ^ 2 * I.root (1 + (c + d
      * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 + b * c ^ 2 * n - b * c ^ 2 + 2 * b * c * d
      * n * x ^ 2 - 2 * b * c * d * x ^ 2 + b * d ^ 2 * n * x ^ 4 - b * d ^ 2 * x ^ 4 - b
      * n + b)) / (I.root (1 + (c + d * x ^ 2)) 2 ^ 2 * I.root (-1 + (c + d * x ^ 2)) 2 ^ 2
      * (a + I.fn .arccosh (c + d * x ^ 2) * b) ^ 2 * (c + d * x ^ 2 - 1) * (c + d
      * x ^ 2 + 1))) hq1 ?_
  have hx1 : I.root (1 + (c + d
      * x ^ 2)) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H5).2.1) ((hc.root _ H5).2.2))
  have hx2 : I.root (-1 + (c + d
      * x ^ 2)) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H5).1) hn4)
  have hx3 : a + b * I.fn .arccosh (c + d * x ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx4 : 1 + (c + d * x ^ 2) ≠ 0 := (hc.root _ H5).2.2
  rw [show a + I.fn .arccosh (c + d * x ^ 2) * b = a + b * I.fn .arccosh (c + d * x ^ 2) by ring]
  rw [show c + d * x ^ 2 - 1 = -1 + (c + d * x ^ 2) by ring]
  rw [show c + d * x ^ 2 + 1 = 1 + (c + d * x ^ 2) by ring]
  generalize I.fn .arccosh (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (-1 + (c + d * x ^ 2)) 2 = X3 at *
  generalize I.root (1 + (c + d * x ^ 2)) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -1 + (c + d * x ^ 2) = D2 at *
  generalize eD3 : 1 + (c + d * x ^ 2) = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule7_v2fractional_real :
    CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule7_reduction (Laws.realWith E) (CoshCalc.realWith E)⟩⟩

theorem rule7_v2fractional_complex :
    CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule7_reduction (Laws.complexWith E) (CoshCalc.complexWith E)⟩⟩

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule16.conditions (away rule16.body rule16.excluded) rule16.result
        rule16.integrals := by
  refine L.reduction_near (derivative% rule16) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule16, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H6, H7⟩, H5⟩ := hF
  simp only [show (-1 + c + d * x ^ 2 : 𝕜) = -1 + (c + d * x ^ 2) from by ring]
  simp only [show (1 + c + d * x ^ 2 : 𝕜) = 1 + (c + d * x ^ 2) from by ring]
  have hp1 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + 2) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b
      * I.fn .arccosh (c + d * x ^ 2)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + 1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b
      * I.fn .arccosh (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + 2 + -1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b
      * I.fn .arccosh (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + 1 + -1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : n + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn3 : 4 * b ^ 2 * (n + 1) * (n + 2) ≠ 0 := by
    rw [show 4 * b ^ 2 * (n + 1) * (n + 2) = 4 * (n + 1) * (n + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ H2)
  have hn4 : -1 + (c + d * x ^ 2) ≠ 0 := arccosh_sq hc (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.1) H4 H5 (by ring)
  have hn5 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : -1 + (c + d * x ^ 2) ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : 2 * b * (n + 1) * x * I.root (-1 + (c + d * x ^ 2)) 2 * I.root (1 + (c + d
      * x ^ 2)) 2 ≠ 0 := by
    rw [show 2 * b * (n + 1) * x * I.root (-1 + (c + d * x ^ 2)) 2 * I.root (1 + (c + d
        * x ^ 2)) 2 = 2 * b * x * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d
        * x ^ 2)) 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H5))
        ((L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1)
        ((hc.root _ H6).2.2)))) ((L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
        (hc.root _ H6).1) hn7))) (hn1)
  refine ⟨⟨H6, hp1.1⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn3⟩, ⟨H6, hp2.1⟩,
      ⟨(Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).1),
      (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1)⟩, hn8⟩, hn3⟩,
      fun _ => FnDeriv.arccosh hc H6 hn4 rfl, fun _ => FnDeriv.arccosh hc H6 hn4 rfl, fun _ => hn4,
      fun _ => (hc.root _ H6).2.2⟩, ?_⟩
  have hs1 := L.root_sq (-1 + (c + d
      * x ^ 2)) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).1))
  refine eq_of_relation ((-P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n) / I.root (-1 + (c + d
      * x ^ 2)) 2 ^ 2) hs1 ?_
  have hs2 := L.root_sq (1 + (c + d
      * x ^ 2)) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1))
  refine eq_of_relation ((-(P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (c + d
      * x ^ 2 - 1))) / (I.root (1 + (c + d * x ^ 2)) 2 ^ 2 * I.root (-1 + (c + d
      * x ^ 2)) 2 ^ 2)) hs2 ?_
  refine eq_of_relation ((-(P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (-(a * c
      * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2) - a * d * x ^ 2
      * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 - I.fn .arccosh (c + d
      * x ^ 2) * b * c * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d
      * x ^ 2)) 2 - I.fn .arccosh (c + d * x ^ 2) * b * d * x ^ 2 * I.root (1 + (c + d
      * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 + b * c ^ 2 * n + b * c ^ 2 + 2 * b * c * d
      * n * x ^ 2 + 2 * b * c * d * x ^ 2 + b * d ^ 2 * n * x ^ 4 + b * d ^ 2 * x ^ 4 - b
      * n - b))) / (b * (n + 1) * I.root (1 + (c + d * x ^ 2)) 2 ^ 2 * I.root (-1 + (c + d
      * x ^ 2)) 2 ^ 2 * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1))) hq1 ?_
  have hx1 : I.root (1 + (c + d
      * x ^ 2)) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H6).2.1) ((hc.root _ H6).2.2))
  have hx2 : I.root (-1 + (c + d
      * x ^ 2)) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H6).1) hn7)
  have hn9 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn10 : n + 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx3 : 1 + (c + d * x ^ 2) ≠ 0 := (hc.root _ H6).2.2
  rw [show c + d * x ^ 2 - 1 = -1 + (c + d * x ^ 2) by ring]
  rw [show c + d * x ^ 2 + 1 = 1 + (c + d * x ^ 2) by ring]
  generalize I.fn .arccosh (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (-1 + (c + d * x ^ 2)) 2 = X3 at *
  generalize I.root (1 + (c + d * x ^ 2)) 2 = X4 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : n + 2 = D2 at *
  generalize eD3 : -1 + (c + d * x ^ 2) = D3 at *
  generalize eD4 : 1 + (c + d * x ^ 2) = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule16_v2fractional_real :
    CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads], fun E _ =>
    ⟨excludedIsolated_x _ _,
        rule16_reduction (Laws.realWith E) (OrderLaws.realWith E) (CoshCalc.realWith E)⟩⟩

theorem rule16_v2fractional_complex :
    CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads], fun E _ =>
    ⟨excludedIsolated_x _ _,
        rule16_reduction (Laws.complexWith E) (OrderLaws.complexWith E) (CoshCalc.complexWith E)⟩⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule17_fractional_real : CRule.HoldsF rule17 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hn : ∃ k : ℤ, (env "n") = k := RealRule.int (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
    have ha : (env "a") ≠ 0 := value_ne_zero (e := .var "a") (H₀ _ (List.mem_of_getElem? (i :=
        2) rfl))
    have hp : (env "p") ≠ 0 := value_ne_zero (e := .var "p") (H₀ _ (List.mem_of_getElem? (i :=
        3) rfl))
    refine ⟨((env "p"))⁻¹, fun v => Real.arcosh ((env "a") * v ^ (env "p")), fun v hF => ?_⟩
    dsimp only [rule17] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨⟨⟨k₁, k₂⟩, k₃⟩, hv⟩ := hF₀
    have h₀ : Real.arcosh ((env "a") * v ^ (env "p")) ≠ 0 := k₃.elim (fun h => h.ne') fun h => h.1
    have w₁ : 1 < (env "a") * v ^ (env "p") :=
      lt_of_le_of_ne k₂ fun h => h₀ ((Real.arcosh_eq_zero_iff k₂).2 h.symm)
    have hu : 0 < ((env "a") * v ^ (env "p")) ^ 2 - 1 := by nlinarith
    have s := Real.sqrt_pos.2 hu
    have hz : v ^ (env "p") ≠ 0 := right_ne_zero_of_mul (zero_lt_one.trans w₁).ne'
    have hd := (Real.hasStrictDerivAt_arcosh w₁).comp v
      ((Real.hasStrictDerivAt_rpow_const_of_ne hv (env "p")).const_mul (env "a"))
    refine ⟨⟨k₁, k₂⟩, fun E hE hx => ?_, ⟨k₃, trivial, trivial⟩, _, hd, ?_, ?_⟩
    · rw [hE "p" (by decide) (by decide)]
      exact ⟨hp, rfl⟩
    · rw [Real.rpow_sub_one hv]
      exact mul_ne_zero (inv_ne_zero s.ne') (mul_ne_zero ha (mul_ne_zero hp (div_ne_zero hz hv)))
    · rw [show Interp.real.fn .tanh = Real.tanh from rfl, Real.tanh_arcosh k₂, Real.rpow_sub_one hv]
      generalize Real.arcosh ((env "a") * v ^ (env "p")) ^ (env "n") = T
      generalize √(((env "a") * v ^ (env "p")) ^ 2 - 1) = S at s ⊢
      generalize v ^ (env "p") = Z at hz ⊢
      field_simp

end

end OSR.Rubi.S7_2_6
