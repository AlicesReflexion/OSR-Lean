module

public import OSR.Toolkit.OffLogLaws
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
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
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7.Lemmas
public import OSR.Rubi.C7.S7_1.Lemmas
public import OSR.Rubi.C7.S7_1_5.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseHyperbolicSine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealDerivatives
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus
public import OSR.Toolkit.BranchCutShapes

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_1_5

section
open OSR OSR.Calculus

def rule18_nondegenerate : CRule := {rule18 with id := rule18.id ++ "_nondegenerate", conditions := [.eq (.var "e") (Toolkit.Statements.lp46HyperRules_mul (Toolkit.Statements.lp46HyperRules_pow (.var "c") (.int (2))) (.var "d")), .int (.var "m"), .gt (.var "d") (.int (0)), .or (.gt (.var "m") (.int (0))) (.int (.var "n")), .or (.gt (.var "m") (.int (0))) (.gt (.var "n") (.int (0)))] ++ [.ne (.var "c") (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
set_option linter.unusedSimpArgs false

theorem rule18_nondegenerate_real : rule18_nondegenerate.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" rule18_nondegenerate.conditions rule18.body rule18.result rule18.integrals rule18.substs
  intro env gs t source
  have gE := gs _ (show rule18_nondegenerate.conditions[0]! ∈ rule18_nondegenerate.conditions by simp [rule18_nondegenerate,rule18])
  norm_num [rule18_nondegenerate,rule18,Defined,eval,Interp.real,Cond.Holds] at gE
  have gM := gs _ (show rule18_nondegenerate.conditions[1]! ∈ rule18_nondegenerate.conditions by simp [rule18_nondegenerate,rule18])
  norm_num [rule18_nondegenerate,rule18,Defined,eval,Interp.real,Cond.Holds] at gM
  have gD := gs _ (show rule18_nondegenerate.conditions[2]! ∈ rule18_nondegenerate.conditions by simp [rule18_nondegenerate,rule18])
  norm_num [rule18_nondegenerate,rule18,Defined,eval,Interp.real,Cond.Holds] at gD
  have hc := gs _ (show rule18_nondegenerate.conditions[5]! ∈ rule18_nondegenerate.conditions by simp [rule18_nondegenerate,rule18])
  norm_num [rule18_nondegenerate,rule18,Defined,eval,Interp.real,Cond.Holds] at hc
  obtain ⟨m,hm⟩ := gM
  have em := (intValue?_eq _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rule18_nondegenerate,rule18,Defined,eval,Interp.real,hn] at hs
  have hs := source.self_of_nhds
  norm_num [rule18_nondegenerate,rule18,Defined,eval,Interp.real,hm,hn] at hs
  have dp : 0 < 1+(env "c"*t)^2 := by positivity
  have rootNZ := (Real.sqrt_pos.mpr dp).ne'
  have rootD := (Real.sqrt_pos.mpr gD).ne'
  have scaleNZ := zpow_ne_zero (m+1) hc
  have inverse : Real.sinh (Real.arsinh (env "c"*t)) = env "c"*t := Real.sinh_arsinh _
  have factor : env "c"*env "f"+env "g"*(env "c"*t) = env "c"*(env "f"+env "g"*t) := by ring
  have b1 := Toolkit.powerDomain (f:=fun u:ℝ => env "a"+env "b"*u) (y:=Real.arsinh (env "c"*t)) k (by fun_prop) (by dsimp;tauto)
  have b2 := Toolkit.powerDomain (f:=fun u:ℝ => env "c"*env "f"+env "g"*Real.sinh u) (y:=Real.arsinh (env "c"*t)) m (by fun_prop) (by
    dsimp; rw [inverse,factor]; intro neg;exact mul_ne_zero hc (by tauto))
  have roots : Real.sqrt (env "d"+env "e"*t^2) = Real.sqrt (env "d") * Real.sqrt (1+(env "c"*t)^2) := by
    rw [← Real.sqrt_mul gD.le]
    congr 1
    have e : env "e"=((env "c")^2*env "d") := by linarith
    rw [e];ring
  have line := (hasDerivAt_id' t).const_mul (env "c")
  have curve := (Real.hasDerivAt_arsinh _).comp t line
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule18,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rule18_nondegenerate,rule18,Defined,eval,Interp.real,hm,hn] at hz ⊢
    · change ∀ᶠ u in 𝓝 (Real.arsinh (env "c"*t)), _
      filter_upwards [b1,b2] with z hz hy
      norm_num [rule18_nondegenerate,rule18,Defined,eval,Interp.real,hm,hn]
      exact ⟨hz,hy⟩
  · filter_upwards with z
    norm_num [rule18_nondegenerate,rule18,Defined,eval,Interp.real,substEnv,hm,m1,gD.le,rootD,scaleNZ,hc]
  · have slope := slopes _ (show rule18.integrals[0]! ∈ rule18.integrals by simp [rule18])
    norm_num [rule18_nondegenerate,rule18,Defined,eval,Interp.real,substEnv,substAt,hm,hn,m1] at slope ⊢
    have derivative := (slope.comp t curve).const_mul (((Real.sqrt (env "d"))⁻¹*(env "c"^(m+1))⁻¹))
    apply derivative.congr_deriv
    simp only [Function.comp_apply,inverse,factor,mul_zpow,roots,zpow_add_one₀ hc]
    field_simp [hc,rootD,rootNZ]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
set_option linter.unusedSimpArgs false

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_1_5_r8 with non-degeneracy conditions (numerically checked) -/
def rule14_nondegenerate : CRule where
  id := "integration.rubi_7_1_5_r8_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "f")) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.app2 .add (.var "m") (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .gt (.var "d") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9929
  description := "RUBI 7.1.5 #8"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:8" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m#8"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi715r8Nondeg_admissible :
    (∀ c ∈ rule14_nondegenerate.conditions, c.Holds Interp.real _root_.OSR.Handoff.Next2Rubi715R8.Helpers.sample) ∧
    ∀ᶠ w in 𝓝 (2:ℝ), Defined Interp.real (Function.update _root_.OSR.Handoff.Next2Rubi715R8.Helpers.sample "x" w) rule14_nondegenerate.body := by
  have one : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · norm_num [rule14_nondegenerate, Cond.Holds, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2Rubi715R8.Helpers.sample, one]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    norm_num [rule14_nondegenerate, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2Rubi715R8.Helpers.sample, one]
    constructor <;> positivity

set_option maxHeartbeats 800000 in
theorem rule14_nondegenerate_real : rule14_nondegenerate.Holds .real := by
  apply openDerivative rule14_nondegenerate.body (explicitPart rule14_nondegenerate.result)
    (rule14_nondegenerate.integrals[0]!).2 (coefficient rule14_nondegenerate.result) (by decide) (by decide) (by decide)
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _|m
  · have H := hF.self_of_nhds
    ruleSimp [rule14_nondegenerate, Defined, eval, Interp.real, hm] at H
  rcases hn : intValue? (env "n") with _|n
  · have H := hF.self_of_nhds
    ruleSimp [rule14_nondegenerate, Defined, eval, Interp.real, hn] at H
  have em := (intValue?_eq _ _).1 hm
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ (show rule14_nondegenerate.conditions[0]! ∈ _ by simp [rule14_nondegenerate])
  have g2 := hcs _ (show rule14_nondegenerate.conditions[2]! ∈ _ by simp [rule14_nondegenerate])
  have g3 := hcs _ (show rule14_nondegenerate.conditions[3]! ∈ _ by simp [rule14_nondegenerate])
  have g5 := hcs _ (show rule14_nondegenerate.conditions[5]! ∈ _ by simp [rule14_nondegenerate])
  have g6 := hcs _ (show rule14_nondegenerate.conditions[6]! ∈ _ by simp [rule14_nondegenerate])
  ruleSimp [rule14_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en] at g0 g2 g3 g5 g6
  have mneg : m<0 := by exact_mod_cast g2
  have npos : 0<n := by exact_mod_cast g5
  have rootpos (w:ℝ) : 0<1+(env "c")^2*w^2 := by positivity
  have fac : env "d"+env "e"*t^2=env "d"*(1+(env "c")^2*t^2) := by rw [g0]; ring
  have roots := Real.sqrt_mul g3.le (1+(env "c")^2*t^2)
  have rd := (Real.sqrt_pos.2 g3).ne'
  have rr := (Real.sqrt_pos.2 (rootpos t)).ne'
  have rd2 := Real.sq_sqrt g3.le
  have rr2 := Real.sq_sqrt (rootpos t).le
  obtain ⟨H₁,H₂⟩ := (show (m<0 → env "f"+env "g"*t≠0) ∧ (n<0 → env "a"+env "b"*Real.arsinh (env "c"*t)≠0) by
    have hh := hF.self_of_nhds
    ruleSimp [rule14_nondegenerate, Defined, eval, Interp.real, em, en] at hh
    tauto)
  have u0 := H₁ mneg
  refine ⟨?_,?_,?_⟩
  · ruleSimp [rule14_nondegenerate, coefficient, Defined, eval, Interp.real, em, en]
    tauto
  · filter_upwards [hF] with v hv
    ruleSimp [rule14_nondegenerate, explicitPart, Defined, eval, Interp.real, em, en] at hv ⊢
    have ux : env "f"+env "g"*v≠0 := by tauto
    grind only
  · ruleSimp [rule14_nondegenerate, explicitPart, coefficient, eval, Interp.real, em, en]
    have du := ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
    have dm := (hasDerivAt_zpow m _ (Or.inl u0)).comp t du
    have dq := (((hasDerivAt_id' t).pow 2).const_mul (env "e")).const_add (env "d")
    have da := ((((RealDerivatives.arsinh_strict _).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a"))
    have dn := (hasDerivAt_zpow (n+1) _ (Or.inr (by omega))).comp t da
    apply (((dm.mul dq).mul dn).mul_const _).congr_deriv
    ruleSimp [Function.comp_apply, Pi.mul_apply, id_eq, mul_pow, add_sub_cancel_right]
    rw [NextInv.predPower (x:=env "f"+env "g"*t) (k:=m) (fun _ => u0),
      Toolkit.real_zpow_add_one_of (x:=env "a"+env "b"*Real.arsinh (env "c"*t)) (m:=n) (by omega)]
    generalize (env "f"+env "g"*t)^(m-1)=M
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))^n=N
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))=A
    rw [fac, roots]
    generalize Real.sqrt (env "d")=D at rd rd2 ⊢
    generalize Real.sqrt (1+(env "c")^2*t^2)=R at rr rr2 ⊢
    repeat' casesm* _ ∧ _
    rw [g0]
    field_simp [*]
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_1_5_r11 with non-degeneracy conditions (numerically checked) -/
def rule17_nondegenerate : CRule where
  id := "integration.rubi_7_1_5_r11_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .gt (.var "d") (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9926
  description := "RUBI 7.1.5 #11"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:11" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m#11"

/-- integration.rubi_7_1_5_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_7_1_5_r2_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9928
  description := "RUBI 7.1.5 #2"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:2" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m#2"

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

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result rule2_nondegenerate.integrals
  intro env hc t hF
  have hW : env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "n" := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨he, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hp : env "n" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hj1' : j + 1 < 0 → j < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule2_nondegenerate.body →
      (j < 0 → env "d" + env "e" * w ≠ 0) := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hk0] at h
    tauto
  have hd0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hdw := hD w hw
    have hdw' : j + 1 < 0 → env "d" + env "e" * w ≠ 0 := fun h => hdw (hj1' h)
    have hS : 0 < 1 + env "c" ^ 2 * w ^ 2 := by positivity
    simp [Defined, eval, Interp.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1, hS.le, hS.ne']
    tauto
  · filter_upwards [hF] with w hw
    have hdw := hD w hw
    have hdw' : j + 1 < 0 → env "d" + env "e" * w ≠ 0 := fun h => hdw (hj1' h)
    simp [rule2_nondegenerate, Defined, eval, recEnv, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one, he, hm1, hk0]
    tauto
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ (k - 1) *
        (Real.sqrt (1 + env "c" ^ 2 * t ^ 2))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule2_nondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.arsinh (env "c" * w)) ^ k * (env "e" * (env "m" + 1))⁻¹ +
          -env "b" * env "c" * env "n" * (env "e" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule2_nondegenerate.body =
        (env "d" + env "e" * t) ^ j * (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k := by
      simp [rule2_nondegenerate, eval, Interp.real, hkm, hkp]
    rw [hfun, hEF]
    have hA := ((Toolkit.hasDerivAt_arsinh_mul (env "c") t).const_mul (env "b")).const_add (env "a")
    have hor : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hd0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t (Toolkit.hasDerivAt_real_linear (env "d") (env "e") t)
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "n" := hp.symm
    rw [hjr, hkr]
    have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R1
    generalize (env "d" + env "e" * t) ^ j = P
    generalize (env "d" + env "e" * t) ^ (j + 1) = P1
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule17_nondegenerate_real : rule17_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule17_nondegenerate.conditions rule17_nondegenerate.body
    rule17_nondegenerate.result rule17_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "e" = env "c" ^ 2 * env "d" := by
    have h := hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")))
      (by simp [rule17_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hmpos : 0 < env "m" := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule17_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hdpos : 0 < env "d" := by
    have h := hc (.gt (.var "d") (.int 0)) (by simp [rule17_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hnlt : env "n" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule17_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW : env "b" * env "c" * Real.sqrt (env "d") * (env "n" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
      (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int 0))
      (by simp [rule17_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, hdpos.le] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hsd⟩, hn1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule17_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule17_nondegenerate, Defined, eval, Interp.real, hkm, hkn] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hn : env "n" = (k : ℝ) := (intValue?_eq _ _).1 hkn
  have hj : 0 < j := by rw [hm] at hmpos; exact_mod_cast hmpos
  have hk : k < -1 := by
    have : (k : ℝ) < -1 := hn ▸ hnlt
    exact_mod_cast this
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj1' : ¬ j < 1 := by omega
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have en1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule17_nondegenerate.body →
      env "a" + env "b" * Real.arsinh (env "c" * w) ≠ 0 := by
    intro w h
    simp [rule17_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hj0, hk0, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  have hA0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule17_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hAw := hD w hw
    simp [Defined, eval, Interp.real, em1, en1, hj1, hAw]
  · filter_upwards [hF] with w hw
    have hAw := hD w hw
    simp [rule17_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hcz,
      hsd, hn1, hj0, hAw, hdpos.le]
  · simp only [rule17_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" + env "g" * t) ^ (j - 1) *
        (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ (k + 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, en1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule17_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule17_nondegenerate.result) =
        fun w => (env "f" + env "g" * w) ^ j *
            (env "a" + env "b" * Real.arsinh (env "c" * w)) ^ (k + 1) *
            (env "b" * env "c" * Real.sqrt (env "d") * (env "n" + 1))⁻¹ +
          -(env "g" * env "m") * (env "b" * env "c" * Real.sqrt (env "d") * (env "n" + 1))⁻¹ *
            Φ "I1" w := by
      funext w
      simp [rule17_nondegenerate, eval, recEnv, Interp.real, hkm, en1, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule17_nondegenerate.body =
        (env "f" + env "g" * t) ^ j * (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
          (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rule17_nondegenerate, eval, Interp.real, hkm, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Toolkit.hasDerivAt_arsinh_mul (env "c") t).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t
      (Toolkit.hasDerivAt_real_linear (env "f") (env "g") t)
    have hQ := (hasDerivAt_zpow (k + 1) _ (Or.inl hA0)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show k + 1 - 1 = k by ring, S7_1.sqrt_factor hrel hdpos.le t]
    have eP : (env "f" + env "g" * t) ^ j =
        (env "f" + env "g" * t) ^ (j - 1) * (env "f" + env "g" * t) := by
      have := Toolkit.real_zpow_add_natCast (env "f" + env "g" * t) (j - 1) 1 (by omega)
      rwa [show j - 1 + ((1 : ℕ) : ℤ) = j by push_cast; ring, pow_one] at this
    have eA : (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ (k + 1) =
        (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
          (env "a" + env "b" * Real.arsinh (env "c" * t)) := zpow_add_one₀ hA0 k
    rw [eP, eA]
    have hjr : ((j : ℤ) : ℝ) = env "m" := hm.symm
    have hkr : ((k + 1 : ℤ) : ℝ) = env "n" + 1 := by rw [hn]; push_cast; ring
    rw [hjr, hkr]
    have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    generalize (env "f" + env "g" * t) ^ (j - 1) = P
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R
    generalize env "a" + env "b" * Real.arsinh (env "c" * t) = A
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

/-- 7.1.5 #13: moving a square root out of a half-integer power. -/
theorem rule19_fractional_real : rule19.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule19.conditions
    rule19.body rule19.result
      rule19.integrals
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => Toolkit.pos_of_half_integer_power hi h
  refine ⟨⟨⟨⟨h3, h4⟩, hu.mono fun x h => h.le, hu.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
    h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  have s0 := (Real.sqrt_pos.2 hu.self_of_nhds).ne'
  rw [Toolkit.real_pow_add_half p hu.self_of_nhds]
  generalize √(d + e * t ^ 2) = S at *
  field_simp

/-- 7.1.5 #9: moving a square root out of a half-integer power. -/
theorem rule15_fractional_real : rule15.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule15.conditions
    rule15.body rule15.result
      rule15.integrals
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => Toolkit.pos_of_half_integer_power hi h
  refine ⟨⟨⟨hu.mono fun x h => h.le, h3, h4⟩, h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  rw [Toolkit.half_down p hu.self_of_nhds]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.5 #2: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi715r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body rule2_nondegenerate.result
      rule2_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_of_closed_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n / (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  rubi715r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  rubi715r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.5 #11: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi715r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (rm : RootMul I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule17_nondegenerate.conditions
      rule17_nondegenerate.body rule17_nondegenerate.result
      rule17_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule17_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, ho2, hl1, -, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hbbn := ic.arcsinh_near (r := fun x => 1 + (c * x) ^ 2) hbb (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne hbd.self_of_nhds (K.ne_of_closed_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hrd := rm.root_pos d (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => f + g * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hd2.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + (c * t) ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hal1 : I.root (d + c ^ 2 * d * t ^ 2) 2 = I.root d 2 * I.root (1 + (c * t) ^ 2) 2 := by
    rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + (c * t) ^ 2) by ring]
    exact rm.root _ _ (by tauto) hbbr5.self_of_nhds
  simp only [hal1]
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n * (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f + g * t) (m + (-1)) = P.pow (f + g * t) m / (f + g * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbbr5 hbbs5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize P.pow (f + g * t) (m + (-1)) = W3 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z2 at *
  generalize I.fn Op1.arcsinh (c * t) = z3 at *
  generalize P.pow (f + g * t) m = W4 at *
  generalize I.root d 2 = z4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz3 : a + b * z3 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rule17_nondegenerate_fractional_real : rule17_nondegenerate.HoldsF .real :=
  rubi715r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real RootMul.real
    OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 7.1.5 #18: rewriting as another integral. -/
theorem asinhRootSubstNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (rm : RootMul I P) (iv : InvValues I) (fc : FunCalc I) (al : PowerAlg I P)
      (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule18_nondegenerate.conditions
      rule18_nondegenerate.body rule18_nondegenerate.result
      rule18_nondegenerate.integrals rule18_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule18_nondegenerate, rule18, CondF, DefinedF, evalF,
    substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, -, -, hn1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.arcsinh_near (r := fun x => 1 + (c * x) ^ 2) hbb (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne hbd.self_of_nhds (K.ne_of_closed_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hfx : P.powDefined (c * f + g * (c * t)) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring]
    exact K.defined_toInt (mul_ne_zero (by tauto) hba0) hi1
  have hfx0 := K.ne_zero _ _ hfx
  have hfxw := al.ne_zero _ _ hfx
  have hfc : P.powDefined (c) m := K.defined_toInt (by tauto) hi1
  have hfc0 := K.ne_zero _ _ hfc
  have hfcw := al.ne_zero _ _ hfc
  have hd1 : P.powDefined c (m + 1) := by
    have h := hfc
    exact K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬P.pow (c) (m + 1) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hg2 : ¬I.root (d) 2 = 0 := by exact (rm.root_pos d (by tauto)).2
  have hrd := rm.root_pos d (by tauto)
  have hti1 : I.fn Op1.sinh (I.fn Op1.arcsinh (c * t)) = c * t := by
    exact iv.sinh_arcsinh _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.fn Op1.arcsinh (c * t)), P.powDefined (a + b * x) n :=
    (((hasDerivAt_id' (I.fn Op1.arcsinh (c * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (I.fn Op1.arcsinh (c * t)), I.fnDefined Op1.sinh x :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hu3 : ∀ᶠ x in 𝓝 (I.fn Op1.arcsinh (c * t)), P.powDefined (c * f + g * I.fn Op1.sinh x) m :=
    (((chain (f := fun x => x) (fc.sinh _) (hasDerivAt_id' (I.fn Op1.arcsinh (c * t)))).const_mul
      _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (c * f + g * I.fn Op1.sinh (I.fn Op1.arcsinh (c * t))) m
      rw [hti1]
      exact hfx))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => I.fn Op1.arcsinh (c * v)) h1
    (chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + (c * t) ^ 2) hbb.self_of_nhds (by ring))
    ((hasDerivAt_id' t).const_mul _))).const_mul _).congr_deriv ?_
  simp only [hti1]
  have hal1 : P.pow (c * f + g * (c * t)) m = P.pow c m * P.pow (f + g * t) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring] at hfx ⊢
    exact (al.mul_base _ _ _ (Or.inl (hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk)) hfx
      hba.self_of_nhds).2
  simp only [hal1]
  have hal2 : I.root (d + c ^ 2 * d * t ^ 2) 2 = I.root d 2 * I.root (1 + (c * t) ^ 2) 2 := by
    rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + (c * t) ^ 2) by ring]
    exact rm.root _ _ (by tauto) hbbr5.self_of_nhds
  simp only [hal2]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_shift hfc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hu1 hu2 hu3 hba hbb hbc hbd hbe hbbr5 hbbs5 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W1 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z2 at *
  generalize I.fn Op1.arcsinh (c * t) = z3 at *
  generalize P.pow (f + g * t) m = W2 at *
  generalize P.pow c (m + 1) = W3 at *
  generalize I.root d 2 = z4 at *
  generalize P.pow c m = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz3 : a + b * z3 = z3 at *
  generalize hz8 : c * f + g * (c * t) = z8 at *
  field_simp

theorem rule18_nondegenerate_fractional_real : rule18_nondegenerate.HoldsF .real :=
  asinhRootSubstNondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real RootMul.real
    InvValues.real FunCalc.real PowerAlg.real OrdCalc.real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.5 #3: rewriting as the same integral. -/
theorem rubi715r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions
      rule3.body rule3.result
      rule3.integrals := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule3_fractional_real : rule3.HoldsF .real :=
  rubi715r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule3_fractional_complex : rule3.HoldsF .complex :=
  rubi715r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 7.1.5 #7: rewriting as another integral. -/
theorem rubi715r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule13.conditions
      rule13.body rule13.result
      rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, ho2, hi3, ho3, -, -, -, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have hbcn := ic.arcsinh_near (r := fun x => 1 + (c * x) ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) p = W2 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + c ^ 2 * d * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rule13_fractional_real : rule13.HoldsF .real :=
  rubi715r7_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule13_fractional_complex : rule13.HoldsF .complex :=
  rubi715r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.5 #17: rewriting as another integral. -/
theorem rubi715r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule24.conditions
      rule24.body rule24.result
      rule24.integrals := by
  intro env hcs t hF
  simp [rule24, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have hi1 := hcs
  have hbcn := ic.arcsinh_near (r := fun x => 1 + (c * x) ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rule24_fractional_real : rule24.HoldsF .real :=
  rubi715r17_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule24_fractional_complex : rule24.HoldsF .complex :=
  rubi715r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (S : ScaleLaws I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.reduction (derivative% rule16) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Ho1, ⟨k2, hi1⟩, Hg1, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination d * h)
  have hb1 : (d + c ^ 2 * d * x ^ 2) ^ k2 = d ^ k2 * (c ^ 2 * x ^ 2 + 1) ^ k2 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow]
  have hp2 := L.half_pow (v := d + c ^ 2 * d
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + c ^ 2 * d * x ^ 2) 2 * (d ^ k2 * (c ^ 2
      * x ^ 2 + 1) ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hn2 : a + I.fn .arcsinh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp3 := L.int_pow (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arcsinh (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  have hz1 : d ^ (k2 + 1) = d ^ k2
      * d := zpow_shift (n := k2) (L.root_of_pos _ Hg2).2 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz2 : (c ^ 2 * x ^ 2 + 1) ^ (k2 + 1) = (c ^ 2 * x ^ 2 + 1) ^ k2 * (c ^ 2
      * x ^ 2 + 1) := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := d + c ^ 2 * d * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := d ^ k2 * d * ((c ^ 2 * x ^ 2 + 1) ^ k2 * (c ^ 2
      * x ^ 2 + 1))) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow, hz1, hz2])
  have hz3 : (a + I.fn .arcsinh (c * x) * b) ^ (k3 + 1) = (a + I.fn .arcsinh (c * x) * b) ^ k3
      * (a + I.fn .arcsinh (c * x)
      * b) := zpow_shift (n := k3) hn2 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k3 : 𝕜) + 1) (r := (a + I.fn .arcsinh (c * x) * b) ^ k3
      * (a + I.fn .arcsinh (c * x) * b)) (k3 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, hz3])
  have hz4 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz4)
  have hp7 := L.int_pow (v := d + c ^ 2 * d * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹ + -1) (r := d ^ k2 * (c ^ 2 * x ^ 2 + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow])
  have hp8 := L.int_pow (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k3 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsinh (c * x)
      * b) ^ k3) k3 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  have hp9 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz4)
  have hp10 := L.int_pow (v := d + c ^ 2 * d * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + -1 * 1
      * 2⁻¹) (r := d ^ k2 * (c ^ 2 * x ^ 2 + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn3 : (k3 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg3 Hg3
      (by push_cast; linear_combination h)
  have hn4 : b * c * I.root d 2 * ((k3 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k3 : 𝕜) + 1) = b * c * I.root d 2 * ((k3 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) ((L.root_ne (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn3)
  refine ⟨⟨⟨hp9.1, H9, hp5.1⟩, hp10.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp4.1⟩, H9, hp5.1⟩, (L.root_of_pos _ Hg2).1,
      hn4⟩, (L.root_of_pos _ Hg2).1, hn4⟩, ⟨fun _ => FnDeriv.arcsinh ic H9 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq1 : I.root (d + c ^ 2 * d * x ^ 2) 2 = I.root d 2 * I.root (1 + (c
      * x) ^ 2) 2 := S.root_eq Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1)) (by ring)
  refine eq_of_relation (-((a + I.fn .arcsinh (c * x) * b) ^ k3 * (c ^ 2 * x ^ 2 + 1) ^ k2
      * d ^ k2 * (f + g * x) ^ k1)) hq1 ?_
  have hs1 := L.root_sq (1 + (c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsinh_root _ H9).1))
  refine eq_of_relation ((-((a + I.fn .arcsinh (c * x) * b) ^ k3 * (c ^ 2 * x ^ 2 + 1) ^ k2
      * d ^ k2 * (f + g * x) ^ k1 * I.root d 2)) / I.root (1 + (c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg2).1)
  refine eq_of_relation ((-((a + I.fn .arcsinh (c * x) * b) ^ k3 * (c ^ 2 * x ^ 2 + 1) ^ k2
      * d ^ k2 * (f + g * x) ^ k1 * (c ^ 2 * x ^ 2 + 1))) / (I.root (1 + (c * x) ^ 2) 2
      * I.root d 2)) hs2 ?_
  have hn5 : 1 + (c * x) ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx1 : I.root (1 + (c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1) hn5)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn6 : (k3 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arcsinh (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X3 at *
  generalize d ^ k2 = X4 at *
  generalize (c ^ 2 * x ^ 2 + 1) ^ k2 = X5 at *
  generalize (a + X1 * b) ^ k3 = X6 at *
  generalize I.root (1 + (c * x) ^ 2) 2 = X7 at *
  generalize I.root d 2 = X8 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k3 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule16_fractional_real : rule16.HoldsF .real := rule16_reduction Laws.real .real .real .real

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
    rule16_reduction Laws.complex .complex .complex .complex

theorem rule21_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (E : RootEdge I)
    (S : ScaleLaws I P) (lc : LogCalc I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.reduction_near (derivative% rule21) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨rfl, Hg1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11, H12⟩ := hF
  have hn1 : a + I.fn .arcsinh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arcsinh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arcsinh (c * x) * b) ^ (k1 + 1) = (a + I.fn .arcsinh (c * x) * b) ^ k1
      * (a + I.fn .arcsinh (c * x)
      * b) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arcsinh (c * x) * b) ^ k1
      * (a + I.fn .arcsinh (c * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsinh (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k1 : 𝕜) + 1) = b * c * I.root d 2 * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FnDeriv.ln lc H8 rfl,
      fun _ => FnDeriv.arcsinh ic H9 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq1 : I.root (d + c ^ 2 * d * x ^ 2) 2 = I.root d 2 * I.root (1 + (c
      * x) ^ 2) 2 := S.root_eq Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1)) (by ring)
  refine eq_of_relation (((a + I.fn .arcsinh (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + c ^ 2 * d * x ^ 2) 2 * I.root (1 + (c * x) ^ 2) 2
      * I.root d 2)) hq1 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn4 : 0 ^ 2 - 4 * d * (c ^ 2 * d) ≠ 0 := by
    rw [show 0 ^ 2 - 4 * d * (c ^ 2 * d) = (-4) * c ^ 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H5)) (pow_ne_zero _
        (L.root_of_pos _ Hg1).2)
  have hn5 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => E.quadratic d 0 (c ^ 2 * d) x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1) hn4
          (by linear_combination d * h)
  have hn6 : 1 + (c * x) ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hx2 : I.root (1 + (c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1) hn6)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsinh (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + (c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ =>
    rule21_reduction (Laws.realWith E) (OrderLaws.realWith E) (RootEdge.realWith E)
      (ScaleLaws.realWith E) (LogCalc.realWith E) (invCalc_realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule21.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule21_reduction (Laws.offLog E) (OrderLaws.offLog E) (RootEdge.offLog E) (ScaleLaws.offLog E)
        (LogCalc.offLog E) (invCalc_offLog E)

theorem rule21_listRule15_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (E : RootEdge I)
    (S : ScaleLaws I P) (lc : LogCalc I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule21_listRule15.conditions rule21_listRule15.body
        rule21_listRule15.result rule21_listRule15.integrals := by
  refine L.reduction_near (derivative% rule21_listRule15) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule21_listRule15, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨rfl, Hg1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11, H12⟩ := hF
  have hn1 : a + I.fn .arcsinh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arcsinh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arcsinh (c * x) * b) ^ (k1 + 1) = (a + I.fn .arcsinh (c * x) * b) ^ k1
      * (a + I.fn .arcsinh (c * x)
      * b) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arcsinh (c * x) * b) ^ k1
      * (a + I.fn .arcsinh (c * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsinh (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k1 : 𝕜) + 1) = b * c * I.root d 2 * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FnDeriv.ln lc H8 rfl,
      fun _ => FnDeriv.arcsinh ic H9 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq1 : I.root (d + c ^ 2 * d * x ^ 2) 2 = I.root d 2 * I.root (1 + (c
      * x) ^ 2) 2 := S.root_eq Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1)) (by ring)
  refine eq_of_relation (((a + I.fn .arcsinh (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + c ^ 2 * d * x ^ 2) 2 * I.root (1 + (c * x) ^ 2) 2
      * I.root d 2)) hq1 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn4 : 0 ^ 2 - 4 * d * (c ^ 2 * d) ≠ 0 := by
    rw [show 0 ^ 2 - 4 * d * (c ^ 2 * d) = (-4) * c ^ 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H5)) (pow_ne_zero _
        (L.root_of_pos _ Hg1).2)
  have hn5 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => E.quadratic d 0 (c ^ 2 * d) x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1) hn4
          (by linear_combination d * h)
  have hn6 : 1 + (c * x) ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hx2 : I.root (1 + (c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1) hn6)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsinh (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + (c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule21_listRule15_v2fractional_real :
    CRule.HoldsFX rule21_listRule15.heads rule21_listRule15 .real :=
  ⟨by simp [Supported, rule21_listRule15.heads], fun E _ =>
    rule21_listRule15_reduction (Laws.realWith E) (OrderLaws.realWith E) (RootEdge.realWith E)
      (ScaleLaws.realWith E) (LogCalc.realWith E) (invCalc_realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule21_listRule15_v2fractional_complex :
    CRule.HoldsFX rule21_listRule15.heads rule21_listRule15 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule21_listRule15.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule21_listRule15_reduction (Laws.offLog E) (OrderLaws.offLog E) (RootEdge.offLog E)
        (ScaleLaws.offLog E) (LogCalc.offLog E) (invCalc_offLog E)

end

end OSR.Rubi.S7_1_5

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_1_5.rule18_fractional_real : OSR.Rubi.S7_1_5.rule18.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_1_5.rule18_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_1_5.rule18, OSR.Rubi.S7_1_5.rule18_nondegenerate]) (by simp)
    OSR.Rubi.S7_1_5.rule18_nondegenerate_fractional_real

theorem OSR.Rubi.S7_1_5.rule18_real : OSR.Rubi.S7_1_5.rule18.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_1_5.rule18_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_1_5.rule18, OSR.Rubi.S7_1_5.rule18_nondegenerate]) (by simp)
    OSR.Rubi.S7_1_5.rule18_nondegenerate_real

theorem OSR.Rubi.S7_1_5.rule17_listRule11_fractional_real : OSR.Rubi.S7_1_5.rule17_listRule11.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_1_5.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_1_5.rule17_listRule11, OSR.Rubi.S7_1_5.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S7_1_5.rule17_listRule11])
      have h1 := h (.gt (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule17_listRule11])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S7_1_5.rule17_listRule11])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule17_listRule11])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule17_listRule11])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_1_5.rule17_nondegenerate_fractional_real

theorem OSR.Rubi.S7_1_5.rule17_listRule11_real : OSR.Rubi.S7_1_5.rule17_listRule11.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_1_5.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_1_5.rule17_listRule11, OSR.Rubi.S7_1_5.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S7_1_5.rule17_listRule11])
      have h1 := h (.gt (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule17_listRule11])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S7_1_5.rule17_listRule11])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule17_listRule11])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule17_listRule11])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_1_5.rule17_nondegenerate_real

theorem OSR.Rubi.S7_1_5.rule2_listRule2_fractional_complex : OSR.Rubi.S7_1_5.rule2_listRule2.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_1_5.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_1_5.rule2_listRule2, OSR.Rubi.S7_1_5.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_1_5.rule2_listRule2])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule2_listRule2])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule2_listRule2])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_1_5.rule2_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_1_5.rule2_listRule2_fractional_real : OSR.Rubi.S7_1_5.rule2_listRule2.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_1_5.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_1_5.rule2_listRule2, OSR.Rubi.S7_1_5.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_1_5.rule2_listRule2])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule2_listRule2])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule2_listRule2])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_1_5.rule2_nondegenerate_fractional_real

theorem OSR.Rubi.S7_1_5.rule2_listRule2_real : OSR.Rubi.S7_1_5.rule2_listRule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_1_5.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_1_5.rule2_listRule2, OSR.Rubi.S7_1_5.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_1_5.rule2_listRule2])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule2_listRule2])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule2_listRule2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_1_5.rule2_nondegenerate_real

theorem OSR.Rubi.S7_1_5.rule14_listRule8_real : OSR.Rubi.S7_1_5.rule14_listRule8.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_1_5.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_1_5.rule14_listRule8, OSR.Rubi.S7_1_5.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S7_1_5.rule14_listRule8])
      have h1 := h (.gt (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule14_listRule8])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S7_1_5.rule14_listRule8])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule14_listRule8])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule14_listRule8])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_1_5.rule14_listRule8])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_1_5.rule14_nondegenerate_real
