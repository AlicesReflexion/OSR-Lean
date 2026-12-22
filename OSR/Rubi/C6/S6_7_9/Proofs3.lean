module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C6.S6_7_9.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MiscellaneousHyperbolic
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_9

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_9_r51 with non-degeneracy conditions (numerically checked) -/
def rule51_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r51_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:51"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sinh (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19690
  description := "RUBI 6.7.9 #51"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:51" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#51"

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule51_nondegenerate_real : rule51_nondegenerate.Holds .real := by
  apply chain rule51_nondegenerate.body (rule51_nondegenerate.integrals[0]!).2 (rule51_nondegenerate.substs[0]!).2
    (_root_.OSR.FinalSubst.coefficient rule51_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rule51_nondegenerate.conditions[0]! ∈ rule51_nondegenerate.conditions by simp [rule51_nondegenerate])
  rnorm [rule51_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g0
  have g1 := hc _ (show rule51_nondegenerate.conditions[1]! ∈ rule51_nondegenerate.conditions by simp [rule51_nondegenerate])
  rnorm [rule51_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g1
  have g2 := hc _ (show rule51_nondegenerate.conditions[2]! ∈ rule51_nondegenerate.conditions by simp [rule51_nondegenerate])
  rnorm [rule51_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g2
  have g3 := hc _ (show rule51_nondegenerate.conditions[3]! ∈ rule51_nondegenerate.conditions by simp [rule51_nondegenerate])
  rnorm [rule51_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g3
  obtain ⟨j, hn⟩ := g0
  have hj := (intValue?_eq _ _).1 hn
  have jpos : 0 < j := by rw [hj] at g1; exact_mod_cast g1
  have ht := hF.self_of_nhds
  rnorm [rule51_nondegenerate, FinalSubst.coefficient, Defined, eval, Interp.real, im, i2, hn] at hF ht ⊢
  have den : env "c"+env "d"*t ≠ 0 := by tauto
  have D := (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")).inv den
  have hnear : ∀ᶠ u in 𝓝 ((env "c"+env "d"*t)⁻¹), u ≠ 0 :=
    continuousAt_id.eventually_ne (inv_ne_zero den)
  have heq : env "b"*env "e"*(env "d")⁻¹ + -(env "e"*(env "b"*env "c"+ -(env "a"*env "d"))*(env "c"+env "d"*t)⁻¹*(env "d")⁻¹) =
      env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹ := by field_simp; ring
  refine ⟨g3, hF.1, ⟨⟨g3, fun hj => by omega⟩, hnear⟩, _, D, ?_⟩
  rw [heq]
  generalize Real.sinh (env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹)^j = Y
  field_simp [den,g3]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_9_r52 with non-degeneracy conditions (numerically checked) -/
def rule52_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r52_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:52"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cosh (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19626
  description := "RUBI 6.7.9 #52"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:52" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#52"

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule52_nondegenerate_real : rule52_nondegenerate.Holds .real := by
  apply chain rule52_nondegenerate.body (rule52_nondegenerate.integrals[0]!).2 (rule52_nondegenerate.substs[0]!).2
    (_root_.OSR.FinalSubst.coefficient rule52_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rule52_nondegenerate.conditions[0]! ∈ rule52_nondegenerate.conditions by simp [rule52_nondegenerate])
  rnorm [rule52_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g0
  have g1 := hc _ (show rule52_nondegenerate.conditions[1]! ∈ rule52_nondegenerate.conditions by simp [rule52_nondegenerate])
  rnorm [rule52_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g1
  have g2 := hc _ (show rule52_nondegenerate.conditions[2]! ∈ rule52_nondegenerate.conditions by simp [rule52_nondegenerate])
  rnorm [rule52_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g2
  have g3 := hc _ (show rule52_nondegenerate.conditions[3]! ∈ rule52_nondegenerate.conditions by simp [rule52_nondegenerate])
  rnorm [rule52_nondegenerate, Cond.Holds, Defined, eval, Interp.real, im, i2] at g3
  obtain ⟨j, hn⟩ := g0
  have hj := (intValue?_eq _ _).1 hn
  have jpos : 0 < j := by rw [hj] at g1; exact_mod_cast g1
  have ht := hF.self_of_nhds
  rnorm [rule52_nondegenerate, FinalSubst.coefficient, Defined, eval, Interp.real, im, i2, hn] at hF ht ⊢
  have den : env "c"+env "d"*t ≠ 0 := by tauto
  have D := (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")).inv den
  have hnear : ∀ᶠ u in 𝓝 ((env "c"+env "d"*t)⁻¹), u ≠ 0 :=
    continuousAt_id.eventually_ne (inv_ne_zero den)
  have heq : env "b"*env "e"*(env "d")⁻¹ + -(env "e"*(env "b"*env "c"+ -(env "a"*env "d"))*(env "c"+env "d"*t)⁻¹*(env "d")⁻¹) =
      env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹ := by field_simp; ring
  refine ⟨g3, hF.1, ⟨⟨g3, fun hj => by omega⟩, hnear⟩, _, D, ?_⟩
  rw [heq]
  generalize Real.cosh (env "e"*(env "a"+env "b"*t)*(env "c"+env "d"*t)⁻¹)^j = Y
  field_simp [den,g3]

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem double_step (I : Interp K)
    (angle : ∀ a, I.fn .sinh (2*a)=2*I.fn .sinh a*I.fn .cosh a)
    (ok : ∀ a, I.fnDefined .sinh a) :
    WeightedStep I Toolkit.doubleSinh.conditions Toolkit.doubleSinh.body Toolkit.doubleSinh.integrals[0].2 Toolkit.lp49HyperProducts_coeff := by
  intro env guards z weight src
  have eq := guards Toolkit.equalArg (by simp [Toolkit.doubleSinh,Toolkit.mkRule])
  simp [Cond.Holds,Defined,eval] at eq
  have hp := guards (.int (Toolkit.lp49HyperProducts_v "p")) (by simp [Toolkit.doubleSinh,Toolkit.mkRule])
  simp [Cond.Holds,Defined,eval] at hp
  rcases h : I.toInt? (env "p") with _|n
  · simp [h] at hp
  have hi := I.toInt?_cast (-1)
  have im : I.toInt? (-1:K)=some (-1) := by simpa using hi
  simp [Toolkit.doubleSinh,Toolkit.mkRule,Defined,eval,weightedEnv,h,eq,ok] at src
  obtain ⟨dn,de⟩ := Toolkit.double_power _ _ _ n (angle (env "v")) src.1 src.2.2
  have nz : (2:K)^n ≠ 0 := zpow_ne_zero _ two_ne_zero
  have fact : weight*(I.fn .sinh (env "v"))^n*(I.fn .cosh (env "v"))^n =
      ((2:K)^n)⁻¹*(weight*(I.fn .sinh (2*env "v"))^n) := by
    linear_combination weight*de
  simpa [Toolkit.doubleSinh,Toolkit.mkRule,Defined,eval,weightedEnv,h,eq,ok,im,nz] using And.intro dn fact

/-- `S6_7_9.rule61`, stated through its shared definition. -/
def rule61 : CRule := Toolkit.doubleSinh

theorem rule61_real : rule61.Holds .real := by
  show Toolkit.doubleSinh.Holds .real
  exact scaled (by decide)
    (double_step .real (fun a => Real.sinh_two_mul a) (fun _ => trivial))

theorem rule61_complex : rule61.Holds .complex := by
  show Toolkit.doubleSinh.Holds .complex
  exact scaled (by decide)
    (double_step .complex (fun a => Complex.sinh_two_mul a) (fun _ => trivial))

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K]

theorem sinhStep (I : Interp K) : WeightedStep I Toolkit.mergeSinh.conditions Toolkit.mergeSinh.body Toolkit.mergeSinh.integrals[0].2 (.int 1) :=
  Toolkit.join_step I Toolkit.sh (I.fn .sinh) (I.fnDefined .sinh) (fun _ _ => rfl) (fun _ _ => Iff.rfl)

theorem coshStep (I : Interp K) : WeightedStep I Toolkit.mergeCosh.conditions Toolkit.mergeCosh.body Toolkit.mergeCosh.integrals[0].2 (.int 1) :=
  Toolkit.join_step I Toolkit.ch (I.fn .cosh) (I.fnDefined .cosh) (fun _ _ => rfl) (fun _ _ => Iff.rfl)

/-- `S6_7_9.rule55`, stated through its shared definition. -/
def rule55 : CRule := Toolkit.mergeSinh

theorem rule55_real : rule55.Holds .real := by
  show Toolkit.mergeSinh.Holds .real
  exact single (sinhStep _)

theorem rule55_complex : rule55.Holds .complex := by
  show Toolkit.mergeSinh.Holds .complex
  exact single (sinhStep _)

/-- `S6_7_9.rule56`, stated through its shared definition. -/
def rule56 : CRule := Toolkit.mergeCosh

theorem rule56_real : rule56.Holds .real := by
  show Toolkit.mergeCosh.Holds .real
  exact single (coshStep _)

theorem rule56_complex : rule56.Holds .complex := by
  show Toolkit.mergeCosh.Holds .complex
  exact single (coshStep _)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem formula71 (a b z : ℝ) : (2*a+ -b)+b*Real.cosh (2*z) = 2*(a+b*(Real.sinh z)^2) := by
  rw [Real.cosh_two_mul]
  linear_combination b*(Real.cosh_sq_sub_sinh_sq z)

theorem rule73_source_real : rule73_source.Holds .real := by
  apply Toolkit.residualScale rule73_source.body (rule73_source.integrals[0]!).2 (Toolkit.sourceDoubleAngles_coefficient rule73_source.result) (by decide)
  intro env guards t source
  have gm := guards _ (show rule73_source.conditions[1]! ∈ rule73_source.conditions by simp [rule73_source])
  have gn := guards _ (show rule73_source.conditions[3]! ∈ rule73_source.conditions by simp [rule73_source])
  normalise [rule73_source,Cond.Holds, Defined, eval, Interp.real] at gm gn
  obtain ⟨j,hj⟩ := gm
  obtain ⟨k,hk⟩ := gn
  have dbl (w : ℝ) : 2*env "c" + 2*env "d"*w = 2*(env "c"+env "d"*w) := by ring
  have htwo : (2:ℝ)^k ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨?_,?_,?_⟩
  · normalise [rule73_source,Toolkit.sourceDoubleAngles_coefficient,Defined,eval,Interp.real,hk,htwo]
  · filter_upwards [source] with w hw
    normalise [rule73_source,Defined,eval,Interp.real,hj,hk,dbl,formula71] at hw ⊢
    tauto
  · normalise [rule73_source,Toolkit.sourceDoubleAngles_coefficient,eval,Interp.real,hj,hk,dbl,formula71,mul_zpow]
    field_simp [htwo]

theorem formula72 (a b z : ℝ) : (2*a+b)+b*Real.cosh (2*z) = 2*(a+b*(Real.cosh z)^2) := by
  rw [Real.cosh_two_mul]
  linear_combination -b*(Real.cosh_sq_sub_sinh_sq z)

theorem rule74_source_real : rule74_source.Holds .real := by
  apply Toolkit.residualScale rule74_source.body (rule74_source.integrals[0]!).2 (Toolkit.sourceDoubleAngles_coefficient rule74_source.result) (by decide)
  intro env guards t source
  have gm := guards _ (show rule74_source.conditions[1]! ∈ rule74_source.conditions by simp [rule74_source])
  have gn := guards _ (show rule74_source.conditions[3]! ∈ rule74_source.conditions by simp [rule74_source])
  normalise [rule74_source,Cond.Holds, Defined, eval, Interp.real] at gm gn
  obtain ⟨j,hj⟩ := gm
  obtain ⟨k,hk⟩ := gn
  have dbl (w : ℝ) : 2*env "c" + 2*env "d"*w = 2*(env "c"+env "d"*w) := by ring
  have htwo : (2:ℝ)^k ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨?_,?_,?_⟩
  · normalise [rule74_source,Toolkit.sourceDoubleAngles_coefficient,Defined,eval,Interp.real,hk,htwo]
  · filter_upwards [source] with w hw
    normalise [rule74_source,Defined,eval,Interp.real,hj,hk,dbl,formula72] at hw ⊢
    tauto
  · normalise [rule74_source,Toolkit.sourceDoubleAngles_coefficient,eval,Interp.real,hj,hk,dbl,formula72,mul_zpow]
    field_simp [htwo]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule72_real : rule72.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule72.conditions rule72.body rule72.result rule72.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hS : ∀ w : ℝ, Real.sinh (2 * env "c" + 2 * env "d" * w) * 2⁻¹ = Real.sinh (env "c" + env "d" * w) * Real.cosh (env "c" + env "d" * w) := by
    intro w
    rw [show 2 * env "c" + 2 * env "d" * w = 2 * (env "c" + env "d" * w) by ring, Real.sinh_two_mul]
    ring
  have hS' : ∀ w : ℝ, Real.sinh (2 * env "c" + 2 * env "d" * w) = 2 * (Real.sinh (env "c" + env "d" * w) * Real.cosh (env "c" + env "d" * w)) := by
    intro w
    rw [show 2 * env "c" + 2 * env "d" * w = 2 * (env "c" + env "d" * w) by ring, Real.sinh_two_mul]
    ring
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule72, Defined, eval, Interp.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule72, Defined, eval, Interp.real, hk_m, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule72, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule72, Defined, eval, Interp.real, i2, im1, hk_m, hk_n, hS, hS'] at hw ⊢
    first | tauto | (simp_all; done) | (field_simp at hw ⊢; tauto) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule72, Defined, eval, recEnv]
  · simp only [rule72, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule72.integrals.map (·.1)) Φ "x" w) rule72.result) = Φ "I1" := by
      funext w; simp [rule72, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rule72, eval, Interp.real, i2, im1, hk_m, hk_n, hS, hS']
    first | done | (left; ring1) | (left; congr 2; ring) | (trace_state; sorry)

theorem rule72_complex : rule72.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule72.conditions rule72.body rule72.result rule72.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hS : ∀ w : ℂ, Complex.sinh (2 * env "c" + 2 * env "d" * w) * 2⁻¹ = Complex.sinh (env "c" + env "d" * w) * Complex.cosh (env "c" + env "d" * w) := by
    intro w
    rw [show 2 * env "c" + 2 * env "d" * w = 2 * (env "c" + env "d" * w) by ring, Complex.sinh_two_mul]
    ring
  have hS' : ∀ w : ℂ, Complex.sinh (2 * env "c" + 2 * env "d" * w) = 2 * (Complex.sinh (env "c" + env "d" * w) * Complex.cosh (env "c" + env "d" * w)) := by
    intro w
    rw [show 2 * env "c" + 2 * env "d" * w = 2 * (env "c" + env "d" * w) by ring, Complex.sinh_two_mul]
    ring
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule72, Defined, eval, Interp.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule72, Defined, eval, Interp.complex, hk_m, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule72, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule72, Defined, eval, Interp.complex, i2, im1, hk_m, hk_n, hS, hS'] at hw ⊢
    first | tauto | (simp_all; done) | (field_simp at hw ⊢; tauto) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule72, Defined, eval, recEnv]
  · simp only [rule72, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.complex (recEnv env (rule72.integrals.map (·.1)) Φ "x" w) rule72.result) = Φ "I1" := by
      funext w; simp [rule72, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rule72, eval, Interp.complex, i2, im1, hk_m, hk_n, hS, hS']
    first | done | (left; ring1) | (left; congr 2; ring) | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule75_real : rule75.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule75.conditions rule75.body rule75.result rule75.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule75, Defined, eval, Interp.real, hk_m] at h
  have hc2 : ∀ w : ℝ, Real.cosh (2 * env "d" + 2 * env "e" * w) = 2 * Real.cosh (env "d" + env "e" * w) ^ 2 - 1 := by
    intro w; rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, Real.cosh_two_mul]
    linear_combination -Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * w)
  have ht := hF.self_of_nhds
  simp [rule75, Defined, eval, Interp.real, i2, im1, hk_m] at ht
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule75, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule75, Defined, eval, Interp.real, i2, im1, hk_m, hc2, Fn.sech, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * w)
    generalize Real.sinh (env "d" + env "e" * w) = S at *
    generalize Real.cosh (env "d" + env "e" * w) = C at *
    refine ⟨hw.1, ?_⟩
    intro hN; apply hw.2; linear_combination (1 / 2 : ℝ) * hN - env "c" * hr
  · filter_upwards [hF] with w hw
    simp [rule75, Defined, eval, recEnv, Interp.real, i2, im1, hk_m, hc2, Fn.sech, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    try tauto
  · simp only [rule75, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    refine (hΦ.const_mul 2).congr_deriv ?_
    simp [rule75, Defined, eval, Interp.real, i2, im1, hk_m, hc2, Fn.sech, Real.tanh_eq_sinh_div_cosh] at ht ⊢
    obtain ⟨-, hX⟩ := ht
    have hr := Real.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    generalize Real.sinh (env "d" + env "e" * t) = S at *
    generalize Real.cosh (env "d" + env "e" * t) = C at *
    have hN : 2 * env "a" + env "b" + -env "c" + (env "b" + env "c") * (2 * C ^ 2 - 1) ≠ 0 := by
      intro hN; apply hX; linear_combination (1 / 2 : ℝ) * hN - env "c" * hr
    field_simp
    linear_combination (-2 * env "c" * (env "f" + env "g" * t) ^ km) * hr

theorem rule75_complex : rule75.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule75.conditions rule75.body rule75.result rule75.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule75, Defined, eval, Interp.complex, hk_m] at h
  have hc2 : ∀ w : ℂ, Complex.cosh (2 * env "d" + 2 * env "e" * w) = 2 * Complex.cosh (env "d" + env "e" * w) ^ 2 - 1 := by
    intro w; rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, Complex.cosh_two_mul]
    linear_combination -Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * w)
  have ht := hF.self_of_nhds
  simp [rule75, Defined, eval, Interp.complex, i2, im1, hk_m] at ht
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule75, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule75, Defined, eval, Interp.complex, i2, im1, hk_m, hc2] at hw ⊢
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * w)
    generalize Complex.sinh (env "d" + env "e" * w) = S at *
    generalize Complex.cosh (env "d" + env "e" * w) = C at *
    refine ⟨hw.1, ?_⟩
    intro hN; apply hw.2; linear_combination (1 / 2 : ℂ) * hN - env "c" * hr
  · filter_upwards [hF] with w hw
    simp [rule75, Defined, eval, recEnv, Interp.complex, i2, im1, hk_m, hc2] at hw ⊢
    try tauto
  · simp only [rule75, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    refine (hΦ.const_mul 2).congr_deriv ?_
    simp [rule75, Defined, eval, Interp.complex, i2, im1, hk_m, hc2] at ht ⊢
    obtain ⟨-, hX⟩ := ht
    have hr := Complex.cosh_sq_sub_sinh_sq (env "d" + env "e" * t)
    generalize Complex.sinh (env "d" + env "e" * t) = S at *
    generalize Complex.cosh (env "d" + env "e" * t) = C at *
    have hN : 2 * env "a" + env "b" + -env "c" + (env "b" + env "c") * (2 * C ^ 2 - 1) ≠ 0 := by
      intro hN; apply hX; linear_combination (1 / 2 : ℂ) * hN - env "c" * hr
    field_simp
    linear_combination (-2 * env "c" * (env "f" + env "g" * t) ^ km) * hr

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

/-- 6.7.9 #70: rewriting as another integral. -/
theorem rubi679r70_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule72.conditions
      rule72.body rule72.result
      rule72.integrals := by
  intro env _ t hF
  simp [rule72, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : a + b * I.fn Op1.sinh (2 * c + 2 * d * x) * 2⁻¹ = a + b * I.fn Op1.sinh
    (c + d * x) * I.fn Op1.cosh (c + d * x) := by
    rw [(fc.hdouble (2 * c + 2 * d * x) (c + d * x) (by ring)).2]
    field_simp
  simp only [hr1] at hF ⊢
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (2 * c + 2 * d * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hb1 hb2 hb3 hb4 h1
  generalize P.pow (a + b * I.fn Op1.sinh (c + d * t) * I.fn Op1.cosh (c + d * t)) n = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * sh1 * ch1 = z4 at *
  field_simp

theorem rule72_fractional_real : rule72.HoldsF .real :=
  rubi679r70_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule72_fractional_complex : rule72.HoldsF .complex :=
  rubi679r70_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.9 #55: rewriting as another integral. -/
theorem mergeSinh_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Toolkit.mergeSinh.conditions
      Toolkit.mergeSinh.body Toolkit.mergeSinh.result
      Toolkit.mergeSinh.integrals := by
  intro env hcs t hF
  simp [Toolkit.mergeSinh, Toolkit.mkRule, Toolkit.merged,
    Toolkit.joined, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v_, env "w" = w at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have he1 := hcs
  subst he1
  have hb20 := K.ne_zero _ _ hb2
  have hb40 := K.ne_zero _ _ hb4
  have hd1 : P.powDefined (I.fn Op1.sinh w) (p + q) := by
    have h := hb2
    exact (PowerAlg.combo K al (1) (1) (0) (p + q) h hb4 (by push_cast; ring)).1
  have hdh1 : I.fnDefined Op1.sinh w := fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hb2w := al.ne_zero _ _ hb2
  have hb4w := al.ne_zero _ _ hb4
  have hp1 : P.pow (I.fn Op1.sinh w) (p + q) = P.pow (I.fn Op1.sinh w) p * P.pow (I.fn Op1.sinh w)
    q := by
    have h := (PowerAlg.combo K al (1) (1) (0) (p + q) hb2 hb4 (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hb1 hb3 h1 hp1
  generalize P.pow (I.fn Op1.sinh w) (p + q) = W1 at *
  generalize P.pow (I.fn Op1.sinh w) p = W2 at *
  generalize P.pow (I.fn Op1.sinh w) q = W3 at *
  have hsc3 := fc.hsq w
  generalize I.fn Op1.sinh w = sh1 at *
  generalize I.fn Op1.cosh w = ch1 at *
  field_simp

theorem rule55_fractional_real : rule55.HoldsF .real := by
  show Toolkit.mergeSinh.HoldsF .real
  exact mergeSinh_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule55_fractional_complex : rule55.HoldsF .complex := by
  show Toolkit.mergeSinh.HoldsF .complex
  exact mergeSinh_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

omit [CharZero 𝕜] in
/-- 6.7.9 #56: rewriting as another integral. -/
theorem mergeCosh_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Toolkit.mergeCosh.conditions
      Toolkit.mergeCosh.body Toolkit.mergeCosh.result
      Toolkit.mergeCosh.integrals := by
  intro env hcs t hF
  simp [Toolkit.mergeCosh, Toolkit.mkRule, Toolkit.merged,
    Toolkit.joined, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v_, env "w" = w at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have he1 := hcs
  subst he1
  have hb20 := K.ne_zero _ _ hb2
  have hb40 := K.ne_zero _ _ hb4
  have hd1 : P.powDefined (I.fn Op1.cosh w) (p + q) := by
    have h := hb2
    exact (PowerAlg.combo K al (1) (1) (0) (p + q) h hb4 (by push_cast; ring)).1
  have hdh1 : I.fnDefined Op1.cosh w := fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hb2w := al.ne_zero _ _ hb2
  have hb4w := al.ne_zero _ _ hb4
  have hp1 : P.pow (I.fn Op1.cosh w) (p + q) = P.pow (I.fn Op1.cosh w) p * P.pow (I.fn Op1.cosh w)
    q := by
    have h := (PowerAlg.combo K al (1) (1) (0) (p + q) hb2 hb4 (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hb1 hb3 h1 hp1
  generalize P.pow (I.fn Op1.cosh w) (p + q) = W1 at *
  generalize P.pow (I.fn Op1.cosh w) p = W2 at *
  generalize P.pow (I.fn Op1.cosh w) q = W3 at *
  have hsc3 := fc.hsq w
  generalize I.fn Op1.sinh w = sh1 at *
  generalize I.fn Op1.cosh w = ch1 at *
  field_simp

theorem rule56_fractional_real : rule56.HoldsF .real := by
  show Toolkit.mergeCosh.HoldsF .real
  exact mergeCosh_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule56_fractional_complex : rule56.HoldsF .complex := by
  show Toolkit.mergeCosh.HoldsF .complex
  exact mergeCosh_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex

end

end OSR.Rubi.S6_7_9

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S6_7_9.rule51_real : OSR.Rubi.S6_7_9.rule51.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule51_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule51, OSR.Rubi.S6_7_9.rule51_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule51_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule52_real : OSR.Rubi.S6_7_9.rule52.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule52_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule52, OSR.Rubi.S6_7_9.rule52_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule52_nondegenerate_real
