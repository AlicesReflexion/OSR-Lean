module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_0_1.Stated
public import OSR.Rubi.C4.S4_1_0_2.Stated
public import OSR.Rubi.C4.S4_1_0_3.Stated
public import OSR.Rubi.C4.S4_1_1_1.Stated
public import OSR.Rubi.C4.S4_1_1_2.Stated
public import OSR.Rubi.C4.S4_1_1_3.Stated
public import OSR.Rubi.C4.S4_1_2_1.Proofs2
public import OSR.Rubi.C4.S4_1_6.Proofs2
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialCarry
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions
public import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_1_1

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.S4_1_6.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_1_1_r16 with non-degeneracy conditions (numerically checked) -/
def rule18_nondegenerate : CRule where
  id := "integration.rubi_4_1_1_1_r16_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19359
  description := "RUBI 4.1.1.1 #16"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:16" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#16"

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open OSR.FinalRadicalChart
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule18_nondegenerate_real : rule18_nondegenerate.Holds .real := by
  apply chain rule18_nondegenerate.body (rule18_nondegenerate.integrals[0]!).2 (rule18_nondegenerate.substs[0]!).2
    (coefficient rule18_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rule18_nondegenerate.conditions[0]! ∈ rule18_nondegenerate.conditions by simp [rule18_nondegenerate])
  rnorm [rule18_nondegenerate,Cond.Holds,Defined,eval,Interp.real,im,i2] at g0
  have g1 := hc _ (show rule18_nondegenerate.conditions[1]! ∈ rule18_nondegenerate.conditions by simp [rule18_nondegenerate])
  rnorm [rule18_nondegenerate,Cond.Holds,Defined,eval,Interp.real,im,i2] at g1
  have pt := hF.self_of_nhds
  rnorm [rule18_nondegenerate,coefficient,Defined,eval,Interp.real,im,i2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  change d≠0 at g1
  let θ := c+d*t
  let P := radicand a b θ
  let S := Real.sqrt P
  have hab : a^2=b^2 := by change a^2+ -b^2=0 at g0; linarith
  have sn : S≠0 := pt.2
  have hp : 0<P := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) sn.symm)
  have sq : S^2=P := Real.sq_sqrt hp.le
  let U := coordinate a b θ
  obtain ⟨uu,du⟩ := chart (e:=c) (f:=d) (t:=t) hab hp
  change U^2=a-b*Real.sin θ at uu
  let H (u : ℝ) := 2*a+ -u^2
  have idH : H U=P := by dsimp only [H, P, radicand]; linarith
  have hn : H U ≠ 0 := by rw [idH]; exact hp.ne'
  have hu := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hn
  refine ⟨g1,hF,hu,_,du,?_⟩
  change S⁻¹ = -(2*d⁻¹*(H U)⁻¹*(-(d*S/2)))
  rw [idH,← sq]
  field_simp [g1,sn]

theorem rubi4121r40Nondeg_punctured_real : S4_1_2_1.rule40_nondegenerate_proposal.Holds .real := by
  apply chain S4_1_2_1.rule40_nondegenerate_proposal.body (S4_1_2_1.rule40_nondegenerate_proposal.integrals[0]!).2 (S4_1_2_1.rule40_nondegenerate_proposal.substs[0]!).2
    (coefficient S4_1_2_1.rule40_nondegenerate_proposal.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show S4_1_2_1.rule40_nondegenerate_proposal.conditions[0]! ∈ S4_1_2_1.rule40_nondegenerate_proposal.conditions by simp [S4_1_2_1.rule40_nondegenerate_proposal,Toolkit.rubi4121r40Nondeg])
  rnorm [S4_1_2_1.rule40_nondegenerate_proposal,Toolkit.rubi4121r40Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g0
  have g1 := hc _ (show S4_1_2_1.rule40_nondegenerate_proposal.conditions[1]! ∈ S4_1_2_1.rule40_nondegenerate_proposal.conditions by simp [S4_1_2_1.rule40_nondegenerate_proposal,Toolkit.rubi4121r40Nondeg])
  rnorm [S4_1_2_1.rule40_nondegenerate_proposal,Toolkit.rubi4121r40Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g1
  have g2 := hc _ (show S4_1_2_1.rule40_nondegenerate_proposal.conditions[2]! ∈ S4_1_2_1.rule40_nondegenerate_proposal.conditions by simp [S4_1_2_1.rule40_nondegenerate_proposal,Toolkit.rubi4121r40Nondeg])
  rnorm [S4_1_2_1.rule40_nondegenerate_proposal,Toolkit.rubi4121r40Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g2
  have g3 := hc _ (show S4_1_2_1.rule40_nondegenerate_proposal.conditions[3]! ∈ S4_1_2_1.rule40_nondegenerate_proposal.conditions by simp [S4_1_2_1.rule40_nondegenerate_proposal,Toolkit.rubi4121r40Nondeg])
  rnorm [S4_1_2_1.rule40_nondegenerate_proposal,Toolkit.rubi4121r40Nondeg,Cond.Holds,Defined,eval,Interp.real,im,i2] at g3
  have pt := hF.self_of_nhds
  rnorm [S4_1_2_1.rule40_nondegenerate_proposal,Toolkit.rubi4121r40Nondeg,coefficient,Defined,eval,Interp.real,im,i2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  change f≠0 at g3
  let θ := e+f*t
  let P := radicand a b θ
  let S := Real.sqrt P
  have hab : a^2=b^2 := by change a^2+ -b^2=0 at g1; linarith
  have sn : S≠0 := pt.1.2
  have hp : 0<P := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) sn.symm)
  have sq : S^2=P := Real.sq_sqrt hp.le
  let U := coordinate a b θ
  obtain ⟨uu,du⟩ := chart (e:=e) (f:=f) (t:=t) hab hp
  change U^2=a-b*Real.sin θ at uu
  let Q := radicand c d θ
  have qn : Q≠0 := pt.2
  have bn : b≠0 := by
    intro hz
    apply g0
    change b*c+ -(a*d)=0
    have az : a=0 := by nlinarith [hab]
    simp [hz,az]
  let H (u : ℝ) := b*c+a*d+ -(d*u^2)
  have idH : H U=b*Q := by dsimp only [H,Q,radicand]; rw [uu]; ring
  have hn : H U≠0 := by rw [idH]; exact mul_ne_zero bn qn
  have hu := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hn
  refine ⟨g3,hF.1,hu,_,du,?_⟩
  change P*S⁻¹*Q⁻¹= -(2*b*f⁻¹*(H U)⁻¹*(-(f*S/2)))
  rw [idH,← sq]
  field_simp [g3,sn,bn,qn]

end

section
open OSR OSR.Calculus Filter Topology

def rule5_nondegenerate : CRule := {rule5 with
  id := rule5.id ++ "_nondegenerate"
  conditions := [] ++ [.ne (_root_.OSR.Handoff.Lp43PhaseShift.Helpers.v "d") (_root_.OSR.Handoff.Lp43PhaseShift.Helpers.z 0)]}

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  intro env guards t _
  have hd : env "d" ≠ 0 := by
    simpa [eval] using (guards (.ne (_root_.OSR.Handoff.Lp43PhaseShift.Helpers.v "d") (_root_.OSR.Handoff.Lp43PhaseShift.Helpers.z 0)) (by simp [rule5_nondegenerate,rule5])).2.2
  refine ⟨.of_forall (fun u => (Toolkit.lp43PhaseShift_necessary Interp.real env u).mpr hd),?_⟩
  have du : HasDerivAt (fun x : ℝ => env "c" + env "d"*x) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have der := (du.sin).mul_const ((env "d")⁻¹)
  have read : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  simp [rule5_nondegenerate,rule5,eval,Interp.real,read]
  have angle : env "c" + (Real.pi : ℝ) * 2⁻¹ + env "d"*t = (env "c"+env "d"*t)+Real.pi/2 := by ring
  rw [angle,Real.sin_add_pi_div_two]
  convert der using 1
  field_simp [hd]

theorem applies_real :
    ∃ (env : String → ℝ) (t : ℝ), (∀ c ∈ rule5_nondegenerate.conditions, c.Holds Interp.real env) ∧
      (∀ᶠ u in 𝓝 t, Defined Interp.real (Function.update env "x" u) rule5.body) ∧
      eval Interp.real (Function.update env "x" t) rule5.body ≠ 0 := by
  let env : String → ℝ := fun n => if n="d" then 1 else 0
  have read : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨env,0,?_,.of_forall (Toolkit.source_domain _ _),?_⟩
  · simp [rule5_nondegenerate,rule5,env,Cond.Holds,Defined,eval]
  · simp [rule5,eval,Interp.real,read,env,← div_eq_mul_inv]

theorem rule5_nondegenerate_complex : rule5_nondegenerate.Holds .complex := by
  intro env guards t _
  have hd : env "d" ≠ 0 := by
    simpa [eval] using (guards (.ne (_root_.OSR.Handoff.Lp43PhaseShift.Helpers.v "d") (_root_.OSR.Handoff.Lp43PhaseShift.Helpers.z 0)) (by simp [rule5_nondegenerate,rule5])).2.2
  refine ⟨.of_forall (fun u => (Toolkit.lp43PhaseShift_necessary Interp.complex env u).mpr hd),?_⟩
  have du : HasDerivAt (fun x : ℂ => env "c" + env "d"*x) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have der := (((Complex.hasDerivAt_sin _).comp t du)).mul_const ((env "d")⁻¹)
  have read : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  simp [rule5_nondegenerate,rule5,eval,Interp.complex,read]
  have angle : env "c" + (Real.pi : ℂ) * 2⁻¹ + env "d"*t = (env "c"+env "d"*t)+(Real.pi : ℂ)/2 := by ring
  rw [angle,Complex.sin_add_pi_div_two]
  exact der.congr_deriv (by rw [mul_assoc, mul_inv_cancel₀ hd, mul_one])

theorem applies_complex :
    ∃ (env : String → ℂ) (t : ℂ), (∀ c ∈ rule5_nondegenerate.conditions, c.Holds Interp.complex env) ∧
      (∀ᶠ u in 𝓝 t, Defined Interp.complex (Function.update env "x" u) rule5.body) ∧
      eval Interp.complex (Function.update env "x" t) rule5.body ≠ 0 := by
  let env : String → ℂ := fun n => if n="d" then 1 else 0
  have read : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨env,0,?_,.of_forall (Toolkit.source_domain _ _),?_⟩
  · simp [rule5_nondegenerate,rule5,env,Cond.Holds,Defined,eval]
  · simp [rule5,eval,Interp.complex,read,env,← div_eq_mul_inv]

end

section
open OSR OSR.Calculus

def rule3_nondegenerate : CRule := { rule3 with
  id := rule3.id ++ "_nondegenerate"
  conditions := [(.gt (.var "n") (.int 1)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

def rule4_nondegenerate : CRule := { rule4 with
  id := rule4.id ++ "_nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

def rule19_nondegenerate : CRule := { rule19 with
  id := rule19.id ++ "_nondegenerate"
  conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

def rule26_nondegenerate : CRule := { rule26 with
  id := rule26.id ++ "_nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.var "n") (.int 1)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rule3,rule3_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show rule3.conditions[0]! ∈ rule3_nondegenerate.conditions by simp [rule3,rule3_nondegenerate])
  norm_num [rule3,Cond.Holds,Defined,eval,Interp.real,en] at bound
  have hk : 1 < k := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rule3_nondegenerate.conditions by simp [rule3,rule3_nondegenerate])
  norm_num [Cond.Holds, Defined, eval, Interp.real] at hd
  have hk1 : intValue? (env "n"+(-1:ℝ)) = some (k+(-1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(-2:ℝ)) = some (k+(-2)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule3.body) :
      k<0 → (env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [rule3,rule3_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at src
    exact fun h => mul_ne_zero (src h).1 (src h).2
  have kn : env "n" ≠ 0 := by rw [en]; exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule3,rule3_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule3,rule3_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule3,rule3_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show rule3.integrals[0]! ∈ rule3_nondegenerate.integrals by simp [rule3,rule3_nondegenerate])
    norm_num [rule3,rule3_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have powU := (hasDerivAt_zpow (k+(-1)) (env "b" * Real.sin (env "c" + env "d"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((co.const_mul (-(env "b"))).mul powU).mul_const ((env "d"*env "n")⁻¹))
    have ans := explicit.add (slope.const_mul ((env "b"^2*(env "n"+(-1))*(env "n")⁻¹)))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have step1 := OSR.Lp41ShiftedPower.next (env "b" * Real.sin (env "c" + env "d"*t)) (k+(-2)) (by intro h; omega)
      have step2 := OSR.Lp41ShiftedPower.next (env "b" * Real.sin (env "c" + env "d"*t)) (k+(-1)) (by intro h; omega)
      rw [show k+(-2)+1 = k+(-1) by omega] at step1
      rw [show k+(-1)+1 = k by omega] at step2
      rw [show k+(-1)-1=k+(-2) by omega]
      simp only [step2,step1]
      rw [←en]
      field_simp
      ring_nf at *
      grind

theorem rule4_nondegenerate_real : rule4_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rule4,rule4_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show rule4.conditions[0]! ∈ rule4_nondegenerate.conditions by simp [rule4,rule4_nondegenerate])
  norm_num [rule4,Cond.Holds,Defined,eval,Interp.real,en] at bound
  have hk : k < -1 := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rule4_nondegenerate.conditions by simp [rule4,rule4_nondegenerate])
  norm_num [Cond.Holds, Defined, eval, Interp.real] at hd
  have hk1 : intValue? (env "n"+(1:ℝ)) = some (k+(1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(2:ℝ)) = some (k+(2)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule4.body) :
      k<0 → (env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [rule4,rule4_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at src
    exact fun h => mul_ne_zero (src h).1 (src h).2
  have kn : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show k+1 ≠ 0 by omega)
  have bn := left_ne_zero_of_mul (point t source.self_of_nhds (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule4,rule4_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule4,rule4_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule4,rule4_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show rule4.integrals[0]! ∈ rule4_nondegenerate.integrals by simp [rule4,rule4_nondegenerate])
    norm_num [rule4,rule4_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have powU := (hasDerivAt_zpow (k+1) (env "b" * Real.sin (env "c" + env "d"*t)) (Or.inl (point t source.self_of_nhds (by omega)))).comp t u
    have explicit := ((co.mul powU).mul_const ((env "b"*env "d"*(env "n"+1))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n"+2)*(env "b"^2*(env "n"+1))⁻¹)))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have nz := point t source.self_of_nhds (by omega)
      have step1 := OSR.Lp41ShiftedPower.next (env "b" * Real.sin (env "c" + env "d"*t)) k (fun _ => nz)
      have step2 := OSR.Lp41ShiftedPower.next (env "b" * Real.sin (env "c" + env "d"*t)) (k+1) (fun _ => nz)
      rw [show k+1+1=k+2 by omega] at step2
      simp only [add_sub_cancel_right] at *
      simp only [step2,step1]
      rw [←en]
      field_simp
      ring_nf at *
      grind

theorem rule19_nondegenerate_real : rule19_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rule19,rule19_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show rule19.conditions[1]! ∈ rule19_nondegenerate.conditions by simp [rule19,rule19_nondegenerate])
  norm_num [rule19,Cond.Holds,Defined,eval,Interp.real,en] at bound
  have hk : k < -1 := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rule19_nondegenerate.conditions by simp [rule19,rule19_nondegenerate])
  norm_num [Cond.Holds, Defined, eval, Interp.real] at hd
  have hk1 : intValue? (env "n"+(1:ℝ)) = some (k+(1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(2:ℝ)) = some (k+(2)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have rel := gs _ (show rule19.conditions[0]! ∈ rule19_nondegenerate.conditions by simp [rule19,rule19_nondegenerate])
  norm_num [rule19,Cond.Holds,Defined,eval,Interp.real] at rel
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule19.body) :
      k<0 → (env "a" + env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [rule19,rule19_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at src
    exact fun h => src h
  have kn : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show k+1 ≠ 0 by omega)
  have an : env "a" ≠ 0 := by
    intro h
    have hh := point t source.self_of_nhds (by omega)
    have b : env "b" = 0 := by rw [h] at rel; nlinarith [sq_nonneg (env "b")]
    simp [h,b] at hh
  have kn2 : 2*env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show 2*k+1 ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule19,rule19_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule19,rule19_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule19,rule19_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show rule19.integrals[0]! ∈ rule19_nondegenerate.integrals by simp [rule19,rule19_nondegenerate])
    norm_num [rule19,rule19_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have u := u.const_add (env "a")
    have powU := (hasDerivAt_zpow (k) (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (Or.inl (point t source.self_of_nhds (by omega)))).comp t u
    have explicit := (((co.const_mul (env "b")).mul powU).mul_const ((env "a"*env "d"*(2*env "n"+1))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n"+1)*(env "a"*(2*env "n"+1))⁻¹)))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have nz := point t source.self_of_nhds (by omega)
      have step1 := OSR.Lp41ShiftedPower.next (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) k (fun _ => nz)
      have step2 := OSR.Lp41ShiftedPower.next (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k+1) (fun _ => nz)
      rw [show k+1+1=k+2 by omega] at step2
      have step0 := OSR.Lp41ShiftedPower.next (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k-1) (fun _ => nz)
      rw [sub_add_cancel] at step0
      simp only [step2,step1,step0]
      rw [←en]
      field_simp
      ring_nf at *
      grind

theorem rule26_nondegenerate_real : rule26_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rule26,rule26_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show rule26.conditions[1]! ∈ rule26_nondegenerate.conditions by simp [rule26,rule26_nondegenerate])
  norm_num [rule26,Cond.Holds,Defined,eval,Interp.real,en] at bound
  have hk : 1 < k := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rule26_nondegenerate.conditions by simp [rule26,rule26_nondegenerate])
  norm_num [Cond.Holds, Defined, eval, Interp.real] at hd
  have hk1 : intValue? (env "n"+(-1:ℝ)) = some (k+(-1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(-2:ℝ)) = some (k+(-2)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule26.body) :
      k<0 → (env "a" + env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [rule26,rule26_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at src
    exact fun h => src h
  have kn : env "n" ≠ 0 := by rw [en]; exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule26,rule26_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule26,rule26_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule26,rule26_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show rule26.integrals[0]! ∈ rule26_nondegenerate.integrals by simp [rule26,rule26_nondegenerate])
    norm_num [rule26,rule26_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have u := u.const_add (env "a")
    have powU := (hasDerivAt_zpow (k+(-1)) (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((co.const_mul (-(env "b"))).mul powU).mul_const ((env "d"*env "n")⁻¹))
    have ans := explicit.add (slope.const_mul ((env "n")⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have step1 := OSR.Lp41ShiftedPower.next (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k+(-2)) (by intro h; omega)
      have step2 := OSR.Lp41ShiftedPower.next (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (k+(-1)) (by intro h; omega)
      rw [show k+(-2)+1 = k+(-1) by omega] at step1
      rw [show k+(-1)+1 = k by omega] at step2
      rw [show k+(-1)-1=k+(-2) by omega]
      simp only [step2,step1]
      rw [←en]
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rule10_real : rule10.Holds .real := by
  show Toolkit.r4111c10.Holds .real
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [show Toolkit.r4111c10.x="x" by rfl,Toolkit.r4111c10,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have low := gs _ (show Toolkit.r4111c10.conditions[0]! ∈ Toolkit.r4111c10.conditions by simp [Toolkit.r4111c10])
  have high := gs _ (show Toolkit.r4111c10.conditions[1]! ∈ Toolkit.r4111c10.conditions by simp [Toolkit.r4111c10])
  norm_num [Toolkit.r4111c10,Cond.Holds,Defined,eval,Interp.real] at low high
  rw [en] at low high
  have n0 : n=0 := by
    have l : (-1:ℤ)<n := by exact_mod_cast low
    have h : n<(1:ℤ) := by exact_mod_cast high
    omega
  subst n
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [Toolkit.r4111c10,List.mem_singleton] at hj
    subst j
    filter_upwards with v
    change Defined .real (Function.update env "x" v) _
    norm_num [show Toolkit.r4111c10.x="x" by rfl,Toolkit.r4111c10,Defined,eval,Interp.real,recEnv,hn,Fn.sec,Fn.csc]
  · filter_upwards with v
    norm_num [show Toolkit.r4111c10.x="x" by rfl,Toolkit.r4111c10,Defined,eval,Interp.real,recEnv,hn,Fn.sec,Fn.csc]
  · have slope := slopes _ (show Toolkit.r4111c10.integrals[0]! ∈ Toolkit.r4111c10.integrals by simp [Toolkit.r4111c10])
    simpa [show Toolkit.r4111c10.x="x" by rfl,Toolkit.r4111c10,Defined,eval,Interp.real,recEnv,hn,Fn.sec,Fn.csc] using slope

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_1_1_r11 with non-degeneracy conditions (numerically checked) -/
def rule13_nondegenerate : CRule where
  id := "integration.rubi_4_1_1_1_r11_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:11"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.var "x")) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.var "d") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 12806
  description := "RUBI 4.1.1.1 #11"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:11" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#11"

/-- integration.rubi_4_1_1_1_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_4_1_1_1_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:2"
  shape := .antideriv; x := "x"
  body := (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.int 2))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))))
  independent := ["c", "d"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "d")) (.int 0)]
  priority := 12805
  description := "RUBI 4.1.1.1 #2"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:2" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#2"

/-- integration.rubi_4_1_1_1_r6 with non-degeneracy conditions (numerically checked) -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_4_1_1_1_r6_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:6"
  shape := .antideriv; x := "x"
  body := (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.var "d") (.int (-1))))
  independent := ["c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 12896
  description := "RUBI 4.1.1.1 #6"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:6" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#6"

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

theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
    rule6_nondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule6_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rule6_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, hd]
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule6_nondegenerate.result) =
        fun w => -Real.cos (env "c" + env "d" * w) * (env "d")⁻¹ := by
      funext w; simp [rule6_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one]
    rw [hfun]
    refine (((Real.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of _ _ t)).neg.mul_const _).congr_deriv ?_
    simp [rule6_nondegenerate, eval, Interp.real]
    field_simp

theorem rule6_nondegenerate_complex : rule6_nondegenerate.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
    rule6_nondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule6_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rule6_nondegenerate, Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one, hd]
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w)
        rule6_nondegenerate.result) =
        fun w => -Complex.cos (env "c" + env "d" * w) * (env "d")⁻¹ := by
      funext w; simp [rule6_nondegenerate, eval, Interp.complex, Toolkit.intValue_complex_neg_one]
    rw [hfun]
    refine (((Complex.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of _ _ t)).neg.mul_const _).congr_deriv ?_
    simp [rule6_nondegenerate, eval, Interp.complex]
    field_simp

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "d")) (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rule2_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, hd]
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule2_nondegenerate.result) =
        fun w => w * 2⁻¹ + -Real.sin (2 * env "c" + env "d" * w) * (2 * env "d")⁻¹ := by
      funext w; simp [rule2_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one]
    have hE : eval Interp.real (Function.update env "x" t) rule2_nondegenerate.body =
        Real.sin (env "c" + env "d" * t * 2⁻¹) ^ 2 := by
      simp [rule2_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hE]
    refine (((hasDerivAt_id t).mul_const 2⁻¹).add
      (((Real.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_linear_of _ _ t)).neg.mul_const _)).congr_deriv ?_
    have h2 : 2 * env "c" + env "d" * t = 2 * (env "c" + env "d" * t * 2⁻¹) := by ring
    rw [h2, Real.cos_two_mul, Real.cos_sq']
    field_simp
    ring

theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "d")) (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one, hd]
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w)
        rule2_nondegenerate.result) =
        fun w => w * 2⁻¹ + -Complex.sin (2 * env "c" + env "d" * w) * (2 * env "d")⁻¹ := by
      funext w; simp [rule2_nondegenerate, eval, Interp.complex, Toolkit.intValue_complex_neg_one]
    have hE : eval Interp.complex (Function.update env "x" t) rule2_nondegenerate.body =
        Complex.sin (env "c" + env "d" * t * 2⁻¹) ^ 2 := by
      simp [rule2_nondegenerate, eval, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    rw [hfun, hE]
    refine (((hasDerivAt_id t).mul_const 2⁻¹).add
      (((Complex.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_linear_of _ _ t)).neg.mul_const _)).congr_deriv ?_
    have h2 : 2 * env "c" + env "d" * t = 2 * (env "c" + env "d" * t * 2⁻¹) := by ring
    rw [h2, Complex.cos_two_mul, Complex.cos_sq']
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule13_nondegenerate_real : rule13_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule13_nondegenerate.conditions rule13_nondegenerate.body
    rule13_nondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule13_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rule13_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hd]
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule13_nondegenerate.result) =
        fun w => (2 * env "a" ^ 2 + env "b" ^ 2) * w * 2⁻¹ +
          (-2 * env "a" * env "b") * Real.cos (env "c" + env "d" * w) * (env "d")⁻¹ +
          (-env "b" ^ 2) * Real.cos (env "c" + env "d" * w) * Real.sin (env "c" + env "d" * w) *
            (2 * env "d")⁻¹ := by
      funext w; simp [rule13_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hE : eval Interp.real (Function.update env "x" t) rule13_nondegenerate.body =
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t)) ^ 2 := by
      simp [rule13_nondegenerate, eval, Interp.real, Toolkit.intValue_real_two]
    rw [hfun, hE]
    have hl := Toolkit.hasDerivAt_linear_of (env "c") (env "d") t
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add
      ((((Real.hasDerivAt_cos _).comp t hl).const_mul _).mul_const _) |>.add
      (((((Real.hasDerivAt_cos _).comp t hl).const_mul _).mul
        ((Real.hasDerivAt_sin _).comp t hl)).mul_const _)).congr_deriv ?_
    have hSC := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    simp only [Function.comp_apply]
    generalize Real.sin (env "c" + env "d" * t) = S at hSC ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hSC ⊢
    field_simp
    linear_combination (-(env "b" ^ 2)) * hSC

theorem rule13_nondegenerate_complex : rule13_nondegenerate.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule13_nondegenerate.conditions rule13_nondegenerate.body
    rule13_nondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule13_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rule13_nondegenerate, Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hd]
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w)
        rule13_nondegenerate.result) =
        fun w => (2 * env "a" ^ 2 + env "b" ^ 2) * w * 2⁻¹ +
          (-2 * env "a" * env "b") * Complex.cos (env "c" + env "d" * w) * (env "d")⁻¹ +
          (-env "b" ^ 2) * Complex.cos (env "c" + env "d" * w) *
            Complex.sin (env "c" + env "d" * w) * (2 * env "d")⁻¹ := by
      funext w; simp [rule13_nondegenerate, eval, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hE : eval Interp.complex (Function.update env "x" t) rule13_nondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "c" + env "d" * t)) ^ 2 := by
      simp [rule13_nondegenerate, eval, Interp.complex, Toolkit.intValue_complex_two]
    rw [hfun, hE]
    have hl := Toolkit.hasDerivAt_linear_of (env "c") (env "d") t
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add
      ((((Complex.hasDerivAt_cos _).comp t hl).const_mul _).mul_const _) |>.add
      (((((Complex.hasDerivAt_cos _).comp t hl).const_mul _).mul
        ((Complex.hasDerivAt_sin _).comp t hl)).mul_const _)).congr_deriv ?_
    have hSC := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    simp only [Function.comp_apply]
    generalize Complex.sin (env "c" + env "d" * t) = S at hSC ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hSC ⊢
    field_simp
    linear_combination (-(env "b" ^ 2)) * hSC

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_1_0_1.rule2
  _root_.OSR.Rubi.S4_1_1_3.rule1_listRule1
  _root_.OSR.Rubi.S4_1_1_2.rule33
  _root_.OSR.Rubi.S4_1_0_2.rule17
  _root_.OSR.Rubi.S4_1_1_2.rule3_x
  _root_.OSR.Rubi.S4_1_1_2.rule25
  _root_.OSR.Rubi.S4_1_1_2.rule26
  _root_.OSR.Rubi.S4_1_1_3.rule24
  _root_.OSR.Rubi.S4_1_0_1.rule10
  _root_.OSR.Rubi.S4_1_0_1.rule7
  _root_.OSR.Rubi.S4_1_0_1.rule8
  _root_.OSR.Rubi.S4_1_0_1.rule9
  _root_.OSR.Rubi.S4_1_1_1.rule19
  _root_.OSR.Rubi.S4_1_1_1.rule26
  _root_.OSR.Rubi.S4_1_1_1.rule3
  _root_.OSR.Rubi.S4_1_1_1.rule4
  _root_.OSR.Rubi.S4_1_0_2.rule11
  _root_.OSR.Rubi.S4_1_0_2.rule20
  _root_.OSR.Rubi.S4_1_0_2.rule21
  _root_.OSR.Rubi.S4_1_0_2.rule22
  _root_.OSR.Rubi.S4_1_0_2.rule23
  _root_.OSR.Rubi.S4_1_0_2.rule24
  _root_.OSR.Rubi.S4_1_0_2.rule25
  _root_.OSR.Rubi.S4_1_1_1.rule34
  _root_.OSR.Rubi.S4_1_0_3.rule10
  _root_.OSR.Rubi.S4_1_0_3.rule7
  _root_.OSR.Rubi.S4_1_0_3.rule8
  _root_.OSR.Rubi.S4_1_0_3.rule9
  _root_.OSR.Rubi.S4_1_0_1.rule5
  _root_.OSR.Rubi.S4_1_0_1.rule6
  _root_.OSR.Rubi.S4_1_0_3.rule14
  _root_.OSR.Rubi.S4_1_1_3.rule23
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.1 #3: lowering `n` by 2. -/
theorem r4111c3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body
      rule3_nondegenerate.result rule3_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule3_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig c d t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.sin (c + d * v))
    hb1m.self_of_nhds (hs.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hg1 hb10 hl1
  grind

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  r4111c3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex :=
  r4111c3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.1.1 #4: raising `n` by 2. -/
theorem r4111c4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule4_nondegenerate.conditions
      rule4_nondegenerate.body
      rule4_nondegenerate.result rule4_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule4_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig c d t
  refine (((hc.mul (K.hasDerivAt_comp' (f := fun v => b * I.sin (c + d * v)) hb1p.self_of_nhds
    (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hg1 hg2 hg3 hb10 hl1
  grind

theorem rule4_nondegenerate_fractional_real : rule4_nondegenerate.HoldsF .real :=
  r4111c4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule4_nondegenerate_fractional_complex : rule4_nondegenerate.HoldsF .complex :=
  r4111c4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.1.1 #19: raising `n` by 1. -/
theorem r4111c19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule19_nondegenerate.conditions
      rule19_nondegenerate.body
      rule19_nondegenerate.result rule19_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule19_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig c d t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (c + d * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : 2 * n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1
    clear hn1 hg1 hg2 hb10 hl1
    grind
  · field_simp
    subst hw1 hz1
    clear hn1 hg1 hg2 hb10 hl1
    grind

theorem rule19_nondegenerate_fractional_real : rule19_nondegenerate.HoldsF .real :=
  r4111c19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule19_nondegenerate_fractional_complex : rule19_nondegenerate.HoldsF .complex :=
  r4111c19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.1.1 #26: lowering `n` by 2. -/
theorem r4111c26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule26_nondegenerate.conditions
      rule26_nondegenerate.body
      rule26_nondegenerate.result rule26_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule26_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig c d t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (c + d * v))
    hb1m.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (a + b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hn2 hg1 hb10 hl1
  grind

theorem rule26_nondegenerate_fractional_real : rule26_nondegenerate.HoldsF .real :=
  r4111c26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule26_nondegenerate_fractional_complex : rule26_nondegenerate.HoldsF .complex :=
  r4111c26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- #10: at `b = c = -1`, `d = 0`, `n = 1/2` the integrand is `sqrt (sin 1)`, but the integral
  contains the
square root of the negative number `sin (-1)`. -/
theorem rule10_fractional_counterexample_real : ¬rule10.HoldsF .real := by
  show ¬Toolkit.r4111c10.HoldsF .real
  intro h
  let env : String → ℝ := fun s => if s = "b" ∨ s = "c" then -1 else if s = "n" then 2⁻¹ else 0
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ Toolkit.r4111c10.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Toolkit.r4111c10, CondF, DefinedF, evalF, PowerExt.real, Interp.real, env]
    refine ⟨by norm_num, by norm_num, 1, (intValue?_eq _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Toolkit.r4111c10.body := by
    simp [Toolkit.r4111c10, DefinedF, evalF, PowerExt.real, Interp.real, env,
      Function.update]
    exact Or.inl hs1
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Toolkit.r4111c10, DefinedF, evalF, PowerExt.real, Interp.real, env, Function.update]
    at hI
  rcases hI with h | ⟨-, k, hk⟩
  · linarith
  · exact Toolkit.real_half_ne_intCast k hk

/-- The same constants over `ℂ`. -/
theorem rule10_fractional_counterexample_complex : ¬rule10.HoldsF .complex := by
  show ¬Toolkit.r4111c10.HoldsF .complex
  intro h
  let env : String → ℂ := fun s => if s = "b" ∨ s = "c" then -1 else if s = "n" then 2⁻¹ else 0
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ Toolkit.r4111c10.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [Toolkit.r4111c10, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env]
    refine ⟨by norm_num, by norm_num, 1, (intValue?_eq _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Toolkit.r4111c10.body := by
    simp [Toolkit.r4111c10, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      Function.update]
    exact Or.inl (by rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact
      Complex.ofReal_mem_slitPlane.2 hs1)
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Toolkit.r4111c10, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
    Function.update] at hI
  rcases hI with h | ⟨-, k, hk⟩
  · have e : -Complex.sin 1 = ((-Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [e] at h
    linarith [Complex.ofReal_mem_slitPlane.1 h]
  · exact Toolkit.complex_half_ne_intCast k hk

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule1_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule1.x rule1.conditions rule1.body rule1.result
      rule1.integrals rule1.substs :=
  antiderivSubstHoldsF_pair (by decide) (.cos A) fun env hc => by
    have h0d : env "d" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := odd_param K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int (-1)) (.inv K (.var (m := "d") (by decide) (by
      decide)) h0d))
    refine ⟨_, _, _, _, fr.line_self _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hsin : I.sin u ≠ 0 := fr.ne_of_pow K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨trivial, hsin, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.spot_of v (1 * I.cos u) (I.cos u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.cos u) "x" = I.cos u := (Function.update_self
      ..).trans (one_mul _)
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.cos u ^ 2 = N.mon 0 0 2 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalF I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.mon 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [Bases.mon,
      hc', mul_comm])
    exact Mono.congr (.absorb_all (m := "n") K vsin hn (.pow K (.sub_square_var K hy ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (S.int_var (m := "n") hn (by decide)) (.mul (.lit (-1)) (.lit
      1))) (jn) (by ring)))) (by ring) (by ring) (by ring) (by ring)

theorem rule1_fractional_real : CRule.HoldsF rule1 .real :=
  rule1_substF PowerCalc.real FunCalc.real

theorem rule1_fractional_complex : CRule.HoldsF rule1 .complex :=
  rule1_substF PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.reduction (derivative% rule16) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  have hr1 := L.root_of_half _ _ (k1 + 1) hF (by push_cast; ring)
  have hb1 : (a + b * I.sin (c + d * x)) ^ k1 = (a + b * I.sin (c + d * x)) ^ k1 := rfl
  have hp1 := L.half_pow (v := a + b * I.sin (c + d * x)) (e := (k1 : 𝕜) + 1 / 2) (r := I.root
      (a + b * I.sin (c + d * x)) 2 * (a + b * I.sin (c + d * x)) ^ k1) k1 hF
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz1 : (a + b * I.sin (c + d * x)) ^ (k1 - 1) = (a + b * I.sin (c + d * x)) ^ k1 *
      (a + b * I.sin (c + d * x))⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ hF) 1 (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (c + d * x)) ^ (k1 - 1) = (a + b * I.sin (c + d * x)) ^ k1 *
      (a + b * I.sin (c + d * x))⁻¹ := hz1
  have hp2 := L.half_pow (v := a + b * I.sin (c + d * x)) (e := (k1 : 𝕜) + 1 / 2 + -1 * 1) (r :=
      I.root (a + b * I.sin (c + d * x)) 2 * ((a + b * I.sin (c + d * x)) ^ k1 * (a + b * I.sin
      (c + d * x))⁻¹)) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ hF))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : (a + b * I.sin (c + d * x)) ^ (k1 - 2) = (a + b * I.sin (c + d * x)) ^ k1 *
      ((a + b * I.sin (c + d * x)) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ hF) 1 (-2)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (a + b * I.sin (c + d * x)) ^ (k1 - 2) = (a + b * I.sin (c + d * x)) ^ k1 *
      ((a + b * I.sin (c + d * x)) ^ 2)⁻¹ := hz2
  have hp3 := L.half_pow (v := a + b * I.sin (c + d * x)) (e := (k1 : 𝕜) + 1 / 2 + -1 * 1 + -1)
      (r := I.root (a + b * I.sin (c + d * x)) 2 * ((a + b * I.sin (c + d * x)) ^ k1 *
      ((a + b * I.sin (c + d * x)) ^ 2)⁻¹)) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ hF))
      (by push_cast; ring) (by
          rw [hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨hp2.1, ⟨⟨hp2.1, mul_ne_zero (H3) (H4)⟩, H4⟩, ?_⟩
  refine eq_of_relation ((-((a + b * I.sin (c + d * x)) ^ k1 * b ^ 2 * I.root (a + b * I.sin
      (c + d * x)) 2 * (2 * (k1 : 𝕜) - 1))) / ((2 * (k1 : 𝕜) + 1) * (a + b * I.sin
      (c + d * x)) ^ 2)) (L.fn.cos_sq_eq (c + d * x)) ?_
  refine eq_of_relation (((a + b * I.sin (c + d * x)) ^ k1 * I.root (a + b * I.sin (c + d * x)) 2 *
      (2 * (k1 : 𝕜) - 1)) / ((2 * (k1 : 𝕜) + 1) * (a + b * I.sin (c + d * x)) ^ 2)) hq1 ?_
  have hx1 : a + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ hF)
  rw [show 2 * (k1 : 𝕜) + 1 = 2 * ((k1 : 𝕜) + 1 / 2) by ring]
  generalize I.sin (c + d * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize (a + b * X1) ^ k1 = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 / 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule16_fractional_real : rule16.HoldsF .real := rule16_reduction Laws.real

theorem rule16_fractional_complex : rule16.HoldsF .complex := rule16_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int
          (-1)))) rule15.body)
      rule15.result rule15.integrals := by
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hn1 : d * I.root (a + b * I.sin (c + d * x)) 2 ≠ 0 := by
    rw [show d * I.root (a + b * I.sin (c + d * x)) 2 = d * I.root (a + b * I.sin
        (c + d * x)) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne H5 H4))
  refine ⟨⟨⟨H5, hn1⟩, fun _ => H4⟩, ?_⟩
  refine eq_of_relation ((b ^ 2) / (I.root (a + b * I.sin (c + d * x)) 2 * (a + b * I.sin
      (c + d * x)))) (L.fn.cos_sq_eq (c + d * x)) ?_
  have hs1 := L.root_sq _ H5
  refine eq_of_relation ((-1) / I.root (a + b * I.sin (c + d * x)) 2) hs1 ?_
  refine eq_of_relation ((-1) / (I.root (a + b * I.sin (c + d * x)) 2 * (a + b * I.sin
      (c + d * x)))) hq1 ?_
  have hx1 : I.root (a + b * I.sin (c + d * x)) 2 ≠ 0 := (L.root_ne H5 H4)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.cos (c + d * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by
      simp [Supported, rule15.heads], fun E _ => ⟨excludedIsolatedF_sine_sum (FunCalc.realWith E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rule15_reduction (Laws.realWith E)).away_one _).noIntegrals⟩⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by
      simp [Supported, rule15.heads], fun E _ => ⟨excludedIsolatedF_sine_sum
        (FunCalc.complexWith E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rule15_reduction (Laws.complexWith E)).away_one _).noIntegrals⟩⟩

theorem rule17_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.reduction (derivative% rule17) rfl (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : d * (b + a * I.sin (c + d * x)) ≠ 0 := by
    rw [show d * (b + a * I.sin (c + d * x)) = d * (a * I.sin (c + d * x) + b) by ring]
    exact mul_ne_zero (H3) ((fun h => mul_ne_zero H1 hF (by
        linear_combination (1) * b * h + 1 * hq1)))
  refine ⟨hn1, ?_⟩
  refine eq_of_relation ((a) / (a * I.sin (c + d * x) + b) ^ 2) (L.fn.cos_sq_eq (c + d * x)) ?_
  refine eq_of_relation ((-((I.sin (c + d * x) - 1) * (I.sin (c + d * x) + 1))) / ((a + b * I.sin
      (c + d * x)) * (a * I.sin (c + d * x) + b) ^ 2)) hq1 ?_
  have hn2 : b + a * I.sin (c + d * x) ≠ 0 := fun h => (fun h => mul_ne_zero H1 hF
      (by linear_combination (1) * b * h + 1 * hq1))
    (show a * I.sin (c + d * x) + b = 0 by linear_combination h)
  rw [show a * I.sin (c + d * x) + b = b + a * I.sin (c + d * x) by ring]
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule17_fractional_real : rule17.HoldsF .real := (rule17_reduction Laws.real).noIntegrals

theorem rule17_fractional_complex : rule17.HoldsF .complex :=
    (rule17_reduction Laws.complex).noIntegrals

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 4.1.1.1 #10 with a positive `b` or an integer exponent. -/
def rule10_nondegenerate : CRule := {rule10 with
  id := rule10.id ++ "_nondegenerate"
  conditions := rule10.conditions ++ [.or (.int (.var "n")) (.gt (.var "b") (.int 0))]}

theorem rule10_nondegenerate_weight (L : Laws I P) (U : Unscale I P) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions rule10_nondegenerate.body
        rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  refine antiderivRecHoldsF_weight (by decide) (by decide) fun env hc x hF => ?_
  have hb := (L.cond env _).1 (hc (.or (.int (.var "n")) (.gt (.var "b") (.int 0))) (by
      simp [rule10_nondegenerate]))
  simp only [rule10_nondegenerate, rule10, L.read] at hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hb hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨h1, h2⟩ := U.split L.alg hb hF
  have h3 := L.alg.ne_zero _ _ h1
  refine ⟨⟨hF, h1, h3⟩, h1, by field_simp, ?_⟩
  exact U.weight L.pow L.alg hb ((L.fn.sin _).continuousAt.comp
    (hasStrictDerivAt_affine c d x).hasDerivAt.continuousAt) hF

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
  rule10_nondegenerate_weight Laws.real Unscale.real

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex :=
  rule10_nondegenerate_weight Laws.complex Unscale.complex

end

end OSR.Rubi.S4_1_1_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_1_1.rule19_fractional_complex : OSR.Rubi.S4_1_1_1.rule19.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_1.rule19_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule19, OSR.Rubi.S4_1_1_1.rule19_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule19_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_1.rule19_fractional_real : OSR.Rubi.S4_1_1_1.rule19.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_1.rule19_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule19, OSR.Rubi.S4_1_1_1.rule19_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule19_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_1_1.rule19_real : OSR.Rubi.S4_1_1_1.rule19.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_1_1.rule19_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule19, OSR.Rubi.S4_1_1_1.rule19_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule19_nondegenerate_real

theorem OSR.Rubi.S4_1_1_1.rule26_fractional_complex : OSR.Rubi.S4_1_1_1.rule26.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_1.rule26_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule26, OSR.Rubi.S4_1_1_1.rule26_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule26_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_1.rule26_fractional_real : OSR.Rubi.S4_1_1_1.rule26.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_1.rule26_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule26, OSR.Rubi.S4_1_1_1.rule26_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule26_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_1_1.rule26_real : OSR.Rubi.S4_1_1_1.rule26.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_1_1.rule26_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule26, OSR.Rubi.S4_1_1_1.rule26_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule26_nondegenerate_real

theorem OSR.Rubi.S4_1_1_1.rule3_fractional_complex : OSR.Rubi.S4_1_1_1.rule3.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_1.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule3, OSR.Rubi.S4_1_1_1.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule3_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_1.rule3_fractional_real : OSR.Rubi.S4_1_1_1.rule3.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_1.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule3, OSR.Rubi.S4_1_1_1.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule3_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_1_1.rule3_real : OSR.Rubi.S4_1_1_1.rule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_1_1.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule3, OSR.Rubi.S4_1_1_1.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule3_nondegenerate_real

theorem OSR.Rubi.S4_1_1_1.rule4_fractional_complex : OSR.Rubi.S4_1_1_1.rule4.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_1.rule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule4, OSR.Rubi.S4_1_1_1.rule4_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule4_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_1.rule4_fractional_real : OSR.Rubi.S4_1_1_1.rule4.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_1.rule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule4, OSR.Rubi.S4_1_1_1.rule4_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule4_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_1_1.rule4_real : OSR.Rubi.S4_1_1_1.rule4.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_1_1.rule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule4, OSR.Rubi.S4_1_1_1.rule4_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule4_nondegenerate_real

theorem OSR.Rubi.S4_1_1_1.rule5_complex : OSR.Rubi.S4_1_1_1.rule5.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_1_1.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule5, OSR.Rubi.S4_1_1_1.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule5_nondegenerate_complex

theorem OSR.Rubi.S4_1_1_1.rule5_real : OSR.Rubi.S4_1_1_1.rule5.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_1_1.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule5, OSR.Rubi.S4_1_1_1.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule5_nondegenerate_real

theorem OSR.Rubi.S4_1_1_1.rule13_complex : OSR.Rubi.S4_1_1_1.rule13.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_1_1.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule13, OSR.Rubi.S4_1_1_1.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule13_nondegenerate_complex

theorem OSR.Rubi.S4_1_1_1.rule13_real : OSR.Rubi.S4_1_1_1.rule13.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_1_1.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule13, OSR.Rubi.S4_1_1_1.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule13_nondegenerate_real

theorem OSR.Rubi.S4_1_1_1.rule18_real : OSR.Rubi.S4_1_1_1.rule18.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_1_1.rule18_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule18, OSR.Rubi.S4_1_1_1.rule18_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule18_nondegenerate_real

theorem OSR.Rubi.S4_1_1_1.rule2_complex : OSR.Rubi.S4_1_1_1.rule2.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_1_1.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "d")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_1_1.rule2, OSR.Rubi.S4_1_1_1.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_1_1.rule2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_1_1.rule2_nondegenerate_complex

theorem OSR.Rubi.S4_1_1_1.rule2_real : OSR.Rubi.S4_1_1_1.rule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_1_1.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "d")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_1_1.rule2, OSR.Rubi.S4_1_1_1.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_1_1.rule2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_1_1.rule2_nondegenerate_real

theorem OSR.Rubi.S4_1_1_1.rule6_complex : OSR.Rubi.S4_1_1_1.rule6.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_1_1.rule6_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule6, OSR.Rubi.S4_1_1_1.rule6_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule6_nondegenerate_complex

theorem OSR.Rubi.S4_1_1_1.rule6_real : OSR.Rubi.S4_1_1_1.rule6.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_1_1.rule6_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule6, OSR.Rubi.S4_1_1_1.rule6_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule6_nondegenerate_real
